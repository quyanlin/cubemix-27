"""Independent integer upper enclosure for rank above the two-face threshold.
The moment functional uses the unscaled integer moments of TT*. Instead of
differentiating polynomials after synthetic division, use logarithmic
derivatives from products of root differences at the double roots.
"""
from fractions import Fraction as F
from math import prod
from pathlib import Path
if not __debug__:raise RuntimeError()
base=Path('results')
D,u,*nodes=map(int,(base/'gap/ru.nodes').read_text().split())
assert len(set(nodes))==len(nodes)==212 and u not in nodes
assert D>0 and F(u,D)==(6*F(91635,100000)-2)**2 and min(nodes)<u<max(nodes)
mu=[]
for row in (base/'gap/long.dat').read_text().splitlines():
    i,*limbs=map(int,row.split())
    assert len(limbs)==1+i//16 and i==len(mu)
    value=int.from_bytes(b''.join(k.to_bytes(8,'little') for k in limbs),'little')
    assert 0<value<=16**i
    mu.append(value)
assert mu[:5]==[1,4,28,232,2092] and len(mu)==501

def mult(p,y):
    a=[0]*(len(p)+1)
    for i,v in enumerate(p):
        a[i]-=v*y
        a[i+1]+=v*D
    return a

def div(p,y):
    a=[];v=0
    for w in p[:0:-1]:
        v,r=divmod(w+y*v,D)
        assert not r
        a.append(v)
    assert p[0]==-v*y
    return a[::-1]

def trace(p):
    return 18370800*sum(v*w for v,w in zip(mu,p))
poly=[1]
for y in nodes:poly=mult(mult(poly,y),y)
assert len(poly)==425
# The term at u has value one there, and a double zero at all nodes.
bounds=[F(trace(poly),prod(u-z for z in nodes)**2)]
b=mult(poly,u)
for y in nodes:
    if y<u:continue
    part=div(b,y)
    core=div(part,y)
    assert mult(core,y)==part and mult(part,y)==b
    den=(y-u)*prod(y-z for z in nodes if z!=y)**2
    # d(log B_y)/d(DX) evaluated at DX=y.
    deriv=F(1,y-u)+sum(F(2,y-z) for z in nodes if z!=y)
    term=F(trace(core),den)-deriv*F(trace(part),den)
    bounds.append(term)
scale=10**32
def floor(x):return x.numerator//x.denominator
low=F(sum(floor(z*scale) for z in bounds),scale)
high=F(-sum(floor(-z*scale) for z in bounds),scale)
assert F(4555)<low<=high<F(4555008,1000)
print('Verified degree',len(poly)-1,'high nodes',len(bounds)-1,'trace in',low,high)
print('Trace upper approximately',float(high),'so rank at most',floor(high))
