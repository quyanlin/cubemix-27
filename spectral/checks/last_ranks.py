"""Cross-check the final spectral rank bounds directly from the archived norms.
Use the binomial formula for T_m, a separate upward square root, and an
enumeration of the even-flip characters modulo complements. This verifies
the inequalities conditional on the logged integer squared norms.
"""
from fractions import Fraction as F
from math import comb,isqrt
from pathlib import Path
from collections import Counter
if not __debug__:raise RuntimeError
base=Path('results/gap')

def root_upper(n):
    k=10**24
    a=isqrt(n*k*k)
    return F(a+(a*a<n*k*k),k)

def rank(ss,n,B,m,cut,a):
    x=(2*a+F(1,3)-cut)/(F(1,3)+cut)
    assert x>1
    # (x +/- sqrt(x^2-1))^m averaged over signs
    poly=sum(comb(m,2*j)*x**(m-2*j)*(x*x-1)**j for j in range(m//2+1))
    # Worst-case nearest-integer error per real coordinate is half a unit.
    loss=F(n,2*B)*(1+sum(range(1,m+1)))
    return (root_upper(ss)/(B*poly)+loss)**2

def rows(name):return [s.split() for s in (base/(name+'.log')).read_text().splitlines()]
t=F('.9165')
rho=F(1333,1500)
alpha=F(7499,8000)
assert (4*t-1)/3==rho<F(8,9) and (1+3*t)/4==alpha
w=(1+3*F('.901'))/4
g=lambda x:x+7*(1-x)/(8+40*x)
assert max(g(F(0)),g(w))<F('.93730')<alpha
print('Harmonic mean check',g(F(0)),g(w),'<',alpha)
for k,n,col,cut in ((2,336*12*11,768,'.00189'),(4,24*12*11*10*9,255,'.01150')):
    h,z=rows('m'+str(k))
    assert h==f'module {k} N {n} orbits {col} M {2**40} p 996 q 1108 m 108'.split()
    assert z[0]=='norm' and int(z[1])>0
    q=rank(int(z[1]),n,2**40,108,F(996,1108),F('.901'))
    assert q<F(cut)<1
    print('Four faces',k,'dimension',n,'rank bound',float(q))
mask=(1<<12)-1
expected=Counter()
for subset in range(mask+1):
    if subset>(mask^subset):continue
    k=subset.bit_count()
    if k>6 or (k==6 and not (subset&1)):subset^=mask
    expected[subset.bit_count(),subset&1]+=24*12
assert len(expected)==12 and sum(expected.values())==2048*24*12
data=rows('g');largest=0
assert len(data)==2*len(expected)
for h,z in zip(data[::2],data[1::2]):
    k,j=int(h[1]),int(h[3])
    n=expected.pop((k,j))
    assert n==24*12*comb(11,k-j)
    assert h[0:7]==f'module {k} mark {j} N {n} orbits'.split() and h[8:]==f'M {2**38} b 7/8 m 42'.split()
    assert z[0]=='norm' and int(z[1])>=0
    q=rank(int(z[1]),n,2**38,42,F(7,8),rho)
    assert q<F('.00483')
    largest=max(q,largest)
assert not expected
print('Six faces: 12 blocks, 589824 columns, maximum rank bound',float(largest))
