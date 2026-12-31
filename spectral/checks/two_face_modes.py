"""Check the 12 trial vectors with the independent 48-sticker move routine.
All phases are computed as integer pairs in the Eisenstein ring. The bound
on the Hilbert--Schmidt norm also uses the two exact integer sums in gram.log.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
sys.path.insert(0,'src')
from audit import TURN
if not __debug__:raise RuntimeError
K=73483200
D=2**50
scale=10**15
moves=[TURN[t] for t in (65,66,67,71,72,73)]
C=tuple(i for i in range(8) if any(v[3*i]//3!=i for v in moves))
E=tuple(i for i in range(12) if any((v[24+2*i]-24)//2!=i for v in moves))
assert len(C)==6 and len(E)==7
S=[tuple(C.index(v[3*i]//3) for i in C) for v in moves]
group=[tuple(range(6))]
for g in group:
    for p in S:
        w=tuple(p[i] for i in g)
        if w not in group:group.append(w)
assert len(group)==120
def orbit(k):
    if not k:return list(range(6))
    base=[abs(k)//(3**i)%3 for i in range(6)]
    raw={tuple((base[j]-base[g[-1]])%3 for j in g) for g in group}
    return sorted(raw,key=lambda w:w[::-1])
def norm(x,y):
    assert ((2*x-y)**2+3*y*y)%4==0
    return ((2*x-y)**2+3*y*y)//4
def advance(q,edge,k,e,index):
    v=moves[index];g=S[index]
    phase=0;sign=1
    if k==0:dest=g[q]
    else:
        dest=[q[g.index(i)] for i in range(6)]
        dest=tuple((z-dest[-1])%3 for z in dest)
        phase=sum(a*(v[3*idx]%3) for idx,a in zip(C,q))%3
        if k<0:
            x,y=[g[j] for j in range(6) if q.count(q[j])==2]
            sign=1 if x<y else -1
    slot=tuple((v[24+2*i]-24)//2 for i in edge)
    if e==3 and slot[0]>slot[1]:sign=-sign
    return (dest,tuple(sorted(slot))),phase,sign
def verify(k,e,d,s,z):
    index={(q,b):j for j,(q,b) in enumerate((q,b) for q in orbit(k) for b in combinations(E,min(2,e)))}
    assert len(index)==len(z)
    p=[[0,0] for _ in z]
    for g in range(6):
        used=set()
        for key,i in index.items():
            w,t,sign=advance(*key,k,e,g)
            w2,t2,sign2=advance(*w,k,e,(2-g%3)+3*(g//3))
            assert w2==key and (t+t2)%3==0 and sign2==sign
            dest=index[w]
            assert dest not in used
            used.add(dest)
            x,y=z[i]
            for _ in range(t):x,y=-y,x-y
            p[dest][0]+=x*sign;p[dest][1]+=y*sign
        assert len(used)==len(z)
    n=sum(norm(x,y) for x,y in z)
    ss=sum(norm(a*scale-6*s*x,b*scale-6*s*y) for (a,b),(x,y) in zip(p,z))
    assert r<F(s,scale)<1
    return F(n*d,D**2),F(ss*d,(6*D*scale)**2)/(F(s,scale)-r)**2
r=F(91635,100000)
base=Path('results/gap')
stream=iter((base/'modes.dat').read_text().splitlines())
mass=F(1);tail=F(0);count=0
for line in stream:
    k,e,d,s,m=map(int,line.split())
    z=[tuple(map(int,next(stream).split())) for i in range(m)]
    assert k in (0,1,5,44,52,-4,13,14,-14) and e in range(4)
    assert 0<d<=2000 and all(abs(i)<2*D and abs(j)<2*D for i,j in z)
    if count>=6:
        f={4:4,5:4,13:0,14:3}[abs(k)]
        for q in orbit(k):
            assert sum(q.count(digit)==f for digit in range(3))==1
    u,v=verify(k,e,d,s,z)
    mass+=u;tail+=v;count+=1
assert count==12 and mass<4556 and tail<F('1.21e-19')
# For each g in K the real coefficient is an integer divided by 2 D^2 |K|.
# Two independent summations of its square, one before the Fourier transform
# and one after, must agree exactly.
raw=[line.split() for line in (base/'gram.log').read_text().splitlines()]
assert [row[0] for row in raw]==['direct','parseval']
assert all(len(row)==8 and all(0<=int(v)<1<<98 for v in row[1:]) for row in raw)
direct,frequency=[sum(int(v)<<(32*i) for i,v in enumerate(row[1:])) for row in raw]
assert direct>0 and 4*direct==3**5*frequency
tr2=F(direct,4*D**4*K)
# Rank at most 4555 is checked in two_face_rank.py.
bound=4555-2*(mass-tail)+tr2
assert 0<bound<F('1e-18')
hi=F(1+isqrt(bound.numerator*10**64//bound.denominator),10**32)
assert hi**2>=bound and hi<F('1e-9')
print('12 modes, trace',float(mass),'tail',float(tail),'trace2',float(tr2))
print('Hilbert-Schmidt error squared at most',float(bound),'norm at most',float(hi))
