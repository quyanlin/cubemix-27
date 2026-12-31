"""Bound the high projection on L from the integer norm columns.
Chebyshev polynomials are evaluated by the binomial formula.
Every root and final term is rounded upwards."""
from fractions import Fraction as F
from functools import cache
from math import isqrt,comb
from pathlib import Path
if not __debug__: raise RuntimeError
base=Path('results')
J=2177280
a=F(9165,10000)
r=F(91635,100000)
def root(x):
    j=10**24
    k=isqrt(x*j*j)
    return F(k+1,j)
def ceil(v):
    return F(-((-v.numerator*10**24)//v.denominator),10**24)
@cache
def polynomial(b,m):
    x=(2*a+F(1,3)-b)/(F(1,3)+b)
    assert x>1
    return sum(comb(m,2*i)*x**(m-2*i)*(x**2-1)**i for i in range(m//2+1))
def filter_bound(d,n,B,m,p,b,ss):
    t=polynomial(b,m)
    err=1+m*(m+1)//2+sum(1/(t*a**i) for i in range(1,p+1))
    total=(root(ss)/(t*a**p)+root(n)*err)/B
    return ceil(J*d*total**2)
def read(p):
    return [r.split() for r in p.read_text().splitlines()]
modes=[(-1,0,1,10**15,1)]
stream=iter(read(base/'gap/modes.dat'))
assert (base/'gap/modes.dat').read_bytes().startswith((base/'modes.dat').read_bytes())
for h in stream:
    k,e,d,s,n=map(int,h)
    assert n>0 and d>0
    for _ in range(n):assert len(next(stream))==2
    modes.append((k,e,d,s,n))
assert len(modes)==13
assert len(read(base/'modes.dat'))==sum(v[4]+1 for v in modes[1:7])
assert [abs(z[0]) for z in modes[7:]]==[4,5,13,14,14,14]
tracks=[]
for j,(k,e,d,s,dim) in enumerate(modes):
    if j<7:
        h,*t=read(base/'gap'/f'i{j}.log')
        B=2**(50 if j else 54)
        expected=f'filter 999 1099 86 30 M {B} N {J*dim} d {d} k {k} s {s}'
        assert h==expected.split()
        assert t[-1][:2]==['power','30'] and int(t[-1][2])>0
        term=filter_bound(d,J*dim,B,86,30,F(999,1099),int(t[-1][2]))
    else:
        groups=[]
        for row in read(base/'gap'/f'b{j}.log'):
            if row[0]=='index':groups.append([row])
            else:groups[-1].append(row)
        assert len(groups)==9
        if j in (7,8):groups[0]=read(base/'final'/f't{j}.log')
        term=0
        for bnum,(h,*t) in enumerate(groups):
            b,m,f=('249/277',124,8) if bnum==0 and j in (7,8) else ('31/35',42,20)
            n=J*dim//9;B=1<<49
            assert h==f'index {j} beta {bnum} b {b} m {m} f {f} M {B} N {n} d {d}'.split()
            assert n*9==J*dim and t[-1][:2]==['power',str(f)] and int(t[-1][2])>=0
            term+=filter_bound(d,n,B,m,f,F(b),int(t[-1][2]))/9
    assert term>=0
    tracks.append(term)
    print('v',j,'bound',float(term))
assert sum(tracks[:7])<F('.000025') and sum(tracks[7:])<F('.000264')
assert sum(tracks)<F('.00030')
print('Three-face sums',float(sum(tracks[:7])),float(sum(tracks[7:])),float(sum(tracks)))
upper=r+(1-r)*(F('1e-9')+F('.00030'))
assert upper<a
print('Upper on the proposed subspace',float(upper),'below',float(a))
