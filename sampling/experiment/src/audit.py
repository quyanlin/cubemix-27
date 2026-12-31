#!/usr/bin/env python3
"""Independent witness and one-sided confidence audit. Uses only Python's stdlib.
Run e.g. python3 src/audit.py results/confirm/a results/confirm/b
An extension batch need not exist. Use --partial only for monitoring a run.
"""
import argparse
import collections
from fractions import Fraction as F
import functools
import itertools
import math
from pathlib import Path
import statistics

if not __debug__: raise RuntimeError("Use ordinary Python, without -O.")
G=43252003274489856000
assert G==math.factorial(8)*math.factorial(12)*3**7*2**10
M=8
UNIT=10**14
VER=2**256
LOW=(4,8,12,16,20,24,28,32,40,50,60,75,100)
HIGH=tuple(range(50,701,50))+(730,)
# Count walks on the free product by first visits, independently of words.py.
def series(n):
    s=[0]; d=[0]; g=[1]
    def dot(a,b):return sum(x*y for x,y in zip(a,reversed(b)))
    for i in range(n):
        a=int(i==0)+2*s[-1]+3*d[-1]+12*dot(s,s)
        b=2*s[-1]+4*d[-1]+12*dot(s,d)
        h=18*dot(s,g)
        s.append(a);d.append(b);g.append(h)
    v={(0,0):g}
    for l in range(1,n+1):
        for b in range(l//2+1):
            x,y=(s,v[l-1,b]) if 2*b<l else (d,v[l-2,b-1])
            v[l,b]=[dot(x[:j+1],y[:j+1]) for j in range(n+1)]
    for j in range(n+1):
        assert sum(number(*ab)*xs[j] for ab,xs in v.items())==18**j
    return v
def number(l,b):
    k=l-b
    return math.comb(k,b)*3*2**(k-1)*6**(l-2*b)*9**b if l else 1
COEF=series(28)
def numerator(n,w):
    return G*COEF[w][n]
def pred(l,b,test):
    if l<17:return 100
    if l==17:return ((53,65,81,95),(42,56,100,100))[test][min(b,3)]
    return ((46,36,31,28,26,25,24,23,22),(36,31,28,25,23,22,21,20,19))[test][l-18]
PRED=[F(sum(number(l,b)*v[26]*pred(l,b,t) for (l,b),v in COEF.items() if l<=26),100*18**26) for t in (0,1)]

# Label each of the 48 moving stickers by (position, normal axis). The sign
# of its normal is fixed by its position, so no orientation matrices are used.
def slots():
    for i in range(8):
        x=(-1)**(i%2); y=(-1)**((i>>1)%2); z=x*y*(-1)**(i//4)
        for a in ([0,2,1] if i>=4 else [0,1,2]):yield ((x,y,z),a)
    for a in range(3):
        b=(a+1)%3;c=(a+2)%3
        for i in range(4):
            v=[0]*3;v[b]=(-1)**(i%2);v[c]=(-1)**(i//2)
            for r in (b,c):yield (tuple(v),r)
def turns():
    labels=list(slots());assert len(set(labels))==48
    for f in range(6):
        a=f//2;b=(a+1)%3;c=(a+2)%3;sign=1-2*(f%2)
        def spin(sticker):
            p,r=sticker
            if p[a]!=sign:return sticker
            q=list(p);q[b],q[c]=sign*p[c],-sign*p[b]
            return tuple(q),a if r==a else b+c-r
        k=labels
        for _ in range(3):
            k=list(map(spin,k))
            yield bytes(list(map(labels.index,k))+list(range(48,256)))
        assert list(map(spin,k))==labels
TURN={65+i:v for i,v in enumerate(turns())}
ID=bytes(range(48))
def sticker_state(x):
    assert len(x)==20
    target=[-1]*48; parity=0
    for raw,sz,m,base in [(x[:8],8,3,0),(x[8:],16,2,24)]:
        p=[(c-65)%sz for c in raw];o=[(c-65)//sz for c in raw]
        assert sorted(p)==list(range(len(p))) and min(o)>=0 and max(o)<m and sum(o)%m==0
        parity+=sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        for dest,j in enumerate(p):
            for k in range(m):
                target[base+m*j+k]=base+m*dest+(k+o[dest])%m
    assert parity%2==0 and sorted(target)==list(range(48))
    return bytes(target)
def apply(state,w):
    for c in w:state=state.translate(TURN[c])
    return state
def types(w):
    prev=-1;b=0
    for c in w:
        f=(c-65)//3
        assert 0<=f<6
        if f//2==prev//2:
            assert f==prev+1
            b+=1
        prev=f
    return len(w),b
def reduce(w):
    stack=[]
    for c in w:
        f,r=divmod(c-65,3)
        if not stack or stack[-1][0]!=f//2:stack.append([f//2,0,0])
        v=stack[-1];k=f%2+1
        v[k]=(v[k]+1+r)%4
        if not v[1] and not v[2]:stack.pop()
    return bytes(64+6*a+3*i+x for a,r,s in stack for i,x in enumerate((r,s)) if x)
def parse_root(row,given):
    x,*words=row.split(b',')
    assert x==given
    state=sticker_state(x)
    assert len(set(words))==len(words)
    total=[[0,0,0] for _ in range(2)];num=[0,0]
    small=False
    for w in words:
        l,b=types(w);assert l<=18 and apply(state,w)==ID
        h=int(l==18);num[h]+=1;small|=(l<=16)
        for i in range(3):total[h][i]+=numerator(26+i,(l,b))
    # score f
    f=0
    for j,c in enumerate(x[8:]):
        a=c-65
        f+=(3*int((a%16)//4==j//4)-1)*(1 if a<16 else -1)
    s,a=total;i,j=num;t=18**26
    primary=int(small or 1000*s[0]+1350*a[0]+(40*i+30*j+7*f)*t>=600*t)
    simple=int(100*s[0]>=11*t)
    t*=18
    h=max(0,min(600*t,(460-20*i-26*j-6*f)*t-650*s[1]-800*a[1]))
    if s[1]+a[1]>=t:bds=(0,)*10
    elif j>=14 or 5*(s[1]+a[1])>=2*t:bds=(4,4,4,4,3,2,2,1,1,1)
    elif j>=10 or 4*(s[1]+a[1])>=t:bds=(8,8,8,7,6,4,3,2,1,1)
    else:bds=(12,12,12,11,9,6,4,2,1,1)
    return (x,state,primary,simple,f,h,bds,s[1]+a[1],s[2]+a[2],len(words))
# From a complete syllable, count continuations via *syllables*.
CONT=[1,48]
for _ in range(27):CONT.append(48*CONT[-1]+648*CONT[-2])
@functools.lru_cache(None)
def iq(l,b,plus):
    if l==1:return F(18)
    num=(CONT[18]+27*CONT[17]*plus)*4**(l-b)*9**b
    return F(3*CONT[l+18]//2,num)
def extended(group,choice,ext,output,counters):
    assert 0<=choice<M
    x,state,_,_,_,control,bs,n27,n28,_=group[choice]
    offset=F(sum(q[5] for q in group)-M*control,1000*M*18**27)
    a,*requests=ext.split()
    b,*packets=output.split(b':')
    assert a==b==x and len(requests)==len(packets)==sum(bs)
    assert len(set(requests[:bs[0]]))==bs[0]
    likelihood=[F(n27,18**27),F(n28,18**28)]
    k=0
    for j,B in enumerate(bs,1):
        for _ in range(B):
            p,*suf=packets[k].split(b',')
            assert p==requests[k] and len(p)==j
            k+=1
            assert len(set(suf))==len(suf)
            inv=iq(*types(p),int(((p[-1]-65)//3)%2==0))
            y=apply(state,p)
            r=[0,0]
            for v in suf:
                assert len(v)==18 and apply(y,v)==ID
                key=types(p+v)
                r[0]+=numerator(27,key);r[1]+=numerator(28,key)
            for i in (0,1):likelihood[i]+=inv*F(r[i],B*18**(27+i))
            counters['prefixes']+=1;counters['suffixes']+=len(suf)
    deficit=[max(F(0),1-v) for v in likelihood]
    return deficit+[v+offset for v in deficit]
def readbatch(name,lo,hi,counters,partial=False,skip=False):
    def load(ending):
        with open(name+'.'+ending,'rb') as z:
            for r in z:
                assert r.endswith(b'\n')
                yield r[:-1]
    inputs=load('in');outputs=load('out');labels=load('labels')
    use=not skip and Path(name+'.values').exists()
    if use:ext=load('ext');out=load('values');sel=load('choice')
    U=[];n=m=0
    for a in outputs:
        b=next(outputs)
        v=[parse_root(q,next(inputs)) for q in (a,b)]
        counters['short_words']+=sum(z[-1] for z in v)
        bit,w=next(labels).split()
        assert bit in (b'0',b'1') and len(w)==26
        A,B=v[::(-1 if bit==b'1' else 1)]
        assert apply(A[1],w)==ID
        reduced=reduce(w)
        assert apply(A[1],reduced)==ID
        k=types(reduced)
        lo.append([A[2],B[2],A[3],B[3]]+[F(100*(A[2+t]-B[2+t])+B[4]-pred(*k,t),100)+PRED[t] for t in range(2)])
        n+=1
        if use:
            U.append(B)
            if len(U)==M:
                val=next(out,None)
                if val is None:assert partial;use=False
                else:
                    hi.append(extended(U,int(next(sel)),next(ext),val,counters))
                    m+=1
                U=[]
    if not partial:
        assert next(inputs,None)==next(labels,None)==None
        if use:
            assert not U and next(ext,None)==next(out,None)==next(sel,None)==None
    print(f'{name}: {n} pairs, {m} extension groups',flush=True)
    assert n and (not m or m*M<=n)
def audit_e(data,target,upper):
    # Return a LOWER bound on E, with fixed-point rounding away from rejection.
    # All divisions are integer floors, including for negative observations.
    stakes=HIGH if upper else LOW
    s=-1 if upper else 1
    vs=[(s*v*UNIT)//1 for v in data]
    t=-s*target*UNIT
    assert t.denominator==1
    shift=int(t);denom=1000*UNIT;total=0
    for r in stakes:
        a=VER
        for v in vs:
            factor=denom+r*(v+shift)
            assert factor>=0
            a=(a*factor)//denom
        total+=a
    return F(total,len(stakes)*VER)
def strength(a):
    return 'underflow' if not a else '%.7f'%(math.log(a.numerator)-math.log(a.denominator))
def summarize(rows,upper,targets):
    if not rows:return
    names=('upper27','upper28') if upper else ('primary26','simple26')
    print('means',*[f'{float(sum(col)/len(rows)):.10f}' for col in zip(*rows)])
    if not upper:print('raw indicator counts',*[sum(x) for x in list(zip(*rows))[:4]])
    for i,key in enumerate(names):
        data=[r[i-2] for r in rows]
        print(key,'stdev',round(statistics.pstdev(map(float,data)),8))
        for t in [F(1,4)]+targets.get(key,[]):
            assert F(22,100)<=t<=F(28,100)
            a=audit_e(data,t,upper)
            print(f'{key} t={float(t):.7f} ln E ~ {strength(a)} floor(E)={math.floor(a)} reject={a>=10**13}',flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--partial',action='store_true')
    p.add_argument('--lower-only',action='store_true')
    p.add_argument('--at',action='append',default=[],help='e.g. primary26=0.251')
    p.add_argument('names',nargs='+')
    args=p.parse_args()
    assert len(set(args.names))==len(args.names)
    targets=collections.defaultdict(list)
    for arg in args.at:
        k,v=arg.split('=');assert k in ('primary26','simple26','upper27','upper28')
        targets[k].append(F(v))
    lo=[];hi=[];ctr=collections.Counter()
    for name in args.names:readbatch(name,lo,hi,ctr,args.partial,args.lower_only)
    print('witnesses',dict(ctr))
    print('predictor expectations',PRED)
    summarize(lo,False,targets);summarize(hi,True,targets)
if __name__=='__main__':main()
