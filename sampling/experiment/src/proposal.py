"""Proposal law of a prefix followed by a fixed-length enumeration."""
from fractions import Fraction
from functools import lru_cache
import sys,random
from stats import G,counts,nums,wt,size
import numpy as np

@lru_cache(None)
def completion(k,kind):
    if not k:return 1
    # kind 2 for the root, 0 after the first face on an axis, 1 after the other.
    z=3 if kind==2 else 2
    return (12*z*(completion(k-1,0)+completion(k-1,1))
        + (27*completion(k-1,1) if kind==0 else 0))

def prefix(L,k,rng):
    w=''
    last=-1
    for rem in range(L-1,k-1,-1):
        a=(completion(rem,0),completion(rem,1))
        u=rng.randrange(completion(rem+1,2 if last<0 else last%2))
        for f in range(6):
            same=(last//2==f//2)
            if same and (last%2 or f%2==0):continue
            unit=a[f%2]*(9 if same else 4)
            if u<3*unit:
                last=f
                w+=chr(65+3*f+u//unit)
                break
            u-=3*unit
        else:raise ValueError('normal word generator')
    return w

def qgiven(w,k):
    if not w:return Fraction(1)
    m,b=nums(w)
    return Fraction(9**b*4**(m-b)*completion(k,((ord(w[-1])-65)//3)%2),completion(k+m,2))

def length_probs(n,k,cut=32):
    # A fixed pilot mixture intended for several times. The first distribution
    # has twice the mass of the second. Only the relative weights matter.
    from collections import Counter
    mix=Counter()
    for h,j in ((3,n),(2,n+1),(1,n+3)):
        for (a,b),w in counts(j).items():
            L=a+2*b
            if k<L<=cut:mix[L]+=h*(18**(n+3-j))*w*size(a,b)
    return {L:v for L,v in sorted(mix.items())}

def uniform(rng):
    c=list(range(8));e=list(range(12));p=0
    for v in (c,e):
        for j in range(1,len(v)):
            i=rng.randrange(j+1)
            v[j],v[i]=v[i],v[j]
            p^=int(i!=j)
    if p:e[:2]=e[1::-1]
    for v,m,b in ((c,3,8),(e,2,16)):
        s=0
        for j in range(len(v)-1):
            i=rng.randrange(m)
            v[j]+=b*i
            s+=i
        v[-1]+=b*((-s)%m)
    return ''.join(chr(65+i) for i in c+e)

def pilot_data(path,N,B,n=27,k=18):
    rng=random.Random(1038414151881)
    dist=length_probs(n,k)
    with open(path,'x') as f:
        for _ in range(N):
            x=uniform(rng)
            ps=[]
            for i in range(B):
                u=rng.randrange(sum(dist.values()))
                for L,v in dist.items():
                    if u<v:
                        ps.append(prefix(L,k,rng))
                        break
                    u-=v
            print(x,*ps,file=f)
if __name__=='__main__':pilot_data(sys.argv[1],*map(int,sys.argv[2:]))
