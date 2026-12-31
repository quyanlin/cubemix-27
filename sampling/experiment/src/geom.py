"""Independent Cartesian reconstruction of the 18 fixed-centre turns."""
import itertools
from functools import lru_cache
import numpy as np
def cc(i):
    return np.array([1-2*(i&1), 1-2*((i>>1)&1), 1-2*(i.bit_count()%2)])
def ee(i):
    a=i//4
    z=np.zeros(3,int)
    z[(a+1)%3]=1-2*(i&1)
    z[(a+2)%3]=1-2*((i>>1)&1)
    return z
def frame(v):
    if np.count_nonzero(v)==3:
        # Slot 0 is the sticker with normal on the R-L axis. Remaining
        # slots run cyclically or anticyclically to match handedness.
        a=[0,1,2] if np.prod(v)>0 else [0,2,1]
    else:
        j=np.argmin(abs(v));a=[(j+1)%3,(j+2)%3]
    return np.diag(v)[:,a]

def moves(k):
    vecs=[cc(i) for i in range(8)] if k=='c' else [ee(i) for i in range(12)]
    slots=[(tuple(v),tuple(c)) for v in vecs for c in frame(v).T]
    ts=[]
    for f in range(6):
        a=f//2
        sign=(-1)**(f%2)
        M=np.zeros((3,3),int)
        M[a,a]=1;M[(a+2)%3,(a+1)%3]=-sign;M[(a+1)%3,(a+2)%3]=sign
        idx=[slots.index((tuple(M@v),tuple(M@c)) if v[a]==sign else (v,c)) for v,c in slots]
        idx=np.array(idx)
        ts.extend([idx,idx[idx],idx[idx[idx]]])
    return np.array(ts)
def mv(k,ori=True):
    m=moves(k)
    if ori:return m
    r=3 if k=='c' else 2
    return m[:,::r]//r
def toper(raw,kind):
    a=np.frombuffer(''.join(raw).encode(),dtype=np.uint8).reshape(-1,20).astype(int)-65
    if kind=='e':b,P,M,n=16,12,2,8
    else:b,P,M,n=8,8,3,0
    x=a[:,n:n+P]
    # Source piece with slot s at destination has twist o, so a source slot
    # s lands on destination slot (s+o)%M.
    i=np.argsort(x%b,axis=1)
    v=np.take_along_axis(x//b,i,axis=1)
    return (i[:,:,None]*M+(v[:,:,None]+np.arange(M))%M).reshape(-1,24)
def replay(v,kind):
    idx=mv(kind)
    p=np.arange(24)
    for z in v:
        p=idx[ord(z)-65,p]
    return p
def check(path):
    rows=[line.strip().split(',') for line in open(path)]
    for k in 'ce':
        perm=toper([x[2] for x in rows],k)
        ts=mv(k);n=0
        for row,x in zip(rows,perm):
            for w in row[3:]:
                if not w:continue
                p=x
                for z in w:
                    p=ts[ord(z)-65,p]
                if not np.array_equal(p,np.arange(24)):
                    raise ValueError((row,x,p))
                n+=1
        print(k,n,'ok')
if __name__=='__main__':
    import sys
    if len(sys.argv)>1:check(sys.argv[1])
    for k in 'ec':
        for ori in [False,True]:
            a=mv(k,ori)
            m=np.eye(a.shape[1])[a].mean(axis=0)
            print(k,ori,np.linalg.eigvalsh(m))
