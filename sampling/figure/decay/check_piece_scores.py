"""Independent checks of the fixed piece scores and the first simulation block.

From the package directory run python3 decay/check_piece_scores.py.
The calculation uses NumPy, sticker permutations and the frozen lookup
values. It does not use the search solver or a transition rate.
"""
from pathlib import Path
import sys
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
import audit as sticker

D=ROOT/'decay/numerical'
def tables():
    with (D/'features.bin').open('rb') as f:
        def read(n,kind='<f8'):
            a=np.fromfile(f,kind,count=n)
            assert a.size==n
            return a
        mixed=read(3*8*12*24**2).reshape(3,8*12*24**2)
        corner=read(8**2*24**2)
        layers=[]
        for r in range(6):
            k,n=read(2,'<i4')
            masks=read(n,'<i4')
            assert all(i.bit_count()==r+1 for i in masks.tolist())
            for _ in range(k):
                rank=read(1,'<i4')[0]
                w=np.zeros((4096,rank))
                w[masks]=read(n*rank).reshape(n,rank)
                layers.append((masks,w))
        meta=read(30).reshape(15,2)
        assert not f.read()
        assert np.allclose(np.sqrt(meta[:,1]),np.loadtxt(D/'scale.txt'),rtol=1e-14,atol=0.)
    return mixed,corner,layers

def score(mat,x):
    mixed,corner,layers=mat
    a=np.frombuffer(np.ascontiguousarray(x,dtype='S20'),np.uint8).reshape(-1,20).astype(np.int32)-65
    c=a[:,:8];e=a[:,8:]
    other=e%16+12*(e//16)
    features=np.zeros((len(x),15))
    ci=np.arange(8)*576*12
    ix=ci[None,:,None]+np.arange(12)*576+c[:,:,None]*24+other[:,None,:]
    for i,row in enumerate(mixed):features[:,i]=row[ix].sum((1,2))
    cc=576*np.arange(64).reshape(8,8)+24*c[:,:,None]+c[:,None,:]
    features[:,3]=corner[cc].sum((1,2))
    # Map every subset of edge slots to the pieces occupying them, carrying
    # one parity bit for the orientations. Build the table by doubling.
    perm=np.zeros((len(x),4096),np.int16)
    for i in range(12):
        d=2**i
        image=(1<<(e[:,i]%16))+(e[:,i]//16)*4096
        perm[:,d:d+d]=np.bitwise_xor(perm[:,:d],image[:,None])
    for col,(masks,w) in enumerate(layers,4):
        v=perm[:,masks]
        sgn=1-2*(v//4096)
        features[:,col]=(np.einsum("mir,ir->mi",w[v%4096],w[masks])*sgn).sum(axis=1)
    return features
def scores(m,x):
    return np.concatenate([score(m,x[i:i+512]) for i in range(0,len(x),512)])

def rng(seed):
    # Original 64-bit Mersenne Twister, with rejection before reduction.
    mask=2**64-1
    arr=[seed]
    for j in range(1,312):
        arr.append((6364136223846793005*(arr[-1]^(arr[-1]>>62))+j)&mask)
    def raw():
        while True:
            for j in range(312):
                z=(arr[j]&0xffffffff80000000)|(arr[(j+1)%312]&0x7fffffff)
                a=arr[(j+156)%312]^(z>>1)
                if z&1:a^=0xb5026f5aa96619e9
                arr[j]=a
                a^=(a>>29)&0x5555555555555555
                a^=(a<<17)&0x71d67fffeda60000
                a^=(a<<37)&0xfff7eee000000000
                yield a^(a>>43)
    stream=raw()
    def draw(n):
        limit=(1<<64)%n
        while True:
            v=next(stream)
            if v>=limit:return v%n
    return draw
def uniform(draw):
    corner=list(range(8));edges=list(range(12));parity=0
    for v in (corner,edges):
        for i in range(1,len(v)):
            j=draw(i+1)
            parity^=i!=j
            v[i],v[j]=v[j],v[i]
    if parity:edges[0],edges[1]=edges[1],edges[0]
    for pieces,radix,k in ((corner,3,8),(edges,2,16)):
        h=[draw(radix) for _ in pieces[1:]]
        h.append((-sum(h))%radix)
        for i,t in enumerate(h):pieces[i]+=t*k
    out=bytes(k+65 for k in corner+edges)
    sticker.sticker_state(out)
    return out
def from_stickers(state):
    out=bytearray(20)
    for source,t in enumerate(state[:24:3]):
        out[t//3]=65+source+8*(t%3)
    for source,t in enumerate(state[24::2]):
        out[8+(t-24)//2]=65+source+16*(t%2)
    return bytes(out)
def check_walk(mat):
    draw=rng(int((D/'control.seed').read_text()))
    n=2048
    roots=[];trajectories=[];at=[]
    for i in range(n):
        roots.append(uniform(draw))
        w=bytes(65+draw(18) for _ in range(52))
        state=sticker.ID
        for t,m in enumerate(w,1):
            state=state.translate(sticker.TURN[m])
            if 19<=t<=45 and len(sticker.reduce(w[:t]))>=19:
                trajectories.append(from_stickers(state));at.append(t-19)
    param=np.loadtxt(D/'controls.txt')[3:30]
    base=scores(mat,roots)
    z=base@param[:,1:].T+param[:,0]
    b=(1/(1+np.exp(-z))).mean(0)
    k=np.asarray(at)
    u=scores(mat,trajectories)
    z=(param[k,1:]*u).sum(1)+param[k,0]
    walk=np.bincount(k,1/(1+np.exp(-z)),minlength=27)/n
    check=np.column_stack((b,walk,np.bincount(k,minlength=27)/n))
    with np.load(D/'walks.npz') as raw:
        residual=abs(raw['blocks'][0]-check).max()
    print('Independent sticker replay of 2,048 uniform states and paths, maximum error',residual)
    assert residual<2.e-12
def main():
    if not __debug__:raise RuntimeError("Use Python with assertions enabled")
    mat=tables()
    for name in ['s17','s18','main','boost','omitted']:
        with np.load(D/(name+'.npz')) as f:
            x=f['x'];ref=f['f']
        value=scores(mat,x)
        gap=np.max(abs(value-ref))
        assert gap<5.e-11,(name,gap)
        print("Piece scores",name,len(x),"max absolute error",gap,flush=True)
    check_walk(mat)
if __name__=="__main__":main()
