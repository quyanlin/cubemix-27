"""Additional tests of the sampler and the selective-repeat identity.

Uses NumPy for the original sampler. Neither the solver nor random numbers
are required. The interval checks concern the deterministic transformation of
uniform integers into requests. They cannot assess the source of randomness.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from types import SimpleNamespace
import sys
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import audit as A
import design as D
import refined as R
from proposal import uniform, prefix
if not __debug__:raise RuntimeError("Run without -O")


class Tape:
    def __init__(self,entries):self.entries=iter(entries)
    def randrange(self,n):
        expected,x=next(self.entries)
        assert n==expected and 0<=x<n
        return x
    def done(self):assert next(self.entries,None) is None


def reconstruct(s,parity):
    state=[c-65 for c in s]
    ix=state[:8],state[8:]
    turn=[]
    orient=[]
    for a,radix,m in zip(ix,(8,16),(3,2)):
        perm=[v%radix for v in a]
        assert sorted(perm)==list(range(len(a)))
        if radix==16 and parity:perm[0],perm[1]=perm[1],perm[0]
        reverse=[]
        for j in range(len(a)-1,0,-1):
            i=perm.index(j)
            reverse.append((j+1,i))
            perm[i],perm[j]=perm[j],perm[i]
        turn.extend(reversed(reverse))
        assert sum(v//radix for v in a)%m==0
        orient.extend((m,v//radix) for v in a[:-1])
    return turn+orient


def histories(y):
    A.sticker_state(y)
    tape=[reconstruct(y,b) for b in (0,1)]
    assert tape[0]!=tape[1]
    for v in tape:
        r=Tape(v)
        assert uniform(r).encode()==y
        r.done()


def uniforms(all_records=False):
    # Invert the two possible Fisher--Yates input histories. Only
    # the selected states, not the original random bytes, were archived.
    total=cheap=0
    for label in ('a','b') if all_records else ('a',):
        n=0
        path=Path('results/confirm')/label
        with path.with_suffix('.in').open('rb') as f,path.with_suffix('.labels').open('rb') as g:
            for line in g:
                pair=[next(f).strip(),next(f).strip()]
                flag=int(line[:1]);w=line[2:].strip()
                assert flag in (0,1) and len(w)==26
                assert D.invword(w.decode()).encode()==pair[flag]
                histories(pair[1-flag])
                total+=1;n+=1
                if not all_records and total==512:break
            if all_records:
                assert next(f,None) is None and n=={'a':16384,'b':32768}[label]
    if all_records:
        with open('results/focus/b.cheap','rb') as f:
            for line in f:
                histories(line.strip())
                cheap+=1
        assert cheap==4096*8*4
    print("Two distinct uniform-draw histories verified on",total+cheap,
          "states and all corresponding",total,"scrambles.",flush=True)


def words():
    c,e=D.actions()
    for i,t in enumerate(A.TURN.values()):
        assert bytes(map(int,c[i]))+bytes(24+int(v) for v in e[i])==t[:48]
    for n in [2,3,4,5,8,9,12,17,18,2**131,2**165-19]:
        bits=(n-1).bit_length()
        width=(bits+7)//8
        hi=(1<<bits)-1
        for v in [0,n//2,n-1]:
            stream=D.Stream()
            masked=v+((1<<(8*width))-(1<<bits))
            data=[hi,masked] if hi>=n else [masked]
            stream.b=b''.join(a.to_bytes(width,'little') for a in data)
            assert stream.randrange(n)==v and stream.i==len(stream.b)
    print("Checked 18 facelet maps and exact integer sampler boundary cases.")


def branches(last,remaining):
    # Derive the branch sizes from whole syllables, independently of
    # proposal.completion which recurs one letter at a time.
    intervals=[]
    for m in range(18):
        same=(last//6==m//6)
        if same and not (last%6<3<=m%6):continue
        r=remaining-1
        n=A.CONT[r]+(27*A.CONT[r-1] if m%6<3 else 0)
        intervals.append((m,n*(9 if same else 4)))
    total=sum(t for _,t in intervals)
    if last<0:assert 2*total==3*A.CONT[remaining]
    else:assert total==A.CONT[remaining]+(27*A.CONT[remaining-1] if last%6<3 else 0)
    start=0
    for m,n in intervals:
        yield m,total,start,start+n-1
        start+=n


def proposals():
    checked=0
    for k in range(2,11):
        # One path to each previous letter is sufficient. Subsequent
        # branches use only the previous face, its side and the length.
        paths={-1:([],[])}
        for i in range(k):
            nxt={}
            rem=18+k-i
            for prev,(seq,tape) in paths.items():
                for m,t,lo,hi in branches(prev,rem):
                    for u in (lo,hi):
                        w=seq+[m]
                        draws=tape+[(t,u)]
                        for j in range(i+1,k):
                            z,b,a,_=next(branches(w[-1],18+k-j))
                            w.append(z);draws.append((b,a))
                        rng=Tape(draws)
                        v=prefix(18+k,18,rng)
                        rng.done()
                        assert v==''.join(chr(65+a) for a in w)
                        inv=F(1)
                        for j,z in enumerate(w):
                            prev2=w[j-1] if j else -1
                            _,b,s,d=next(q for q in branches(prev2,k+18-j) if q[0]==z)
                            inv*=F(b,d-s+1)
                        assert inv==A.iq(*A.types(v.encode()),int(w[-1]%6<3))
                        checked+=1
                    nxt[m]=(seq+[m],tape+[(t,lo)])
            paths=nxt
    print("Checked both ends of all reachable proposal intervals,",checked,"paths.")


def exchangeability():
    count=0
    for sign in (-1,1):
        r=SimpleNamespace(side=lambda:sign,root=[F(0),F(0)])
        for v in product((F(-30),F(-1,2),F(0),F(1,10),F(1)),repeat=4):
            z=0
            for j in range(4):
                terms=v[j:]+v[:j]
                if sign*terms[0]<=0:terms=terms[:1]
                z+=R.share(r,1,terms)
            assert z==max(0,sum(v))
            count+=1
    print("Verified the selective-repeat identity on",count,"signed examples.")


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--all',action='store_true',help='Check every archived uniform state and every input walk.')
    opts=p.parse_args()
    words()
    uniforms(opts.all)
    proposals()
    exchangeability()
