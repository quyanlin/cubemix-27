"""Optional independent audit of the three-face actions against sticker turns.

Stream the recorded integer tables. Rebuild the cosets and their stabilizer
actions using images of individual stickers and a direct orbit partition.
"""
from array import array
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path
import struct,sys
from geometry import C,E,TURN,H,active

if not __debug__:raise RuntimeError('Enable assertions')
data=open(sys.argv[1],'rb') if len(sys.argv)==2 else sys.stdin.buffer
def one():return struct.unpack('=i',data.read(4))[0]
def ints(n):
    # Read as bytes so the input can also be a pipe.
    x=array('i')
    assert x.itemsize==4
    s=data.read(4*n)
    assert len(s)==4*n
    x.frombytes(s)
    return x
def table(n,r=9):
    assert one()==n
    return ints(n*r)
twist=[]
for m,q in enumerate(TURN.values()):
    t=tuple(q[3*i]%3 for i in range(8))
    twist.append(t)
    cc=list(ints(8));ee=list(ints(12))
    assert [cc[j] for j in C[m]]==[i+8*t[i] for i in range(8)]
    assert [ee[j] for j in E[m]]==[i+16*((q[24+2*i]-24)%2) for i in range(12)]
print('All 18 turns agree on every sticker.',flush=True)
# Right cosets encoded by destination-to-source permutations.  Build the
# 336 cosets once in lexicographic order without multiplying any cube objects.
perm={}
for x in permutations(range(8)):
    if x in perm:continue
    for h in H:
        image=tuple(h[v] for v in x)
        assert image not in perm
        perm[image]=x
assert len(perm)==40320 and len(set(perm.values()))==336
I=tuple(i for i in range(8) if i not in active)
edge=tuple(i for i in range(12) if E[0][i]!=i or E[6][i]!=i)
rest=tuple(i for i in range(12) if i not in edge and E[3][i]!=i)
assert len(I)==2 and len(rest)==3 and len(edge)==7
def cosets(extended):
    # Return one row per generator for each representative.  The
    # stabilizer image and twist are recovered by matching pieces.
    base=[tuple(range(8))]
    seen={base[0]:0};operations=[]
    for state in base:
        for m in range(9):
            w=[None]*8
            for i,v in enumerate(state):w[C[m][i]]=(v+8*twist[m][i])%24
            dest=list(perm[tuple(v%8 for v in w)])
            if not extended:
                for z in I:
                    j=dest.index(z);dest[j]=w[j]
                dest[dest.index(active[-1])]+=8*((-sum(v//8 for v in dest))%3)
            k=tuple(dest)
            if k not in seen:seen[k]=len(base);base.append(k)
            h=[None]*8;turn=[None]*8
            for src,dst in zip(w,dest):
                h[src%8]=dst%8
                turn[src%8]=(src//8-dst//8)%3
            assert tuple(h) in H and sum(turn)%3==0
            assert extended or all(turn[i]==0 for i in I)
            s=tuple(active.index(h[i]) for i in active)
            operations.append((seen[k],s,tuple(turn[i] for i in active),turn[I[0]],turn[I[1]]))
    assert len(base)==(336 if extended else 3024)
    return base,operations

@lru_cache(None)
def edgematrix(e):
    if e==0:start=[rest]
    elif e==1:start=[rest+(v,) for v in edge]
    else:start=[rest+v for v in combinations(edge,2)]
    num={v:j for j,v in enumerate(start)}
    out=array('i')
    for x in start:
        for m in range(9):
            y=tuple(E[m][v] for v in x)
            change=(len(y)==5 and y[3]>y[4])
            if change:y=y[:3]+(y[4],y[3])
            if y not in num:num[y]=len(start);start.append(y)
            d=num[y]
            out.append(-d-1 if e==3 and change else d)
    assert len(num)==720*(1,7,21,21)[e]
    return out

@lru_cache(None)
def labels(k,extended):
    if k is None:return ((),)
    if k==0:return tuple(range(6))
    digits=tuple(abs(k)//(3**i)%3 for i in range(6))
    seen=set()
    for h in H:
        q=[digits[active.index(h[i])] for i in active]
        seen.add(tuple((v-q[-1])%3 for v in q))
    arr=sorted(seen,key=lambda q:q[::-1])
    if extended:
        freq={4:4,5:4,13:0,14:3}[abs(k)]
        def choose(q):
            d,=[i for i in range(3) if q.count(i)==freq]
            return tuple((v-d)%3 for v in q)
        arr=[choose(q) for q in arr]
    return tuple(arr)
@lru_cache(None)
def transition(k,extended,s,t):
    if k is None:return [(0,0)]
    if k==0:return [(i,0) for i in s]
    lab=labels(k,extended)
    index={q:i for i,q in enumerate(lab)}
    p=[s.index(i) for i in range(6)]
    out=[]
    for q in lab:
        w=tuple(q[u] for u in p)
        if not extended:w=tuple((i-w[-1])%3 for i in w)
        phase=sum(x*y for x,y in zip(q,t))%3
        if k<0:
            a,b=[i for i,d in enumerate(q) if q.count(d)==2]
            phase+=3*(s[a]>s[b])
        out.append((index[w],phase))
    return out
params=[(None,0,1)]
records=iter(Path('results/gap/modes.dat').read_text().splitlines())
for row in records:
    k,e,d,s,dim=map(int,row.split())
    params.append((k,e,dim))
    for _ in range(dim):next(records)
assert len(params)==13
nc=ne=0
for extended in (False,True):
    bases,ops=cosets(extended)
    for j in (range(7,13) if extended else range(7)):
        k,e,dim=params[j]
        tag=labels(k,extended);c=len(tag)
        length=len(bases)*c
        edge_action=edgematrix(e)
        assert length*len(edge_action)//9==2177280*dim//(9 if extended else 1)
        for beta in range(9 if extended else 1):
            assert one()==j
            if extended:assert one()==beta
            else:assert table(3024,8)==array('i',(a for b in bases for a in b))
            mat=table(length);ph=table(length)
            assert table(len(edge_action)//9)==edge_action
            ne+=len(edge_action)
            for row,(dst,s,t,u,v) in enumerate(ops):
                base,m=divmod(row,9)
                x=9*base*c+m
                add=(beta%3)*u+(beta//3)*v
                for new,h in transition(k,extended,s,t):
                    assert mat[x]==dst*c+new
                    assert ph[x]==(h//3)*3+(h+add)%3
                    x+=9
            nc+=length*9
            if not extended:
                hasmark=k in (0,1)
                num=length if hasmark else 0
                correct=table(num,3)
                assert one()==num
                phase=ints(num)
                if hasmark:
                    def mark(i):
                        if i not in active:return -1
                        if k==0:return active.index(i)
                        v=[int(i==u) for u in active]
                        return tag.index(tuple((x-v[-1])%3 for x in v))
                    for i,rep in enumerate(bases):
                        pos=[next(z for z,elem in enumerate(rep) if elem%8==u) for u in range(8)]
                        for q in active:
                            r=i*c+mark(q)
                            assert list(correct[3*r:3*r+3])==[mark(pos[z]) for z in (q,*I)]
                            assert phase[r]==(-(rep[pos[q]]//8)%3 if k else 0)
        print('term',j,'bases',len(bases),'label dimension',dim,'extensions',9 if extended else 1,flush=True)
    transition.cache_clear()
assert data.read(1)==b''
print('Induced corner and phase entries',nc,'signed edge entries',ne,'all agree.')
