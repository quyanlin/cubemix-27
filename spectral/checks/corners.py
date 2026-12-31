"""Check the pure D inequality directly with Python integers.
Compute the coset action on all 336 positions from the 48-sticker description.
Diagonalize the three commuting coordinate reflections by signed orbit sums
and perform fraction-free symmetric elimination on each of the eight blocks.
"""
from fractions import Fraction
from geometry import C,H,reflect
if not __debug__:raise RuntimeError
alpha=Fraction(7499,8000)
unit=tuple(range(8))
def mul(p,q):return tuple(p[i] for i in q)
def coset(p):return min(mul(p,h) for h in H)
labels=[unit];ids={unit:0};moves=[]
for rep in labels:
    row=[]
    for m in C[:12]:
        q=coset(mul(m,rep))
        if q not in ids:
            ids[q]=len(labels)
            labels.append(q)
        row.append(ids[q])
    moves.append(row)
n=len(labels)
assert n==336
for j,row in enumerate(moves):
    for i,t in enumerate(row):assert moves[t][i//3*3+2-i%3]==j
# Add the identity separately to each of the four face sums.
A=[[i,*z[:3],i,*z[3:6],i,*z[6:9],i,*z[9:]] for i,z in enumerate(moves)]
v=32*alpha
d=v.denominator
T=[[d]*n for _ in range(n)]
for i,row in enumerate(A):
    for j in row:
        T[i][j]+=v.numerator
        for k in A[j]:T[i][k]-=2*d
    for pair in (0,8):
        for r in range(8):
            j=row[pair+r]
            for s in range(8):
                T[i][A[j][pair+s]]+=d*(1 if (r<4)!=(s<4) else -1)
assert list(zip(*T))==list(map(tuple,T))
axis=[tuple(reflect(k)[3*i]//3 for i in range(8)) for k in range(3)]
flips=[]
for g in range(8):
    p=unit
    for k,a in enumerate(axis):
        if g>>k&1:p=mul(a,p)
    flip=[ids[coset(mul(p,l))] for l in labels]
    assert sorted(flip)==list(range(n))
    assert all(T[i][j]==T[flip[i]][flip[j]] for i in range(n) for j in range(n))
    flips.append(flip)
for l,x in enumerate(flips):
    for r,y in enumerate(flips):
        assert [x[i] for i in y]==flips[l^r]
reps=[i for i in range(n) if all(i<=f[i] for f in flips)]
assert len(reps)==42 and all(len({f[i] for f in flips})==8 for i in reps)
def eliminate(A):
    old=1;positive=0
    for i,row in enumerate(A):
        v=row[i];assert v>=0
        if v==0:
            assert all(x==0 for x in row[i:])
            continue
        for k in range(i+1,len(A)):
            z=A[k]
            for j in range(k,len(A)):
                value,r=divmod(v*z[j]-row[k]*row[j],old)
                assert r==0
                z[j]=value
        old=v;positive+=1
    return positive
ranks=[]
for character in range(8):
    # In an orthonormal basis of signed orbit sums, a block entry is
    # sum_g chi(g) T[i,g j]. All block entries are integral.
    sign=[(-1)**((character&g).bit_count()) for g in range(8)]
    block=[[sum(z*T[i][f[j]] for z,f in zip(sign,flips)) for j in reps] for i in reps]
    assert list(zip(*block))==list(map(tuple,block))
    ranks.append(eliminate(block))
assert sum(ranks)==288 and n-sum(ranks)==48
print('D: block ranks',ranks,'positive pivots',sum(ranks),'zero rows',n-sum(ranks))
