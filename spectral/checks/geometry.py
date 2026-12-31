"""Independently construct the moves, group orders and edge scores."""
from math import factorial
import sys
sys.path.insert(0,'src')
from audit import TURN,slots
if not __debug__:raise RuntimeError("assertions required")
positions=list(slots())
C=[tuple((v[3*i]//3) for i in range(8)) for v in TURN.values()]
E=[tuple((v[24+2*i]-24)//2 for i in range(12)) for v in TURN.values()]
def sign(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2
def group(*generators):
    idp=tuple(range(len(generators[0])))
    done={idp};todo=[idp]
    for a in todo:
        for g in generators:
            b=tuple(g[i] for i in a)
            if b not in done:todo.append(b);done.add(b)
    return done
for num,(cube,c,e) in enumerate(zip(TURN.values(),C,E)):
    assert sign(c)==sign(e)
    flip=[(cube[24+2*i]-24)%2 for i in range(12)]
    twist=[cube[3*i]%3 for i in range(8)]
    assert sum(flip)%2==sum(twist)%3==0
    if num<12:assert all(f==((i>=8)^(e[i]>=8)) for i,f in enumerate(flip))
    for i,j in enumerate(e):
        assert all(cube[24+2*i+h]==24+2*j+((h+flip[i])%2) for h in range(2))
    for i,j in enumerate(c):
        assert all(cube[3*i+h]==3*j+(h+twist[i])%3 for h in range(3))
for i in range(12):
    for z in [(1,-1,0),(0,1,-1)]:
        total=sum((-1)**((v[24+2*i]-24)%2)*z[(v[24+2*i]-24)//8] for v in TURN.values())
        assert total==16*z[i//4]
print('18 moves, edge change of frame and single-edge eigenvalue: verified')
H=group(C[0],C[6])
assert len(H)==120 and len(group(E[0],E[6]))==5040
assert len(group(*(tuple(TURN[j][i] for i in range(24)) for j in (65,71))))==29160
active=sorted(set(i for g in H for i,j in enumerate(g) if i!=j))
assert active==[0,1,2,4,5,6]
for faces,expected in [((0,6),7),((0,6,3),10),((0,6,3,9),12)]:
    assert len({i for m in faces for i,j in enumerate(E[m]) if i!=j})==expected
N1=120*3**5*factorial(7)//2
N2=factorial(8)*factorial(10)*3**7//2
N3=factorial(8)*factorial(12)*3**7//2
N4=N3*2**11
assert [N2//N1,N3//N2,N4//N3]==[2177280,132,2048]
print('K,L,M,G orders',N1,N2,N3,N4)
def reflect(axis):
    def mirror(t):
        pos,n=t; z=list(pos);z[axis]*=-1
        return positions.index((tuple(z),n))
    return tuple(map(mirror,positions))
for axis in (0,2):
    p=reflect(axis)
    assert all(p[p[i]]==i for i in range(48))
    for j in (0,3,6):
        target=(3-j if j in (0,3) and axis==0 else j)+2
        assert all(p[TURN[65+j][p[i]]]==TURN[65+target][i] for i in range(48))
    if axis==2:Z=tuple(p[3*i]//3 for i in range(8))
