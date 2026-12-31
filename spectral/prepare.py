"""Reconstruct the candidate nodes and trial vectors used in Appendix A.3.

The exact checks in checks/two_face_*.py use the archived rational inputs.
This optional discovery step needs NumPy and SciPy. Last-place digits of
floating eigenvectors can depend on the numerical libraries.
"""
import argparse
import itertools
import os
import sys
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path

for k in ("OPENBLAS", "OMP", "MKL", "BLIS", "VECLIB_MAXIMUM"):
    os.environ[k + "_NUM_THREADS"] = "1"
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "src"))
from audit import TURN

# Gauss-Radau rule for the closed-walk moments, with the threshold fixed.
N=18370800
def moments(path):
    z=[]
    for i,s in enumerate(Path(path).read_text().splitlines()):
        j,*a=map(int,s.split())
        assert i==j and len(a)==i//16+1 and all(0<=v<2**64 for v in a)
        x=sum(v<<(64*k) for k,v in enumerate(a))
        assert 0<x<=16**i
        z.append(x*N)
    assert z[:3]==[N,4*N,28*N]
    return z
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def jacobi(v,n):
    a=[];b=[];p=[D(1)];q=[];hprev=D(1);last=D(0)
    for j in range(n):
        h=dot(p,v[j:]);k=dot(p,v[j+1:])
        assert h>0
        a.append(k/h-last);b.append(h/hprev if j else D(0))
        y=[0]+p
        for i,x in enumerate(p):y[i]-=a[-1]*x
        for i,x in enumerate(q):y[i]-=b[-1]*x
        q,p=p,y;last=k/h;hprev=h
    b.append(dot(p,v[n:])/hprev)
    return a,b
def anchor(a,b,r):
    p,q=D(1),D(0)
    for x,y in zip(a,b):q,p=p,(r-x)*p-y*q
    return a+[r-b[-1]*q/p]
def rule(mu,n,r,accurate=False):
    with localcontext() as ctx:
        ctx.prec=n*4+120
        t=D(r.numerator)/D(r.denominator)
        a,b=jacobi(list(map(D,mu[:2*n+1])),n);a=anchor(a,b,t)
        z=np.diag(np.sqrt(np.array(b[1:],float)),k=1)
        w,y=np.linalg.eigh(z+z.T+np.diag(np.array(a,float)))
        i=np.argmin(abs(w-float(t)))
        assert abs(w[i]-float(t))<1.e-7
        if not accurate:
            return mu[0]*sum(y[0,i:]**2), w[i:i+4]
        def refine(x):
            x=D(float(x))
            for _ in range(9):
                p,q,u,v=D(1),D(0),D(0),D(0)
                for aj,bj in zip(a,b):
                    p,q,u,v=(x-aj)*p-bj*q,p,p+(x-aj)*u-bj*v,u
                h=p/u;x-=h
                if abs(h)<D('1e-120'):break
            return x
        return [refine(x) for j,x in enumerate(w) if j!=i]
def make_nodes(mu,n,cut,name,precision=64):
    t=(6*cut-2)**2
    y=rule(mu,n,t,True)
    with localcontext() as ctx:
        ctx.prec=precision+20
        out=[10**precision,int(t*10**precision)]+[round(x*(10**precision)) for x in y]
    Path(name).write_text('\n'.join(map(str,out))+'\n')

# The six smaller cases are solved densely. The six larger ones use
# a sparse Hermitian eigensolver with a deterministic starting vector.
SCALE = 1 << 50
basis=[(0,1,30,927627829),(1,1,72,941769984),(1,1,72,934655027),
       (5,0,30,924654911),(44,0,20,959795081),(52,1,60,937525630)]
new=[(-4,3,450,919537569),(5,2,420,919028297),(13,2,280,916824349),
     (14,1,720,922743980),(-14,1,720,918701867),(14,2,1680,919315310)]

cm = np.array([list(g[:24]) for g in TURN.values()], dtype=int)
em = np.array([[(x-24)//2 for x in g[24:48:2]] for g in TURN.values()], dtype=int)
gen=[0,1,2,6,7,8]
C=sorted({i for m in gen for i in range(8) if cm[m,3*i]//3!=i})
E=sorted({i for m in gen for i in range(12) if em[m,i]!=i})
def orbit(k):
    if k==0:return list(range(6))
    v=[tuple(k//3**j%3 for j in range(6))]
    for q in v:
        for m in gen:
            x,_=permute(q,m)
            if x not in v:v.append(x)
    return sorted(v,key=encode)
def encode(q):
    if isinstance(q,int):return q
    return sum(3**i*a for i,a in enumerate(q))
def permute(q,m):
    if isinstance(q,int):return C.index(cm[m,3*C[q]]//3),0
    x=[0]*6;p=0
    for i,a in zip(C,q):
        j,r=divmod(int(cm[m,3*i]),3)
        x[C.index(j)]=a;p+=r*a
    return tuple((a-x[-1])%3 for a in x),p%3
def dense_arcs(k,e):
    v=orbit(k);qq=E if e else [None]
    for m in gen:
        a=[]
        for q in v:
            y,r=permute(q,m)
            for j in qq:
                a.append((v.index(y)*len(qq)+(E.index(em[m,j]) if e else 0),r))
        assert sorted(i for i,r in a)==list(range(len(a)))
        yield a

def dense(k,e,goal):
    n=len(orbit(k))*(7 if e else 1)
    p=np.zeros((n,n),complex)
    for a in dense_arcs(k,e):
        for i,(j,r) in enumerate(a):p[j,i]+=np.exp(2j*np.pi*r/3)/6
    assert np.max(abs(p-p.conj().T))<1e-12
    ev,v=np.linalg.eigh(p)
    i=np.argmin(abs(ev-goal*1e-9));assert abs(ev[i]-goal*1e-9)<1e-7
    x=v[:,i]
    x*=np.conj(x[abs(x).argmax()])/abs(x).max()
    b=x.imag/(3**.5/2)
    return round(float(ev[i])*10**15), [(round(float(a)*SCALE),round(float(y)*SCALE)) for a,y in zip(x.real+b*.5,b)]
def states(e):
    return [()] if e==0 else list(itertools.combinations(E,1 if e==1 else 2))
def matrices(k,e):
    x=orbit(abs(k));y=states(e)
    for m in gen:
        a=[]
        for q in x:
            p,t=permute(q,m)
            swap=False
            if k==-5:
                v=[cm[m,3*i]//3 for i in C]
                swap=bool(sum(b<a for i,a in enumerate(v) for b in v[i+1:])%2)
            elif k<0:
                v=[cm[m,3*i]//3 for i,h in zip(C,q) if q.count(h)==2]
                assert len(v)==2
                swap=v[0]>v[1]
            for pair in y:
                u=tuple(int(em[m,i]) for i in pair)
                sg=-1 if swap^(e==3 and u[0]>u[1]) else 1
                a.append((x.index(p)*len(y)+y.index(tuple(sorted(u))),t,sg))
        assert sorted(j for j,_,_ in a)==list(range(len(a)))
        yield a
def sparse(k,e,f):
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import eigsh
    n=len(orbit(abs(k)))*len(states(e))
    a=[];b=[];z=[]
    for u in matrices(k,e):
        for i,(j,t,h) in enumerate(u):
            a.append(j);b.append(i);z.append(np.exp(2j*np.pi*t/3)*h/6)
    p=csr_matrix((z,(a,b)),shape=(n,n))
    assert abs(p-p.conj().T).max()<1.e-12
    v,w=eigsh(p,k=4,which='LA',tol=1e-15,v0=np.sin(np.arange(n)*.1234))
    ix=np.argmin(abs(v-f*1.e-9));assert abs(v[ix]-f*1.e-9)<1.e-7,(k,e,v)
    y=w[:,ix];y*=np.conj(y[abs(y).argmax()])/abs(y).max()
    l=round(np.vdot(y,p@y).real*1e15/np.vdot(y,y).real)
    y1=y.imag/(3**.5/2)
    return l,[(round(float(a)*SCALE),round(float(b)*SCALE)) for a,b in zip(y.real+y1*.5,y1)]

def create(folder):
    make_nodes(moments(HERE/"results/gap/long.dat"), 212,
               F(91635, 100000), folder/"ru.nodes")
    with (folder/"modes.dat").open("x") as out:
        for solver, modes in ((dense, basis), (sparse, new)):
            for k, e, d, goal in modes:
                s, z = solver(k, e, goal)
                print(k, e, d, s, len(z), file=out)
                for x, y in z:
                    print(x, y, file=out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path, help="new directory for candidate inputs")
    a = cli.parse_args()
    if not __debug__:
        cli.error("Use Python with assertions enabled.")
    out = a.output.resolve()
    out.mkdir(exist_ok=False, parents=True)
    create(out)
    for name in ("ru.nodes", "modes.dat"):
        same = (out/name).read_bytes() == (HERE/"results"/"gap"/name).read_bytes()
        print(name, "byte-identical" if same else "differs from the archived input")
    print("Keep the original inputs for reproducing the recorded recurrences.")
