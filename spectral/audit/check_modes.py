"""Audit the monomial actions, residuals and Gram scalar in two-face modes.

Optional --direct constructs every coefficient of the Gram kernel and
accumulates the exact sum of its squares, without the archive's transform.
The independent reader needs C++20 and GMP, including gmpxx.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import argparse
import os
import shlex
import shutil
import subprocess
import tempfile
from check_actions import load,edge,corner,inv,mul,require,ROOT

K=73483200
D=2**50
S=10**15
R=Q(91635,100000)

def parity(p):
    return sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2

def norm(v):
    x,y=v
    return x*x-x*y+y*y

def orient(v,r):
    x,y=v
    return [(x,y),(-y,x-y),(y-x,-x)][r%3]

def project(moves):
    test=moves[:3]+moves[6:9]
    A=[i for i in range(8) if any(corner(g)[i]!=i for g in test)]
    B=[i for i in range(12) if any(edge(g)[i]!=i for g in test)]
    require((len(A),len(B))==(6,7),"active pieces")
    transforms=[]
    for g in test:
        p=bytes(A.index(corner(g)[i]) for i in A)
        e=bytes(B.index(edge(g)[i]) for i in B)
        t=tuple(g[3*i]%3 for i in A)
        require(sum(t)%3==0 and parity(p)==parity(e),"legality")
        require(all(g[3*j+r]==3*corner(g)[j]+(g[3*j]+r)%3
                    for j in range(8) for r in range(3)),"corner twists")
        require(all(g[3*j+r]==3*j+r for j in set(range(8))-set(A)
                    for r in range(3)),"unmoved corners")
        require(all(g[24+2*j+r]==24+2*j+r for j in set(range(12))-set(B)
                    for r in range(2)),"unmoved edges")
        transforms.append((p,e,t))
    H=[bytes(range(6))]
    for p in H:
        for g,_,_ in transforms:
            v=mul(g,p)
            if v not in H:
                H.append(v)
    require(len(H)==120 and len(H)*243*2520==K,"cardinality")
    return H,transforms

def tags(k,H):
    if k==0:
        return list(range(6))
    w=[abs(k)//(3**i)%3 for i in range(6)]
    ls={tuple((w[i]-w[p[5]])%3 for i in p) for p in H}
    return sorted(ls,key=lambda z:z[::-1])

def change(k,label,p):
    if not k:
        return p[label],1
    x=tuple(label[i] for i in inv(p))
    new=tuple((a-x[-1])%3 for a in x)
    sign=1
    if k<0:
        indices=[p[j] for j in range(6) if label.count(label[j])==2]
        require(len(indices)==2,"oriented pair")
        sign=1 if indices[0]<indices[1] else -1
    return new,sign

def extend(k,z):
    freq={4:4,5:4,13:0,14:3}[abs(k)]
    v,=[a for a in range(3) if z.count(a)==freq]
    return tuple((x-v)%3 for x in z)

def action(k,ls,H,generators,extended):
    lookup={v:i for i,v in enumerate(ls)}
    maps={}
    for p in H:
        row=[]
        for i,x in enumerate(ls):
            y,sgn=change(k,x,p)
            row.append(sgn*(lookup[y]+1))
            if k:
                # A common translation of all six digits vanishes on every
                # active twist vector of sum zero.
                require(len({(x[j]-y[p[j]])%3 for j in range(6)})==1,"phase covariance")
                if extended:
                    w=extend(k,x)
                    h=extend(k,y)
                    require(all(w[j]==h[p[j]] for j in range(6)),"normalized phase covariance")
        require(sorted(map(abs,row))==list(range(1,len(ls)+1)),"signed permutation")
        maps[p]=row
    for p in H:
        for g in generators:
            expected=maps[mul(g,p)]
            actual=[maps[g][abs(j)-1]*(1 if j>0 else -1) for j in maps[p]]
            require(actual==expected,"sign cocycle")
    return maps

def residual(k,e,ls,transforms,actions,v,s):
    labs=list(combinations(range(7),min(e,2)))
    pos={p:i for i,p in enumerate(labs)}
    width=len(labs)
    require(len(v)==len(ls)*width,"dimension")
    acc=[[0,0] for _ in v]
    for p,g,t in transforms:
        seen=set()
        for i,x in enumerate(ls):
            j=actions[p][i]
            r=0 if k==0 else sum(q*a for q,a in zip(x,t))%3
            for l,h in enumerate(labs):
                mark=tuple(g[b] for b in h)
                neg=(j<0)^(e==3 and mark[0]>mark[1])
                out=(abs(j)-1)*width+pos[tuple(sorted(mark))]
                seen.add(out)
                a,b=orient(v[i*width+l],r)
                acc[out][0]+= -a if neg else a
                acc[out][1]+= -b if neg else b
        require(len(seen)==len(v),"generator is bijective")
    return sum(norm((a*S-6*s*x,b*S-6*s*y)) for (a,b),(x,y) in zip(acc,v))

def check(folder):
    moves,_=load(folder)
    H,transforms=project(moves)
    gens=[transforms[i][0] for i in (0,3)]
    # An inactive coordinate gives a character sum 1+omega+omega^2.
    for a,b in product(range(3),repeat=2):
        phases=Counter((a*x+b*y)%3 for x,y in product(range(3),repeat=2))
        require(phases==(Counter({0:9}) if a==b==0 else Counter({0:3,1:3,2:3})),
                "extension cancellation")
    # Edge reorderings on ordered pairs give the action on alternating pairs.
    for p in permutations(range(7)):
        for i,j in combinations(range(7),2):
            a,b=p[i],p[j]
            for _,g,_ in transforms[::3]:
                s=(a>b)^(g[min(a,b)]>g[max(a,b)])
                require(s==(g[a]>g[b]),"edge sign")
    results=folder/"results"/"gap"
    data=iter((results/"modes.dat").read_text().splitlines())
    output=[" ".join(str(parity(p)) for p in H)]
    total=Q(1)
    tail=Q(0)
    count=0
    for row in data:
        count+=1
        k,e,d,s,n=map(int,row.split())
        require(0<d<=2000 and R<Q(s,S)<1,"mode constants")
        v=[tuple(map(int,next(data).split())) for _ in range(n)]
        require(all(abs(x)<2*D and abs(y)<2*D for x,y in v),"coefficient range")
        ls=tags(k,H)
        perm=action(k,ls,H,gens,count>=7)
        error=residual(k,e,ls,transforms,perm,v,s)
        total+=Q(d*sum(map(norm,v)),D*D)
        tail+=Q(d*error,(6*S*D)**2)/(Q(s,S)-R)**2
        output.append(f"{e} {d} {len(ls)} {n//len(ls)}")
        output.extend(f"{x} {y}" for x,y in v)
        ids=[0]*len(ls) if not k else [sum(a*3**j for j,a in enumerate(q)) for q in ls]
        output.append(" ".join(map(str,ids)))
        output.extend(" ".join(map(str,perm[p])) for p in H)
    require(count==12 and total<4556 and tail<Q(121,10**21),"residual budget")
    a,b=[sum(int(x)<<(32*j) for j,x in enumerate(row.split()[1:]))
         for row in (results/"gram.log").read_text().splitlines()]
    require(4*a==243*b,"archive norm fields")
    val=4555-2*(total-tail)+Q(a,4*D**4*K)
    require(0<val<Q(1,10**18),"GramCheck")
    print("Verified the signed actions, phases and nine-fold extension cancellation.")
    print("Squared error bound",float(val),"< 1e-18. Rational comparison passed.",flush=True)
    return ("\n".join(output)+"\n").encode(),a

def direct(data,a):
    cc=os.environ.get("CXX","c++")
    flags=["-lgmpxx","-lgmp"]
    if shutil.which("pkg-config"):
        res=subprocess.run(["pkg-config","--cflags","--libs","gmpxx"],text=True,capture_output=True)
        if not res.returncode:
            flags=shlex.split(res.stdout)
    with tempfile.TemporaryDirectory(prefix="cube-direct-") as tmp:
        exe=Path(tmp)/"direct"
        subprocess.run([cc,"-O3","-std=c++20",str(ROOT/"direct_gram.cpp"),"-o",str(exe),*flags],
                       check=True)
        text=subprocess.check_output([str(exe)],input=data)
        n,number=map(int,text.split())
        require(n==K and number==a,"direct GMP enumeration")
        print("Direct enumeration used",n,"group elements. Exact Gram integer",number)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectral",type=Path)
    parser.add_argument("--direct",action="store_true")
    args=parser.parse_args()
    data,a=check(args.spectral)
    if args.direct:
        direct(data,a)
