"""Compare the Lean generator tables with the computational conventions.

Usage: python3 -B check_actions.py /path/to/spectral

This is an external calculation, separate from the Lean kernel check.
"""
from __future__ import annotations

import argparse
import ast
import itertools
import math
from pathlib import Path
import re
import runpy
from array import array
import os
import platform
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ONE = bytes(range(48))
BASE = list(range(0,24,3))+list(range(24,48,2))
BASE += [i for i in range(48) if i not in BASE]

def require(test, msg):
    if not test:
        raise ValueError(msg)

def mul(g,h):
    return bytes(g[i] for i in h)

def inv(g):
    v = bytearray(len(g))
    for i,a in enumerate(g):
        v[a]=i
    return bytes(v)

def orbit(gens, base):
    nodes = [base]
    rows = {base:ONE}
    for x in nodes:
        for s in gens:
            y = s[x]
            if y not in rows:
                rows[y] = mul(s,rows[x])
                nodes.append(y)
    return rows

class Chain:
    """Deterministic stabilizer chain with a full final Schreier test."""
    def __init__(self, gens):
        strong = set(gens)
        while True:
            levels = [sorted(g for g in strong if all(g[b]==b for b in BASE[:j]))
                      for j in range(48)]
            self.reps = [orbit(gs,b) for gs,b in zip(levels,BASE)]
            self.undo = [{y:inv(t) for y,t in row.items()} for row in self.reps]
            rem = self.schreier(levels)
            if rem == ONE:
                break
            require(rem not in strong,"Sifting failure")
            strong.add(rem)
        self.order = math.prod(map(len,self.reps))
        for g in gens:
            require(self.contains(g),"Missing original generator")

    def strip(self,g,start=0):
        for j in range(start,48):
            x = BASE[j]
            if g[x]==x:
                continue
            u = self.undo[j].get(g[x])
            if u is None:
                return g
            g = mul(u,g)
            if g==ONE:
                return ONE
        require(g==ONE,"Base does not determine the whole permutation")
        return g

    def schreier(self,levels):
        for j in reversed(range(48)):
            if len(self.reps[j]) == 1:
                continue
            for x,v in self.reps[j].items():
                for s in levels[j]:
                    h = mul(self.undo[j][s[x]], mul(s,v))
                    if h==ONE:
                        continue
                    g = self.strip(h,j+1)
                    if g!=ONE:
                        return g
        return ONE

    def contains(self,g):
        return self.strip(g)==ONE

def load(folder):
    src = (ROOT.parents[1]/"lean"/"Cube"/"StickerTables.lean").read_text()
    rows = ast.literal_eval(re.search(r'def table : List \(List ℕ\) := (\[.*?\])\s*\ndef next',
                                      src,re.S).group(1))
    require(len(rows)==6 and all(sorted(row)==list(range(48)) for row in rows),"Turns")
    data = runpy.run_path(str(folder/"src"/"audit.py"))
    result = []
    for f, row in enumerate(rows):
        g = ONE
        for a in range(3):
            g = mul(bytes(row),g)
            require(g==data["TURN"][65+3*f+a][:48],"Lean and archive disagree")
            result.append(g)
        require(mul(bytes(row),g)==ONE,"Order four")
    print("All 18 Lean sticker permutations agree with the archive.")
    return result, list(data["slots"]())

def groups(moves):
    orders = [73483200, math.factorial(8)*math.factorial(10)*3**7//2,
              math.factorial(8)*math.factorial(12)*3**7//2, 43252003274489856000]
    chains = []
    for faces,label,n in zip([[0,2],[0,1,2],[0,1,2,3],list(range(6))],"KLMG",orders):
        ch = Chain([moves[3*f] for f in faces])
        require(ch.order==n, "Group order of "+label)
        if chains:
            require(all(ch.contains(g) for row in chains[-1].reps for g in row.values()),
                    "Group inclusion")
        print(label, ch.order, "orbit lengths", [len(r) for r in ch.reps if len(r)>1],flush=True)
        chains.append(ch)
    require([t.order//s.order for s,t in zip(chains,chains[1:])]==[2177280,132,2048],
            "Indices")
    return chains

def corner(g):
    return bytes(g[3*i]//3 for i in range(8))

def edge(g):
    return bytes((g[24+2*i]-24)//2 for i in range(12))

def permute(p,z):
    return sum(1 << y for j,y in enumerate(p) if z>>j&1)

def source_flip(g):
    return sum((g[24+2*i]&1)<<i for i in range(12))

def flip_action(g,z):
    return permute(edge(g),z ^ source_flip(g))

def spatial(slots, kind):
    def mirror(label):
        p,i = label
        q=list(p)
        if kind==2:
            q[0],q[1] = q[1],q[0]
            i=[1,0,2][i]
        else:
            q[kind]*=-1
        return slots.index((tuple(q),i))
    return bytes(map(mirror,slots))

def representatives(base, gens, subgroup, act):
    # A right coset is indexed by x = rep(x)^(-1) base.
    reps, todo = {base:ONE},[base]
    for x in todo:
        for s in gens:
            y = act(inv(s),x)
            a = mul(reps[x],s)
            if y not in reps:
                reps[y]=a
                todo.append(y)
            h = mul(a,inv(reps[y]))
            require(act(h,base)==base and subgroup.contains(h),"Coset remainder")
            require(mul(h,reps[y])==a,"Table.law")
    return reps

def corner_space(moves):
    unit = bytes(range(8))
    H = [unit]
    for g in H:
        for m in (moves[0],moves[6]):
            p = mul(corner(m),g)
            if p not in H:
                H.append(p)
    require(len(H)==120,"H")
    # Labels pH. Both the spatial maps and the turns act from the left.
    number, labels = {},[unit]
    for p in H:
        number[p]=0
    arcs=[]
    for v in labels:
        row=[]
        for g in moves[:12]:
            p=mul(corner(g),v)
            if p not in number:
                for h in H:
                    number[mul(p,h)]=len(labels)
                labels.append(p)
            row.append(number[p])
        arcs.append(row)
    require(len(number)==40320 and len(labels)==336,"D")
    return labels,number,arcs

def check_mirrors(moves, slots, D):
    ds,number,arcs=D
    for kind,faces in enumerate(([1,0,2,3,4,5],[0,1,3,2,4,5],[2,3,0,1,4,5])):
        p=spatial(slots,kind)
        require(mul(p,p)==ONE,"Reflection")
        ef=edge(p)
        # Only flipX is used for L. The other two are needed for M.
        if kind==0:
            active={i for i in range(12) if any(edge(m)[i]!=i for m in moves[:9])}
            require(len(active)==10 and set(map(ef.__getitem__,active))==active,"W3 reflection")
        dmap = [number[mul(corner(p),v)] for v in ds]
        for i in range(336):
            require(dmap[dmap[i]]==i,"D reflection inverse")
        for f in range(6):
            m,t = 3*f,3*faces[f]+2
            require(mul(p,mul(moves[t],p))==moves[m],"Reflection action on stickers")
            if f<4:
                require(all(dmap[arcs[i][t]]==arcs[dmap[i]][m] for i in range(336)),
                        "D transport")
    print("All three reflection identities on the sticker, edge and D labels passed.")

def check_tables(moves, L, M, D):
    fixed = tuple(i for i in range(12) if all(edge(g)[i]==i for g in moves[:9]))
    require(len(fixed)==2,"L fixed edges")
    gens=moves[:12:3]
    A=representatives(fixed,gens,L,lambda g,x:tuple(edge(g)[j] for j in x))
    require(set(A)==set(itertools.permutations(range(12),2)),"M/L table")
    ds,number,_=D
    # Global (c,i,j,a,b) maps to base (i,j) and local (r c, r a, r b).
    # Global (d,i,j) maps to base (i,j) and local r d.
    # Check each factor of the product maps and their inverse separately.
    labels = set(range(12))-set(fixed)
    for x,r in A.items():
        require(set(r[:24])==set(range(24)),"Corner coordinates")
        require({edge(r)[i] for i in range(12) if i not in x}==labels,"Marked edges")
        require(len({number[mul(corner(r),v)] for v in ds})==336,"Coset coordinates")
        for g in gens:
            y=tuple(edge(inv(g))[i] for i in x)
            t=mul(mul(r,g),inv(A[y]))
            b=mul(inv(t),r)
            a=mul(A[y],inv(g))
            require(a==b,"Four-face transport")
            require(all(number[mul(corner(a),v)]==number[mul(corner(b),v)] for v in ds),
                    "D transport")
    require(132*(24*10*9+336)==285120+44352,"Four-face dimensions")
    print("Checked 132 right cosets and the 285120 + 44352 coordinate split.",flush=True)
    # In the cyclic frame the stabilizer M fixes the four-edge set 0xf00.
    origin=0xf00
    require(all(flip_action(g,origin)==origin for g in moves[:12]),"M frame")
    B=representatives(origin,moves[::3],M,flip_action)
    require(set(B)=={z for z in range(4096) if z.bit_count()%2==0},"G/M chart")
    for g in moves[::3]:
        invg=inv(g)
        sign=source_flip(invg)
        for x,r in B.items():
            y=flip_action(invg,x)
            require(flip_action(g,y)==x,"Pull inverse")
            require(flip_action(g,x)==(sign ^ permute(edge(g),x)),"Chart.flip")
            t=mul(mul(r,g),inv(B[y]))
            require(mul(inv(t),r)==mul(B[y],invg),"Chart.table on sticker coordinates")
            require(mul(edge(inv(t)),edge(r))==mul(edge(B[y]),edge(invg)),
                    "Chart.table on edge coordinates")
    print("Checked 2048 even flip sets, every generator remainder and affine sign.",flush=True)

def one(f):
    return struct.unpack("=i",f.read(4))[0]

def table(f,n,width):
    require(one(f)==n,"Matrix dimension")
    a=array("i")
    require(a.itemsize==4,"Int32")
    a.fromfile(f,n*width)
    return a

def check_four(path,moves,D):
    with path.open("rb") as f:
        for k,n in ((2,336),(4,24)):
            c=table(f,n,12)
            if k==2:
                ds,number,arcs=D
                require(c.tolist()==sum(arcs,[]),"D action")
            else:
                order=[0]
                for v in order:
                    for g in moves[:12]:
                        if g[v] not in order:
                            order.append(g[v])
                require(len(order)==24,"C size")
                require(c.tolist()==[order.index(g[v]) for v in order for g in moves[:12]],
                        "C action")
            d=math.perm(12,k)
            e=table(f,d,12)
            labels=table(f,d,k)
            lab=[tuple(labels[i:i+k]) for i in range(0,k*d,k)]
            require(set(lab)==set(itertools.permutations(range(12),k)),"Edge tuples")
            for m,g in enumerate(moves[:12]):
                p=edge(g)
                for i,x in enumerate(lab):
                    require(lab[e[12*i+m]]==tuple(p[z] for z in x),"Four-face action")
        require(not f.read(1),"End of four-face stream")
    print("Both pairs of four-face generator matrices agree entry by entry.",flush=True)

def check_six(path,moves,folder):
    rows=(folder/"results"/"gap"/"g.log").read_text().splitlines()
    counts={(int(r[1]),int(r[3])):(int(r[5]),int(r[7]))
            for r in (w.split() for w in rows[::2])}
    checked=0
    with path.open("rb") as f:
        for k in range(7):
            for h in range(2):
                if (k,h) in ((0,1),(6,0)):
                    continue
                require((one(f),one(f))==(k,h),"Block numbering")
                n,orbits=counts.pop((k,h))
                require(one(f)==orbits,"Column orbit count")
                arcs=table(f,n,18)
                # The archive uses the forward arc of move m. The operator
                # in the Lean file is its pullback for the inverse move.
                labels=[(z,i) for z in range(4096) if z.bit_count()==k
                        for i in range(12) if (z>>i)&1==h]
                d=len(labels)
                idx={a:j for j,a in enumerate(labels)}
                require(n==24*d==288*math.comb(11,k-h),"Block size")
                for m,g in enumerate(moves):
                    p,sign=edge(g),source_flip(g)
                    target=[]
                    for z,i in labels:
                        # Lean omits coordinate 11. The C++ code uses a
                        # smaller subset, breaking ties with the marked edge.
                        v=(4095^z) if z>>11 else z
                        a=permute(p,v)
                        if a.bit_count()>6 or (a.bit_count()==6 and not (a>>p[i]&1)):
                            a^=4095
                        require(a==permute(p,z),"Character modulo complement")
                        negative=(sign&v).bit_count()%2
                        require(negative==(sign&z).bit_count()%2,"Character sign")
                        target.append((idx[a,p[i]],negative))
                    for c in range(24):
                        start=18*c*d+m
                        delta=g[c]*d
                        for i,(a,negative) in enumerate(target):
                            t=delta+a
                            if arcs[start+18*i] != (~t if negative else t):
                                raise ValueError(f"Signed arc mismatch at {(k,h,c,i,m)}")
                    checked+=n
                if k==1:
                    # Test both coordinates of the contrast plane on all edge positions.
                    for i in range(12):
                        for s in ((1,-1,0),(0,1,-1)):
                            y=sum((-1)**(g[24+2*i]&1)*s[edge(g)[i]//4] for g in moves)
                            require(y==16*s[i//4],"Removed signed edge direction")
        require(not counts and not f.read(1),"End of six-face stream")
    require(checked==18*2048*288,"Total signed entries")
    print("Checked all",checked,"signed entries across the twelve six-face blocks.",flush=True)

def cpp_check(folder,moves,D):
    cc=os.environ.get("CXX","c++")
    src=folder/"src"
    args=[cc,"-std=c++20","-O2","-pthread","-fno-strict-aliasing",
          "-Wno-return-type","-I"+str(src/"gap")]
    if platform.machine() in ("arm64","aarch64"):
        args.append("-mcpu=native")
    else:
        args+=["-march=native","-I"+str(src/"portable")]
    with tempfile.TemporaryDirectory(prefix="cube-actions-") as tmp:
        for key in ("four","six"):
            exe=Path(tmp)/key
            path=exe.with_suffix(".dat")
            extra=["-DFOUR"] if key=="four" else []
            subprocess.run(args+extra+[str(ROOT/"emit.cpp"),"-o",str(exe)],check=True)
            with path.open("wb") as f:
                subprocess.run([str(exe)],cwd=folder,stdout=f,check=True)
            if key=="four":
                check_four(path,moves,D)
            else:
                check_six(path,moves,folder)

def main(folder,cpp):
    moves,slots = load(folder)
    K,L,M,G = groups(moves)
    D=corner_space(moves)
    check_mirrors(moves,slots,D)
    check_tables(moves,L,M,D)
    if cpp:
        cpp_check(folder.resolve(),moves,D)

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectral",type=Path)
    parser.add_argument("--cpp",action="store_true",help="Compare the actual C++ tables")
    args=parser.parse_args()
    main(args.spectral,args.cpp)
