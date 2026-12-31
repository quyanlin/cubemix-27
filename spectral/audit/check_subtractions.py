"""Verify the label maps for the three-face initial subtractions.

Input is the unmodified archive's transports executable. In each factor
we check the intertwining relation, including the phase for a one-sticker
Fourier coordinate. See Cube/Subtractions.lean.
"""
from __future__ import annotations
import argparse
from array import array
from collections import Counter
from itertools import permutations
import struct
import subprocess
from pathlib import Path
from check_actions import load,corner,edge,corner_space,inv,mul,require
from check_modes import tags,project


def block(src,n):
    item=array("i")
    require(item.itemsize==4,"int32")
    raw=src.read(n*4)
    require(len(raw)==n*4,"truncated table")
    item.frombytes(raw)
    return item

def read(src):
    return struct.unpack("=i",src.read(4))[0]

def table(src,d,w):
    require(read(src)==d,"table header")
    return block(src,d*w)

def check(src,moves):
    H,_=project(moves)
    _,D,_=corner_space(moves)
    turns=moves[:9]
    edges=list(map(edge,turns))
    pts=list(map(corner,turns))
    active=[i for i in range(8) if i!=pts[0][i] or i!=pts[6][i]]
    inactive=[i for i in range(8) if i not in active]
    activeE=[i for i in range(12) if i!=edges[0][i] or i!=edges[6][i]]
    extra=[i for i in range(12) if i not in activeE and edges[3][i]!=i]
    require((len(active),len(inactive),len(activeE),len(extra))==(6,2,7,3),"marked positions")
    block(src,18*20)
    for j in range(4):
        require(read(src)==j,"mode ordering")
        nc=3024*(1 if not j else 6)
        ne=720*(1 if not j else 7)
        reps=table(src,3024,8)
        cm=table(src,nc,9)
        phases=table(src,nc,9)
        em=table(src,ne,9)
        ct=table(src,nc if j else 0,3)
        require(read(src)==(nc if j else 0),"phase length")
        cp=block(src,nc if j else 0)
        positions=[]
        orientation=[]
        pure=[]
        for k in range(3024):
            w=reps[8*k:8*k+8]
            p=inv(bytes(a%8 for a in w))
            positions.append(p)
            orientation.append([w[i]//8 for i in p])
            pure.append(D[p])
        require(len(Counter(pure))==336 and set(Counter(pure).values())=={9},"pure D projection")
        if not j:
            # The term testing whether the corner permutation coset is the
            # base coset must not depend on the two inactive twists.
            for i,p in enumerate(positions):
                require((pure[i]==0)==(p==bytes(range(8))),"base coset")
        if j>=2:
            characters=tags(1,H)
            mark=[active[next(i for i in range(6) if
                  tuple((int(i==t)-int(i==5))%3 for t in range(6))==u)] for u in characters]
        else:
            mark=active
        marker=lambda x:mark.index(x) if x in active else -1
        for i in range(nc):
            k=i//6 if j else i
            p=positions[k]
            label=mark[i%6]
            if j:
                require(list(ct[3*i:3*i+3])==[marker(p[b]) for b in [label,*inactive]],
                        "correction coordinates")
            for m,g in enumerate(turns):
                a=cm[9*i+m]
                b=a//6 if j else a
                q=positions[b]
                require(pure[b]==D[mul(pts[m],p)],"D image")
                for u in inactive:
                    require(q[u]==pts[m][p[u]],"inactive position")
                    require((orientation[b][u]-orientation[k][u])%3==g[3*p[u]]%3,
                            "inactive sticker image")
                ph=phases[9*i+m]
                if j:
                    require(q[mark[a%6]]==pts[m][p[label]],"marked position")
                if j in (0,1):
                    require(ph==0,"real correction")
                else:
                    # Coordinate z(c) represents sum_r omega^r u(c,r).
                    # Under a forward turn the coefficient picks up omega^-twist.
                    change=(cp[a]-cp[i]-ph)%3
                    require(change==(-g[3*p[label]])%3,"single-sticker Fourier embedding")
        # A kernelE coefficient looks only at two entries of the marked
        # tuple. Projecting onto ANY two entries commutes with these moves.
        labels=[tuple(extra)] if not j else [(*extra,e) for e in activeE]
        seen={x:i for i,x in enumerate(labels)}
        for i,x in enumerate(labels):
            for m,e in enumerate(edges):
                y=tuple(e[k] for k in x)
                if y not in seen:
                    seen[y]=len(labels)
                    labels.append(y)
                require(em[i*9+m]==seen[y],"ordered tuple transport")
        require(len(labels)==ne and set(labels)==set(permutations(extra+activeE,len(labels[0]))),
                "marked edge tuples")
        print("Term",j,"verified",9*nc,"corner rows and",9*ne,"edge rows.",flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spectral",type=Path)
    args=p.parse_args()
    folder=args.spectral.resolve()
    moves,_=load(folder)
    with subprocess.Popen([str(folder/"work"/"transports")],cwd=folder,stdout=subprocess.PIPE) as task:
        try:
            check(task.stdout,moves)
            while task.stdout.read(2**20):
                pass
        finally:
            task.stdout.close()
        require(task.wait()==0,"transport executable")
    print("All nontrivial three-face subtraction maps passed.")

if __name__=="__main__":
    main()
