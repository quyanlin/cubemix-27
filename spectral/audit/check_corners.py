"""Direct integer rank-one factorization of the entire corner matrix.

Uses no reflection decomposition. Every positive pivot gives one real square
in Rubik.Factor. The final rows must vanish. Optional output writes the
integer columns z and positive rational weights w with A = sum(w z z^T).
The entries of each column before the recorded index are zero.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from check_actions import load,corner_space,require


def matrix(moves):
    _,_,arcs=corner_space(moves)
    n=len(arcs)
    c=32*Q(7499,8000)
    d=c.denominator
    # Construct four sums of powers for each face.
    C=[]
    for f in range(4):
        q=[]
        for i in range(n):
            r=arcs[i][3*f:3*f+3]
            j=i
            for t in r+[i]:
                j=arcs[j][3*f]
                require(j==t,"cyclic action")
            q.append(Counter([i]+r))
        require(all(q[i][j]==q[j][i] for i in range(n) for j in q[i]),"symmetry of C")
        for i,a in enumerate(q):
            b=Counter()
            for j,x in a.items():
                for k,y in q[j].items():
                    b[k]+=x*y
            require(b==Counter({j:4*x for j,x in a.items()}),"idempotent")
        C.append(q)
    A=[[d]*n for _ in range(n)]
    for signs,w in [((1,1,1,1),-2*d), ((1,-1,0,0),-d), ((0,0,1,-1),-d)]:
        rows=[]
        for i in range(n):
            r=Counter()
            for f,s in enumerate(signs):
                if s:
                    for j,v in C[f][i].items():
                        r[j]+=s*v
            rows.append(r)
        for i,r in enumerate(rows):
            for j,x in r.items():
                if w==-2*d:
                    A[i][j]+=c.numerator*x
                for k,y in rows[j].items():
                    A[i][k]+=w*x*y
    require(n==336 and all(A[i][j]==A[j][i] for i in range(n) for j in range(i)),
            "symmetric matrix")
    return A,d


def decompose(A,d,stream=None):
    """Bareiss elimination on the upper triangle, with exact remainders.

    If the current triangle is C and the last pivot was b, write
      C/b = z*z^T/(b*p) + C_next/p,   b*C_next = p*C - z*z^T.
    Here z is the current column and p is its diagonal entry.
    """
    prev=1
    rows=0
    n=len(A)
    digest=sha256()
    for i in range(n):
        p=A[i][i]
        z=A[i]
        require(p>=0,"negative pivot")
        if p==0:
            require(not any(z[i:]),"nonzero off-diagonal entry with vanishing pivot")
            continue
        g=gcd(*z[i:])
        weight=Q(g*g,d*p*prev)
        require(weight>0,"positive weight")
        record=[i,weight.numerator,weight.denominator,[v//g for v in z[i:]]]
        line=(json.dumps(record,separators=(",",":"))+"\n").encode("ascii")
        digest.update(line)
        if stream is not None:
            stream.write(line)
        for j in range(i+1,n):
            w=A[j]
            a=z[j]
            for k in range(j,n):
                val,rem=divmod(p*w[k]-a*z[k],prev)
                require(rem==0,"inexact elimination")
                w[k]=val
        prev=p
        rows+=1
    require(rows==288 and n-rows==48,"exact rank")
    print("Verified 288 positive terms and 48 zero rows on the full 336-dimensional matrix.")
    print("Factor witness SHA256",digest.hexdigest(),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectral",type=Path)
    parser.add_argument("--columns",type=Path,help="save [i,weight numerator,weight denominator,z[i:]]")
    args=parser.parse_args()
    moves,_=load(args.spectral)
    A,d=matrix(moves)
    print("All face averages and the integral matrix verified. Scale",d,flush=True)
    if args.columns:
        with args.columns.open("xb") as stream:
            decompose(A,d,stream)
    else:
        decompose(A,d)

if __name__=="__main__":
    main()
