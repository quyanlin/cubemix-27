"""Recompute the return moments with a non-backtracking recurrence.

Input to the C++ calculation consists solely of two face actions and a
reflection on the stickers. The saved moments are read after the independent
calculation. Uses GMP, a machine with 64-bit limbs and a C++20 compiler.
"""
import argparse
from gmp_flags import gmp_flags
from pathlib import Path
import os
import subprocess
import tempfile
from check_actions import load, require, mul, inv
from rebuild import run_watch

HERE=Path(__file__).resolve().parent

def transform(nb, raw):
    # A B_0 = B_1, A B_1 = B_2+4 B_0, A B_j = B_(j+1)+3 B_(j-1).
    # Express A^s as sum(coeff[j] B_j) for s=0,...,2n.
    coeff=[1]
    for s in range(2*len(nb)-1):
        if s%2==0:
            require(not any(coeff[1::2]),"parity")
            value=sum(a*b for a,b in zip(coeff[::2],nb))
            require(value==raw[s//2],f"moment {s//2} failed")
        nxt=[0]+coeff
        for j in range(1,len(coeff)):
            nxt[j-1]+=coeff[j]*(4 if j==1 else 3)
        coeff=nxt

def verify(folder,n,threads):
    moves,slots=load(folder)
    mirror=bytes(slots.index(((p[0],p[1],-p[2]),a)) for p,a in slots)
    for g in (moves[0],moves[6]):
        require(mul(mirror,mul(g,mirror))==inv(g),"mirror generators")
    with tempfile.TemporaryDirectory() as td:
        out=Path(td)
        exe=out/"nonbacktracking"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O3","-pthread",
                        str(HERE/"nonbacktracking.cpp"),*gmp_flags("gmp"),"-o",str(exe)],check=True)
        inp=out/"generators"
        inp.write_text(" ".join(map(str,moves[0]+moves[6]+mirror))+"\n")
        output=out/"counts"
        with output.open("x") as dest, inp.open("r") as src:
            seconds=run_watch([exe,n,threads],dest,stdin=src)
        nb=[]
        for line in output.read_text().splitlines():
            i,*digits=map(int,line.split())
            require(i==len(nb) and len(digits)==i//16+1,"counter")
            x=0
            for digit in digits:
                require(0<=digit<2**64,"limb")
                x=(x<<64)+digit
            require(0<=x<=16**i,"count")
            nb.append(x)
        require(len(nb)==n+1,"degree")
    raw=[]
    for line in (folder/"results/gap/long.dat").read_text().splitlines():
        i,*digits=map(int,line.split())
        require(i==len(raw) and len(digits)==i//16+1,"original degree")
        raw.append(sum(t<<(j*64) for j,t in enumerate(digits)))
    require(len(raw)==501,"table")
    transform(nb,raw)
    print("Matched",n+1,"return counts by independent non-backtracking polynomials.",
          "Computation time",seconds,"s.")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spectral",type=Path)
    p.add_argument("--threads",default=1,type=int,choices=range(1,17))
    p.add_argument("--degree",default=500,type=int)
    a=p.parse_args()
    require(0<=a.degree<=500,"degree")
    verify(a.spectral.resolve(),a.degree,a.threads)
