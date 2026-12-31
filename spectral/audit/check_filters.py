"""Check the constants in Run.bound using exact rational recurrences.

This consumes the already computed integer final norms. It does not run the
large recurrences again. Run from any directory with the spectral folder
as the only argument.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
from functools import lru_cache
import argparse


def check(test, reason):
    if not test:
        raise ValueError(reason)


def upper_sqrt(n):
    unit = 10**27
    m = isqrt(n*unit**2)
    r = Q(m+(m*m<n*unit**2),unit)
    check(r>=0 and r*r>=n,"Root enclosure")
    return r


@lru_cache(None)
def gain_allowance(a,b,m,f):
    z=(2*a+Q(1,3)-b)/(Q(1,3)+b)
    check(0<b<a and z>1,"Filter interval")
    x,y=Q(1),z
    for _ in range(m):
        x,y=y,2*z*y-x
    v=Q(1)+Q(m*(m+1),2)
    for _ in range(f):
        x*=a
        v+=1/x
    return x,v


def bound(a,b,m,f,ss,B,entries,pair):
    gain,allowance=gain_allowance(a,b,m,f)
    E=upper_sqrt(entries)/(B if pair else 2*B)
    F=upper_sqrt(ss)/B
    check(ss>=0 and F**2*B**2>=ss,"Final norm")
    check(E**2*(B if pair else 2*B)**2>=entries,"Grid")
    return (F/gain+allowance*E)**2


def read(path):
    return [row.split() for row in path.read_text().splitlines()]


def log(n,step,rows):
    check(rows[-1][:2]==["power",str(step)],"Last power")
    check(rows[0][:2]==["cheb","0"],"Start")
    check(any(r[:2]==["cheb",str(n)] for r in rows),"Last Chebyshev index")
    return int(rows[-1][2])


def main(folder):
    d=folder/"results"/"gap"
    modes=[(-1,0,1,10**15,1)]
    stream=iter(read(d/"modes.dat"))
    for head in stream:
        k,e,weight,s,dim=map(int,head)
        v=[tuple(map(int,next(stream))) for _ in range(dim)]
        check(k!=0 or all(y==0 for _,y in v),"Real vector")
        modes.append((k,e,weight,s,dim))
    check(len(modes)==13,"Modes")
    a=Q(9165,10000)
    terms=[]
    jobs=0
    for j,(k,e,weight,s,dim) in enumerate(modes):
        if j<7:
            head,*rows=read(d/f"i{j}.log")
            n=2177280*dim
            B=2**(50 if j else 54)
            check(head==f"filter 999 1099 86 30 M {B} N {n} d {weight} k {k} s {s}".split(),
                  "Direct header")
            ss=log(86,30,rows)
            terms.append(2177280*weight*bound(a,Q(999,1099),86,30,ss,B,n,True))
            jobs+=1
        else:
            sets=[]
            for row in read(d/f"b{j}.log"):
                if row[0]=="index":
                    sets.append([])
                sets[-1].append(row)
            check(len(sets)==9,"Nine extensions")
            if j in (7,8):
                sets[0]=read(d.parent/"final"/f"t{j}.log")
            z=Q(0)
            for h,(head,*rows) in enumerate(sets):
                b,m,f=(Q(249,277),124,8) if j in (7,8) and h==0 else (Q(31,35),42,20)
                n=2177280//9*dim
                B=2**49
                check(head==f"index {j} beta {h} b {b} m {m} f {f} M {B} N {n} d {weight}".split(),
                      "Extension header")
                z+=2177280//9*weight*bound(a,b,m,f,log(m,f,rows),B,n,True)
                jobs+=1
            terms.append(z)
    check(jobs==61 and sum(terms)<Q(3,10000),"PairData.sum")
    print("61 selected columns. Sum of the 13 mode contributions",float(sum(terms)),"< 0.0003")
    four=[]
    for k,n in ((2,44352),(4,285120)):
        head,tail=read(d/f"m{k}.log")
        check(int(head[3])==n and head[6:]==f"M {2**40} p 996 q 1108 m 108".split(),"M")
        four.append(bound(Q(901,1000),Q(996,1108),108,0,int(tail[1]),2**40,n*n,False))
    check(max(four)<Q(115,10000),"FourColumns.check")
    print("Four faces. Upper bounds on the squared norm ratios",*(float(t) for t in four))
    six=[]
    rows=read(d/"g.log")
    for head,tail in zip(rows[::2],rows[1::2]):
        n=int(head[5])
        check(head[8:]==f"M {2**38} b 7/8 m 42".split(),"G")
        six.append(bound(Q(1333,1500),Q(7,8),42,0,int(tail[1]),2**38,n*n,False))
    check(len(six)==12 and max(six)<Q(483,100000),"SixColumns.check")
    print("Six faces. Largest squared norm ratio bound",float(max(six)),"< 0.00483")
    print("All comparisons used fractions. Decimal values are for display only.")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectral",type=Path)
    main(parser.parse_args().spectral)
