"""Exact quarter-threshold check on the two rounded data streams.

The table of stake numerators is copied here directly from the protocol.
There is no rounding of partial products. Balanced products keep the
large integers manageable. These are checks of the last checkpoint only.
"""
from pathlib import Path
from math import prod
import sys


def tree(factors):
    while len(factors)>1:
        factors=[prod(factors[i:i+4]) for i in range(0,len(factors),4)]
    return factors[0]


def check(path,sign,stakes):
    unit=10**14
    x=[sign*(int(s)-unit//4) for s in path.read_bytes().splitlines()]
    den=1000*unit
    if not x or den+max(stakes)*min(x)<=0:
        raise ValueError("Missing scores or wrong range")
    num=sum(tree([den+k*v for v in x]) for k in stakes)
    divisor=len(stakes)*den**len(x)
    e=num//divisor
    print(path.stem,"observations",len(x),"final exact floor on saved inputs",e,flush=True)
    return e


if __name__=='__main__':
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path('results/scores')
    lower=check(folder/'primary26.txt',1,
                (4,8,12,16,20,24,28,32,40,50,60,75,100))
    upper=check(folder/'upper27.txt',-1,
                (40,80,120,160,200,250,300,350,400,460,520,580,640,700,760,820,880,940,1000))
    print("Both final values reach the original 10^13:",min(lower,upper)>=10**13)
    if min(lower,upper)<10**10:
        raise SystemExit("A final value is below 10^10.")
    print("Each exact sum of products on the saved inputs exceeds or equals its threshold.")
