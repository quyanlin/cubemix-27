"""Minimal last step of the quarter-threshold check. Standard library only.

This checks evidence from the two integer observation files. Their derivation
from the sampled cubes and words is checked separately by invert.py and by
the optional recheck.cpp. A checkpoint uses an entire ordered prefix.
"""
from pathlib import Path
import argparse

UNIT=10**14
SCALE=1<<256
# Reporting level selected during the run. See results/REPORTING.md.
LEVEL=10**10
INITIAL=10**13
LOW=(4,8,12,16,20,24,28,32,40,50,60,75,100)
HIGH=(40,80,120,160,200,250,300,350,400,460,520,580,640,700,760,820,880,940,1000)


def reciprocal_upper(peak,tex=False):
    """Round 1/max(1,peak) up, using integers only, to four significant digits."""
    if peak<=1:return "1"
    d=len(str(peak))
    q=(10**(d+3)+peak-1)//peak
    if q==10000:q,d=1000,d-1
    if not (1000<=q<10000 and (q-1)*peak<10**(d+3)<=q*peak):
        raise ArithmeticError("Reciprocal rounded in wrong direction")
    digits=f"{q//1000}.{q%1000:03}"
    return digits+(r"\times 10^{-"+str(d)+"}" if tex else f"e-{d}")


def test(folder,upper,tick):
    grid=HIGH if upper else LOW
    sign=-1 if upper else 1
    name='upper27' if upper else 'primary26'
    threshold=tick*(UNIT//10000)
    den=1000*UNIT
    p=[SCALE]*len(grid)
    first=initial=n=peak=at=0
    with (folder/(name+'.txt')).open() as obs:
        for n,line in enumerate(obs,1):
            x=sign*(int(line)-threshold)
            for i,r in enumerate(grid):
                factor=den+r*x
                if factor<=0:raise ValueError('nonpositive factor')
                p[i]=(p[i]*factor)//den
            value=sum(p)//(len(grid)*SCALE)
            if value>=LEVEL and not first:first=n
            if value>=INITIAL and not initial:initial=n
            if value>peak:peak,at=value,n
    if not n:raise ValueError('empty score file')
    print(f"{name} t={tick}/10000 n={n} floor_E={value} peak={peak} peak_index={at} first_1e10={first} first_1e13={initial or 'none'}")
    return peak


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('folder',type=Path,nargs='?',default=Path('results/scores'))
    args.add_argument('--bounds',nargs=2,type=int,metavar=('LOWER','UPPER'))
    opt=args.parse_args()
    lower=test(opt.folder,False,2500)
    upper=test(opt.folder,True,2500)
    checks=[lower,upper]
    for name,peak in (("d26 <= 1/4",lower),("d27 >= 1/4",upper),("mixing time != 27",min(lower,upper))):
        print(f"Null {name}   anytime p <= 1 / {max(1,peak)} <= {reciprocal_upper(peak)}")
    print("Allowing any of three lower and two upper tests, Bonferroni p <=",
          reciprocal_upper(min(lower//3,upper//2)))
    if opt.bounds:
        l,h=opt.bounds
        if not (2500<=l<=2800 and 1800<=h<=2500):args.error("invalid thresholds")
        checks.extend((test(opt.folder,False,l),test(opt.folder,True,h)))
    if min(checks)<LEVEL:raise SystemExit("At least one requested comparison has not crossed 10^10.")
    print("The reporting level changed during the experiment. Initial target: 10^13.")
    print("Both quarter-threshold tests crossed 10^10.")
    if min(lower,upper)>LEVEL:
        print("Mixing time 27, intersection-union test p < 1e-10 under the sampling assumptions.")
    else:
        print("Mixing time 27, intersection-union test p <= 1e-10 under the sampling assumptions.")
