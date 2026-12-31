"""Quarter-threshold check on observations starting with batch c only.

This uses exactly the rounded observations in the two cumulative tests.
The event of false replication requires one specified false rejection.
See results/replication/PLAN.md. Do not pool the two readouts again.
"""
from pathlib import Path
import argparse
from itertools import islice
from fractions import Fraction
if not __debug__:raise RuntimeError("Use ordinary Python with assertions enabled.")

LOW=(4,8,12,16,20,24,28,32,40,50,60,75,100)
HIGH=(40,80,120,160,200,250,300,350,400,460,520,580,640,700,760,820,880,940,1000)
LEVEL=1000
RES=1<<256
UNIT=10**14

def measure(file,exclude,grid,sign):
    denominator=1000*UNIT
    weights=[RES for k in grid]
    cut=len(grid)*RES
    first=peak_at=count=total=0
    peak=cur=cut
    with file.open() as fp:
        assert sum(1 for _ in islice(fp,exclude))==exclude
        for count,row in enumerate(fp,1):
            value=int(row)
            total+=value
            inc=sign*(value-UNIT//4)
            for j,k in enumerate(grid):
                fac=denominator+k*inc
                if fac<=0:raise ValueError('invalid factor')
                weights[j]=weights[j]*fac//denominator
            cur=sum(weights)
            if cur>peak:peak,peak_at=cur,count
            if not first and cur>=LEVEL*cut:first=count
    if count==0:raise ValueError('no fresh data')
    print(file.stem,'fresh n',count,'first 1000 at',first or 'none','peak at',peak_at,
          'peak floor',peak//cut,'last floor',cur//cut,'sample mean',Fraction(total,UNIT*count))
    assert bool(first)==(peak//cut>=LEVEL)
    return count,peak//cut


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',nargs='?',type=Path,default=Path('results/scores'))
    ap.add_argument('--require',action='store_true')
    a=ap.parse_args()
    n,lo=measure(a.directory/'primary26.txt',49152,LOW,1)
    m,hi=measure(a.directory/'upper27.txt',4096,HIGH,-1)
    assert n==m*8
    ok=min(lo,hi)>=LEVEL
    print('Both fresh tests crossed 1000:',ok)
    print('Conservative p-value bound for the fresh decision only: 1 /',min(lo,hi))
    if a.require and not ok:raise SystemExit('Fresh-data target not reached.')
