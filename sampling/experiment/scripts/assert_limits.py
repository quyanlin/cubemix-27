"""Enclose every partial product on both sides using integer arithmetic.

This independent check uses the recorded observations, allowing one unit of
their directed rounding and a new dyadic denominator for its own arithmetic.
The check proves the crossing and failure at adjacent millionths separately.
"""
from fractions import Fraction
from pathlib import Path
import json
from replay_extension import seal

if not __debug__:raise RuntimeError('Use ordinary Python without -O.')
D=10**14
U=2**192
GRIDS={'primary26':(*range(4,33,4),40,50,60,75,100),
       'upper27':(*range(40,201,40),250,300,350,*range(400,1001,60))}
def check(path,tick):
    key=path.stem
    stakes=GRIDS[key]
    sign=1 if key=='primary26' else -1
    lo=hi=[U]*len(stakes)
    den=D*1000
    start=U*len(stakes)
    bestlo=besthi=start
    at=0
    threshold=tick*(D//10**6)
    for i,obs in enumerate(path.read_text().splitlines(),1):
        # sign * (raw - threshold) lies in [step, step+1] / D
        step=sign*(int(obs)-threshold)
        assert den+stakes[-1]*step>0
        lo=[a*(den+k*step)//den for a,k in zip(lo,stakes)]
        hi=[(a*(den+k*(step+1))+den-1)//den for a,k in zip(hi,stakes)]
        if sum(lo)>bestlo:bestlo=sum(lo);at=i
        besthi=max(besthi,sum(hi))
    return {'peak_floor':bestlo//start,'peak_upper':(besthi+start-1)//start,
            'last_floor':sum(lo)//start,'last_upper':(sum(hi)+start-1)//start,
            'at_lower_peak':at,'n':i,'threshold':f'{tick/10**6:.6f}'}

def rows(file,primary,cutoff):
    quarter=check(file,250000)
    assert quarter['last_floor']>=cutoff
    if file.stem=='upper27':assert quarter['peak_upper']<10*cutoff
    assert quarter['n']==primary['passing']['n']
    a,b=[check(file,primary[x]) for x in ('tick','adjacent_tick')]
    assert a['peak_floor']>=cutoff>b['peak_upper']
    assert abs(Fraction(a['threshold'])-Fraction(b['threshold']))==Fraction(1,10**6)
    print(file.stem,'quarter',quarter,flush=True)
    print(file.stem,'endpoint',a['threshold'],'adjacent',b['threshold'],flush=True)
    return {'quarter':quarter,'two':dict(endpoint=a,adjacent=b)}

if __name__=='__main__':
    folder=Path('precision')
    primary=json.loads((folder/'joint.json').read_text())['peak']
    cutoff=primary['required_per_side']
    assert 2*10**(primary['k']+2)==cutoff
    out={key:rows(folder/(key+'.txt'),primary[key],cutoff) for key in GRIDS}
    seal(folder/'rounding.json',json.dumps(out,sort_keys=True,indent=2)+'\n')
    print('All directional rounding checks passed.')
