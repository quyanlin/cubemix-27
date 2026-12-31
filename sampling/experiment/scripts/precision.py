"""Invert the two decision tests using every ordered prefix on a finer grid.

Compute both the reporting 10^-10 and original 10^-13 levels using the same
observations and stakes as check_decision.py. Rejection at the unknown true boundary controls all
inversions at once. No polynomial or normal approximation is used here.
"""
from dataclasses import dataclass
from pathlib import Path
import argparse
from check_decision import UNIT,SCALE,LEVEL,INITIAL,LOW,HIGH,reciprocal_upper
from functools import cache

if not __debug__:raise RuntimeError('Use ordinary Python without -O')
GRID=10**6
assert UNIT%GRID==0


@dataclass(frozen=True)
class Evidence:
    last:int
    peak:int
    at:int
    first:dict


def read(path,upper):
    values=[int(t) for t in path.read_text().splitlines()]
    assert values
    stakes=HIGH if upper else LOW
    sign=-1 if upper else 1
    den=1000*UNIT
    target=len(stakes)*SCALE
    vals=[sign*v for v in values]
    @cache
    def evaluate(t):
        x=-sign*t*(UNIT//GRID)
        prod=[SCALE]*len(stakes)
        peak=at=0
        first={LEVEL:0,INITIAL:0}
        for i,s in enumerate(vals,1):
            step=x+s
            assert den+step*stakes[-1]>0
            prod=[(p*(den+b*step))//den for b,p in zip(stakes,prod)]
            total=sum(prod)
            if total>peak:peak=total;at=i
            for level in first:
                if not first[level] and total>=level*target:first[level]=i
        return Evidence(total//target,peak//target,at,first)

    quarter=evaluate(GRID//4)
    assert quarter.first[LEVEL]>0
    print(path.stem,'n',len(values),'at the quarter threshold',quarter,flush=True)
    endpoints=[]
    for level in (LEVEL,INITIAL):
        easy,hard=(320000,180000) if upper else (220000,280000)
        assert evaluate(easy).first[level] and not evaluate(hard).first[level]
        while abs(hard-easy)>1:
            mid=(hard+easy)//2
            out=evaluate(mid)
            if out.first[level]:easy=mid
            else:hard=mid
        yes=evaluate(easy)
        no=evaluate(hard)
        assert yes.peak>=level>no.peak
        print('  '+{LEVEL:'1e-10',INITIAL:'1e-13'}[level],'d27 <' if upper else 'd26 >',f'{easy//GRID}.{easy%GRID:06d}',
              'first',yes.first[level],'peak_floor',yes.peak,'at',yes.at,'next_tick_peak_floor',no.peak,flush=True)
        endpoints.append((easy,yes.at))
    return quarter.peak,*endpoints


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path,nargs='?',default=Path('results/scores'))
    p.add_argument('--tex',type=Path,help='new TeX file for the all-prefix bounds')
    a=p.parse_args()
    lo,(l,m),(l0,_)=read(a.folder/'primary26.txt',False)
    up,(h,n),(h0,_)=read(a.folder/'upper27.txt',True)
    assert l>=l0 and h<=h0
    print("Both reached original threshold:",min(lo,up)>=INITIAL)
    print('Conservative anytime p-value for the 27 declaration no larger than 1 /',min(lo,up))
    print('Anytime p upper bounds (rounded up)   lower',reciprocal_upper(lo),
          'upper',reciprocal_upper(up),'joint decision',reciprocal_upper(min(lo,up)))
    selectable=min(lo//3,up//2)
    print('Allowing choice among three lower tests and two upper tests at the quarter threshold, p <=',reciprocal_upper(selectable))
    if a.tex:
        with a.tex.open('x') as f:
            print('% All ordered prefixes, scripts/precision.py.',file=f)
            for key,value in (('FineLoSix',l),('FineHiSeven',h),('LowerPeakIndex',m),('UpperPeakIndex',n),
                              ('InitialLoSix',l0),('InitialHiSeven',h0),('LowPeakFloor',lo),('UpPeakFloor',up)):
                s=(f'{value//GRID}.{value%GRID:06d}' if key.startswith(('Fine','Initial'))
                   else f'{value:,}'.replace(',',r'\,'))
                print('\\newcommand{\\'+key+'}{'+s+'}',file=f)
            for key,value in (('PvalueSix',lo),('PvalueSeven',up),('PvalueBoth',min(lo,up)),('PvalueChoice',selectable)):
                print('\\newcommand{\\'+key+'}{'+reciprocal_upper(value,tex=True)+'}',file=f)
