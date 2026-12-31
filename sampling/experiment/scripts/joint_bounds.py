"""Invert the fixed one-sided mixture processes on the two ordered samples.

Certificate for every fixed noncoverage level. The k printed here counts
nines AFTER the decimal point in the simultaneous confidence percentage.
The two budgets are equal. The terminal-only readout is a sensitivity check.
"""
from functools import lru_cache
from pathlib import Path
import argparse, json
from check_decision import LOW,HIGH,UNIT,SCALE
from fresh_check import measure
from replay_extension import seal
if not __debug__:raise RuntimeError("Use ordinary Python")
GRID=10**6
Q=GRID//4
assert UNIT%GRID==0
KEYS=('primary26','upper27')

class Process:
    def __init__(self,path,upper):
        self.upper=upper
        self.grid=HIGH if upper else LOW
        self.sign=-1 if upper else 1
        self.vals=[int(x) for x in path.read_text().splitlines()]
        assert self.vals and (max(self.vals)<=114*UNIT//100 if upper
                              else min(self.vals)>=-224*UNIT//100)
    @lru_cache(maxsize=None)
    def at(self,tick):
        assert (180000<=tick<=320000 if self.upper else 220000<=tick<=280000)
        t=tick*(UNIT//GRID)
        den=1000*UNIT
        norm=len(self.grid)*SCALE
        p=[SCALE]*len(self.grid)
        peak,at=norm,0
        for i,x in enumerate(self.vals,1):
            step=self.sign*(x-t)
            assert den+self.grid[-1]*step>0
            p=[(v*(den+r*step))//den for r,v in zip(self.grid,p)]
            tot=sum(p)
            if tot>peak:peak=tot;at=i
        return dict(last=tot//norm, peak=peak//norm, at=at, n=len(self.vals))
    def invert(self,criterion,level):
        easy,hard=Q,180000 if self.upper else 280000
        assert self.at(easy)[criterion]>=level
        assert self.at(hard)[criterion]<level
        while abs(easy-hard)>1:
            mid=(easy+hard)//2
            if self.at(mid)[criterion]>=level:easy=mid
            else:hard=mid
        yes=self.at(easy);no=self.at(hard)
        assert yes[criterion]>=level>no[criterion] and abs(easy-hard)==1
        return dict(bound=f'{easy/GRID:.6f}',tick=easy,passing=yes,
                    adjacent_tick=hard,adjacent=no)

def digits(peakH,peakV):
    """Largest k for which both processes reach 2 times 10^(k+2)."""
    level=min(peakH,peakV)//2
    if level<100:return None
    k=len(str(level))-3
    assert 10**(k+2)<=level<10**(k+3)
    return k

def show(k):
    return '99'+('.'+'9'*k if k else '')+'%'

def run(directory=Path('precision'),baseline=False,brief=False):
    path=[directory/(name+'.txt') for name in KEYS]
    pair=[Process(p,i==1) for i,p in enumerate(path)]
    points=[v.at(Q) for v in pair]
    out={'at_one_quarter':dict(zip(KEYS,points))}
    print('At one quarter:',out['at_one_quarter'],flush=True)
    for way in ('peak','last'):
        h,v=[z[way] for z in points]
        k=digits(h,v)
        if k is None:
            assert way=='last'
            out[way]=dict(k=None)
            continue
        level=2*10**(k+2)
        row=dict(k=k,confidence_percent=show(k),required_per_side=level,
                 next_level_per_side=10*level)
        print(way,'k',k,'simultaneous',show(k),'cutoff',level,flush=True)
        if not brief:
            for key,proc in zip(KEYS,pair):
                row[key]=proc.invert(way,level)
                print(key,way,row[key]['bound'],flush=True)
        out[way]=row
    if not baseline:
        # Separate pre-existing fresh-data diagnostic. The length of the
        # lower stream no longer has to be eight times that of the upper.
        meta=[measure(p,n,grid,s) for p,n,grid,s in zip(path,(49152,4096),(LOW,HIGH),(1,-1))]
        out['fresh_only']={name:dict(n=n,peak=pk) for name,(n,pk) in zip(KEYS,meta)}
        out['fresh_only']['both_cross_1000']=min(pk for n,pk in meta)>=1000
        if not brief:
            seal(directory/'joint.json',json.dumps(out,sort_keys=True,indent=2)+'\n')
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--old',action='store_true')
    p.add_argument('--brief',action='store_true')
    arg=p.parse_args()
    run(Path('results/scores' if arg.old else 'precision'),arg.old,arg.brief)
