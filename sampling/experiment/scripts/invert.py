#!/usr/bin/env python3
"""Replay all observations and certify the reported one-sided endpoints.

The grid is in ten-thousandths of TV distance. The decisions use only
integer arithmetic. Decimal sample means, standard deviations and logs
are descriptive. For a quicker replay, omit --invert.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import statistics
import math
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import audit as A
import refined as R
from verify_files import verify

if not __debug__:raise RuntimeError('Do not pass -O.')
TICKS=10000

class Test:
    def __init__(self,data,follow,upper):
        self.upper=upper
        self.data=data
        self.sign=-1 if upper else 1
        self.stakes=(R.UP if upper else R.DOWN) if follow else (A.HIGH if upper else A.LOW)
        self.low,self.high=(1800,3200) if follow else (2200,2800)
        self.z=[math.floor(self.sign*v*A.UNIT) for v in data]
        self.results={}
        self.base=A.VER*len(self.stakes)
        assert self.at(2500)==(R.exact if follow else A.audit_e)(data,F(1,4),upper)

    def at(self,tick):
        assert self.low<=tick<=self.high
        if tick in self.results:return self.results[tick]
        step=-self.sign*tick*(A.UNIT//TICKS)
        unit=A.UNIT*1000
        acc=0
        for stake in self.stakes:
            v=A.VER
            offset=unit+stake*step
            for obs in self.z:
                f=offset+stake*obs
                assert f>0
                v=v*f//unit
            acc+=v
        self.results[tick]=F(acc,self.base)
        return self.results[tick]

    def boundary(self,level):
        # In the coordinate j, rejection can only get more difficult as j grows.
        def tick(j):return self.high-j if self.upper else self.low+j
        a,b=-1,self.high-self.low+1
        while a+1<b:
            j=(a+b)//2
            if self.at(tick(j))>=level:a=j
            else:b=j
        if a<0:return None
        k=tick(a)
        assert self.at(k)>=level
        if b<=self.high-self.low:assert self.at(tick(b))<level
        return k

def number(k):
    return f'{k//TICKS}.{k%TICKS:04d}'

def summarize(name,data,follow,upper,levels):
    assert data
    test=Test(data,follow,upper)
    value=test.at(2500)
    mean=float(sum(data)/len(data))
    sd=statistics.stdev(map(float,data))  # n-1, only for descriptive output
    print(f'{name} n={len(data)} mean={mean:.10f} sd={sd:.9f} at=0.2500 ln_E~{A.strength(value)} floor_E={math.floor(value)}',flush=True)
    for exponent in levels:
        target=10**exponent
        k=test.boundary(target)
        if k is None:print(f'  1e-{exponent} no rejection on this grid')
        else:
            op='<' if upper else '>'
            print(f'  1e-{exponent} d{str(name)[-2:]} {op} {number(k)} floor_E={math.floor(test.at(k))}',flush=True)

def export_scores(folder,filename,values,sign):
    if folder is None:return
    with (folder/filename).open('x') as f:
        for value in values:
            # L rounds down, V rounds up. The stored value has its
            # original sign and is expressed in units of 10^(-14).
            print(sign*math.floor(sign*value*A.UNIT),file=f)

def batches(names,levels,folder=None):
    lo=[];hi=[];counter=Counter()
    for name in names:
        l,u=len(lo),len(hi)
        assert Path(name+'.values').is_file()
        A.readbatch(name,lo,hi,counter)
        assert len(lo)-l==A.M*(len(hi)-u)
    print('basic',dict(counter))
    print('primary X,Y and simple X,Y indicator counts',*[sum(v) for v in list(zip(*lo))[:4]])
    print('basic means before group adjustments',*[f'{float(sum(v)/len(v)):.10f}' for v in list(zip(*hi))[:2]])
    export_scores(folder,'primary26.txt',(v[4] for v in lo),1)
    for j,label in enumerate(('primary26','simple26')):
        summarize(label,[v[j+4] for v in lo],False,False,levels)
    for j,label in enumerate(('basic-upper27','basic-upper28')):
        summarize(label,[v[j+2] for v in hi],False,True,levels)
    if len(names)>1:
        lo,hi=R.run(names[1:])
        assert len(lo)==R.M*len(hi)
        export_scores(folder,'upper27.txt',(v[1] for v in hi),-1)
        export_scores(folder,'upper26.txt',(v[0] for v in hi),-1)
        export_scores(folder,'lower27.txt',(v[1] for v in lo),1)
        for upper,d in [(False,lo),(True,hi)]:
            for h,obs in enumerate(zip(*d),26):
                label=('focus-upper' if upper else 'focus-lower')+str(h)
                summarize(label,obs,True,upper,levels)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('letters',nargs='+',help='complete consecutive batches starting at a')
    p.add_argument('--invert',nargs='+',type=int,default=[],metavar='EXPONENT')
    p.add_argument('--scores',type=Path,help='Write the directed-rounding inputs to a new directory')
    a=p.parse_args()
    assert a.letters==list('abcdefghijklmnopqrstuvwxyz'[:len(a.letters)])
    assert all(i>0 for i in a.invert)
    for d in ('confirm','focus'):verify(f'results/{d}/design.sha256')
    if a.scores is not None:a.scores.mkdir(parents=True)
    batches(['results/confirm/'+i for i in a.letters],a.invert,a.scores)
if __name__=='__main__':main()
