"""Report both Monte Carlo SEs and verify the pre-recorded sample-size rule.

The raw rational observations give exact sums, sums of squares, and the SE
decision. Integer records are checked separately before confidence inversion.
"""
import argparse, json, math, statistics
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
from replay_extension import DIR, LOW, UP, OLD, seal, size, files, A
if not __debug__: raise RuntimeError('Use ordinary Python')
U=A.UNIT
GOAL=F(18,10000)
HERE=Path('precision')

def show(x,sqrt=False):
    with localcontext() as c:
        c.prec=45
        y=Decimal(x.numerator)/Decimal(x.denominator)
        return f"{y.sqrt() if sqrt else y:.15f}"

def moments(rows):
    n=len(rows)
    s=sum(rows,F(0))
    ss=sum((v*v for v in rows), F(0))
    se2=(n*ss-s*s)/(n*n*(n-1))
    assert se2>0
    mean=s/n
    return dict(n=n,sum=str(s),sum_of_squares=str(ss),
                mean=show(mean),SD=show(n*se2,True),SE=show(se2,True),
                SE_squared=str(se2),target_met=se2<=GOAL**2)

def rows(tag,key):
    root=DIR/tag/key
    rational=list(map(F,root.with_suffix('.rational').read_text().splitlines()))
    scaled=list(map(int,root.with_suffix('.txt').read_text().splitlines()))
    assert len(rational)==len(scaled)==(size(tag) if key==LOW else size(tag)//8)
    sign=1 if key==LOW else -1
    assert all(sign*(v*U-z)>=0 and sign*(v*U-z)<1 for v,z in zip(rational,scaled))
    return rational,scaled

def history(key,additional=0,old=False):
    islow=key==LOW
    original=list('ab' if islow else 'b')
    initial=list('cd' if islow else 'c')
    prefix='l' if islow else 'u'
    add=[f'{prefix}{j+1:02d}' for j in range(additional)]
    steps=[original] if old else [original,initial]+[[s] for s in add]
    values=[];ints=[];record=[];seen=[]
    for i,keys in enumerate(steps):
        if i>1:assert not record[-1]['target_met'], 'extra observations after goal'
        for tag in keys:
            v,r=rows(tag,key); values+=v; ints+=r;seen.append(tag)
        if i==0:
            assert ints==list(map(int,(OLD/(key+'.txt')).read_text().splitlines()))
        step=moments(values)
        step['batches']=seen.copy()
        ref=statistics.stdev(ints)/U/math.sqrt(len(ints))
        assert abs(ref-float(step['SE']))<1e-14
        assert abs(statistics.mean(ints)/U-float(step['mean']))<1.1e-14
        record.append(step)
        print(key,'+'.join(seen),'N',step['n'],'mean',step['mean'],'SD',step['SD'],
              'SE',step['SE'],'target_met',step['target_met'],flush=True)
    return record,ints

def run(nl,nu,old=False,stream='both'):
    results={'target':str(GOAL)}
    for key,n in [(LOW,nl),(UP,nu)]:
        if stream not in ('both',key):continue
        record,ints=history(key,n,old)
        if stream=='both' and not old:
            assert record[-1]['target_met'], 'precision not reached'
            seal(HERE/(key+'.txt'),''.join(f'{z}\n' for z in ints))
        results[key]=record
    if stream=='both' and not old:
        seal(HERE/'moments.json',json.dumps(results,sort_keys=True,indent=2)+'\n')
    return results

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--old',action='store_true')
    p.add_argument('--stream',choices=['both',LOW,UP],default='both')
    p.add_argument('--extra-lower',type=int,default=0)
    p.add_argument('--extra-upper',type=int,default=0)
    o=p.parse_args()
    assert o.extra_lower>=0 and o.extra_upper>=0
    files()
    run(o.extra_lower,o.extra_upper,o.old,o.stream)
