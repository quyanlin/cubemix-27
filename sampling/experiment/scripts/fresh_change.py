"""Optional, separate diagnostic under results/change/PLAN.md.

Only batches that generated complete upper groups have the inputs for
this check. Use every such fresh group in order. The lower-only remainder
is not used for the paired change. No evidence is pooled with the main run.
"""
import json
from fractions import Fraction as F
from pathlib import Path
from itertools import islice
import change as C
from replay_extension import R,DIR,LOW,UP,d_slice,basepath,seal
if not __debug__:raise RuntimeError('Use ordinary Python')

def read(tag):
    if tag.startswith('u'):d_slice(tag)
    def scaled(key):
        if tag.startswith('u') and key==LOW:
            start=512*(int(tag[1:])-1)
            return islice(C.integer(DIR/'d'/(key+'.txt'),start),512)
        return C.integer(DIR/tag/(key+'.txt'),0)
    h6,h7,v6,v7=[scaled(k) for k in (LOW,'lower27','upper26',UP)]
    pair=[[],[]]
    for rows in R.chunks(C.lower(basepath(tag))):
        a,b,g,h,r,s=zip(*rows)
        assert r==tuple(islice(h6,8)) and s==tuple(islice(h7,8))
        for output,v,scores,upper in ((pair[0],a,g,v7),(pair[1],b,h,v6)):
            w=sum(scores)*(C.U//8)+next(upper)
            assert w<=214*C.U//100
            output.append((v,w))
    assert all(next(seq,None) is None for seq in (h6,h7,v6,v7))
    return pair

def main():
    tags=json.loads(Path('precision/moments.json').read_text())[UP][-1]['batches']
    assert tags[:2]==['b','c']
    a=[];b=[]
    for key in tags[1:]:
        x,y=read(key)
        a.extend(x);b.extend(y)
    assert len(a)==len(b)>0
    upper=[-z for z in C.invert(b)]
    lower=C.invert(a)
    item=dict(batches=tags[1:],groups=len(a),intervals=[])
    print('Fresh complete groups',len(a))
    for level,l,u in zip(C.LEVELS,lower,upper,strict=True):
        print('Cutoff',level,C.decimal(l),'< d26-d27 <',C.decimal(u))
        item['intervals'].append(dict(level=level,noncoverage=str(F(2,level)),
                                      lower=C.decimal(l),upper=C.decimal(u)))
    seal('precision/fresh-change.json',json.dumps(item,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':main()
