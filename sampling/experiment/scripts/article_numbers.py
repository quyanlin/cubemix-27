"""Recreate the article's counts with the new sample sizes.

In addition to replay_extension.py, recheck every adjustment against the
article formula, including which repeat groups actually contributed at 27.
"""
from collections import Counter
from fractions import Fraction as F
import json, sys
from pathlib import Path
import check_article as C
from replay_extension import A,R,LOW,UP,basepath,seal,DIR
from precision_readout import moments

def read_lower(tags):
    x=y=0
    adjusted=[];raw=[]
    for tag in tags:
        n=basepath(tag)
        words=R.lines(n+'.out')
        data=[]
        for label in R.lines(n+'.labels'):
            b,w=label.split()
            pair=[next(words),next(words)]
            if b==b'1':pair.reverse()
            i,_=C.event(pair[0]); j,edge=C.event(pair[1])
            x+=i; y+=j
            raw.append(i-j)
            s=A.pred(*A.types(A.reduce(w)),0)
            data.append(i-j+A.PRED[0]+F(edge-s,100))
        assert next(words,None) is None
        assert data==list(map(F,(DIR/tag/(LOW+'.rational')).read_text().splitlines()))
        adjusted+=data
    assert sum(raw)==x-y
    return dict(walk_in_A=x,uniform_in_A=y,raw=moments(raw),H=moments(adjusted))

def read_upper(tags):
    counts=Counter()
    allrows=[]
    for tag in tags:
        n=basepath(tag)
        records=C.uniform_rows(n)
        roots=R.loaded(n,R.base_samples(n,counts),counts)
        req,vals,cheap=[R.lines(R.aux(n)+s) for s in ('.ext','.values','.cheap')]
        v=[]
        for group,index,root,first in roots:
            other=[[R.tables()(A.sticker_state(next(cheap))) for _ in range(8)] for _ in range(4)]
            draws=[first]
            if R.needs(root,first):
                counts['any_trigger']+=1
                for _ in range(3):draws.append(R.read_packet(root,next(req),next(vals),counts))
            counts['trigger27']+=int(R.trigger(root,1,first[1]))
            counts['trigger26']+=int(R.trigger(root,0,first[0]))
            initial=max(0,1-root.root[1])
            offset,sign=C.adjustments(group,index,other,records)
            ds=[p[1] for p in draws]
            z=C.repetitions(root.root[1],sign,ds)
            assert z==R.share(root,1,ds)
            v.append(z+offset)
            assert z<=initial and v[-1]<=F('1.14')
            allrows.append((initial,max(0,first[1]),z,v[-1]))
        assert all(next(t,None) is None for t in (req,vals,cheap,records))
        assert v==list(map(F,(DIR/tag/(UP+'.rational')).read_text().splitlines()))
    out={k:moments(data) for k,data in zip(('root','first','Z','V'),zip(*allrows))}
    out['counts']=dict(counts)
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use ordinary Python')
    table={}
    for key,func in [(LOW,read_lower),(UP,read_upper)]:
        tags=sys.argv[1:]
        if tags:
            part=func(tags)
            dest=DIR/('_'.join(tags)+'-'+key+'.json')
        else:
            info=json.loads(Path('precision/moments.json').read_text())[key][-1]
            part=func(info['batches'])
            assert all(part['H' if key==LOW else 'V'][item]==info[item]
                       for item in ('n','sum','sum_of_squares','SE_squared'))
            dest=Path('precision')/('article-'+key+'.json')
        seal(dest,json.dumps(part,indent=2,sort_keys=True)+'\n')
        for k,v in part.items():
            if isinstance(v,dict) and 'mean' in v:
                print(k,v['n'],v['mean'],v['SD'],v['SE'],flush=True)
            else:print(k,v,flush=True)
