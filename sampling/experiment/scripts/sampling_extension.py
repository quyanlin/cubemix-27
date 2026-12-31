"""Optional structural sampler checks for all retained data (requires NumPy).

This checks the mapping from random choices to observations including legal
cube parity and consistency of the two shuffle histories. Files store draws,
not the original OS entropy, so randomness itself is an assumption.
"""
from pathlib import Path
import json,sys
from collections import Counter
from hashlib import sha256
import check_design as D
import consistency as C
from replay_extension import LOW,UP,basepath,size,d_slice,R
if not __debug__: raise RuntimeError('Assertions required')

def main():
    table=json.loads(Path('precision/moments.json').read_text())
    lower=table[LOW][-1]['batches']; upper=table[UP][-1]['batches']
    D.words()
    D.proposals()
    D.exchangeability()
    n=extra=0
    seen={}
    dup=0
    for tag in lower:
        p=basepath(tag)
        ll,ii,oo=[R.lines(p+'.'+kind) for kind in ('labels','in','out')]
        m=0
        for lab in ll:
            pair=[next(ii),next(ii)]
            idx,w=lab.split()
            assert idx in (b'0',b'1') and len(w)==26
            assert D.D.invword(w.decode('ascii')).encode()==pair[int(idx)]
            D.histories(pair[1-int(idx)])
            for state in pair:
                row=next(oo)
                assert state==row.split(b',',1)[0]
                C.root_schedule(row)
                if state in seen:dup+=1
                digest=sha256(row).digest()
                assert seen.setdefault(state,digest)==digest
            n+=1;m+=1
        assert m==size(tag) and next(ii,None) is next(oo,None) is None
        print(tag,'paired inputs verified',m,flush=True)
    print('Consistent repeated roots',dup)
    del seen
    for tag in upper:
        if tag.startswith('u'): d_slice(tag)
        f=R.aux(basepath(tag))
        m=0
        for uniform in R.lines(f+'.cheap'):
            D.histories(uniform); m+=1
        assert m==4*size(tag)
        extra+=m
        print(tag,'centering draws verified',m,flush=True)
    assert n==table[LOW][-1]['n'] and extra==32*table[UP][-1]['n']
    print('All walk inputs',n,'uniform states',n+extra,'including extra states',extra)
    C.verify(['a']+upper)
if __name__=='__main__':main()
