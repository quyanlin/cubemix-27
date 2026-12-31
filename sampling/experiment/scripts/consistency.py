"""Additional checks on fixed searches and repetitions, separate from the TV tests."""
import collections
import itertools
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import audit as A
import refined as R
if not __debug__:raise RuntimeError("Use ordinary Python, without -O.")

def root_schedule(row):
    words=row.split(b',')[1:]
    assert words==sorted(words,key=lambda h:(len(h),h))
    n16=0
    for d,packet in itertools.groupby(words,len):
        val=list(packet)
        assert len(val)<=32 and d<=18
        if d==16:n16=len(val)
        stop=(d<=15 or len(val)==32 or
              (d==16 and (n16>=6 or any(A.types(w)[1]>=3 for w in val))))
        if stop:assert len(words[-1])==d

def verify(batches):
    counts=collections.Counter()
    roots={}
    for batch in batches:
        base='results/confirm/'+batch
        for row in R.lines(base+'.out'):
            root_schedule(row)
            counts['roots']+=1
            x=row[:20]
            if x in roots:
                assert roots[x]==row
                counts['repeated roots']+=1
            roots[x]=row
        # All extensions of a single selected state form one or four packets.
        # Check agreement for a repeated state and prefix, including duplicate
        # requests in a single packet and between the base and follow-up.
        original={}
        repeats=collections.Counter()
        aux=R.aux(base)
        for rad in ([base,aux] if batch!='a' else [base]):
            for row in R.lines(rad+'.values'):
                x,*packets=row.split(b':')
                assert x in roots
                if rad==base:assert x not in original
                else:
                    assert x in original
                    repeats[x]+=1
                seen=original.setdefault(x,{})
                for sub in packets:
                    p,*v=sub.split(b',')
                    assert len(v)<=96 and v==sorted(v)
                    if p in seen:
                        assert seen[p]==sub
                        counts['repeated queries']+=1
                    seen[p]=sub
                    counts['queries']+=1
        assert all(n==R.REPEATS-1 for n in repeats.values())
        print(batch,'groups',len(original),'repeated groups',len(repeats),flush=True)
    print(dict(counts))

if __name__=='__main__':verify(sys.argv[1:] or ['a'])
