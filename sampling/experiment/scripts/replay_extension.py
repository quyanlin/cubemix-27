"""Build or byte-check the extension's observations using the frozen audit code.

From the experiment directory run python3 scripts/replay_extension.py a b c d.
Arguments l01, ... or u01, ... denote scheduled extra lower or upper blocks.
No solver, database or third-party Python library is needed.
"""
from collections import Counter
from fractions import Fraction
from itertools import islice
import math, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'src'))
import audit as A
import refined as R
import check_decision as D
from consistency import root_schedule
from verify_files import verify
if not __debug__: raise RuntimeError("Run with assertions enabled")
assert A.UNIT==D.UNIT and A.VER==D.SCALE and A.LOW==D.LOW and R.UP==D.HIGH
SIZES={'a':16384,'b':32768,'c':4096,'d':51200}
OLD=Path('results/scores')
DIR=Path('observations')
LOW='primary26'
UP='upper27'

def seal(path,content):
    """On replay, fail if even one byte differs instead of overwriting."""
    path=Path(path)
    if isinstance(content,str): content=content.encode()
    if path.exists():
        if path.read_bytes()!=content: raise ValueError(f'Mismatch with {path}')
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as f: f.write(content)

def files():
    for name in ('plan.sha256','roots.sha256',*(f'results/{d}/design.sha256'
                         for d in ('confirm','focus','change','replication'))):
        verify(name)

def basepath(tag):
    return 'results/confirm/'+tag

def size(tag):
    if tag in SIZES:return SIZES[tag]
    assert re.fullmatch(r'[ul][0-9]{2,}',tag) and int(tag[1:])>0
    assert tag==f'{tag[0]}{int(tag[1:]):02}'
    return 512 if tag[0]=='u' else 2048

def d_slice(tag,create=False):
    assert tag.startswith('u')
    start=(int(tag[1:])-1)*size(tag)
    assert start+size(tag)<=SIZES['d']
    for ext,mult in [('in',2),('out',2),('labels',1)]:
        f=Path(basepath(tag)+'.'+ext)
        with open(basepath('d')+'.'+ext,'rb') as g:
            block=b''.join(islice(g,mult*start,mult*(start+size(tag))))
        assert block.endswith(b'\n') and block.count(b'\n')==size(tag)*mult
        if create:seal(f,block)
        assert f.read_bytes()==block

def store(tag,key,seq,exact=False):
    assert seq
    sign= -1 if key.startswith("upper") else 1
    compressed=[sign*math.floor(sign*x*A.UNIT) for x in seq]
    txt=''.join(f'{x}\n' for x in compressed).encode()
    if tag in ('a','b'):
        archived=(OLD/(key+'.txt')).read_bytes().splitlines(keepends=True)
        if key==LOW:
            assert len(archived)==49152
            archived=archived[:16384] if tag=='a' else archived[16384:]
        assert b''.join(archived)==txt
    if tag.startswith('u') and key==LOW:
        offset=(int(tag[1:])-1)*size(tag)
        # This is a check-only copy, never an extra lower observation.
        # Production can finish a contiguous prefix of d first. On full replay
        # the copy must match the corresponding rows of d exactly.
        seal(DIR/tag/'primary26-check-only.txt',txt)
        full=DIR/'d'/(key+'.txt')
        if full.exists():
            with full.open('rb') as f:
                assert b''.join(islice(f,offset,offset+size(tag)))==txt
        return
    seal(DIR/tag/(key+'.txt'),txt)
    if exact:
        seal(DIR/tag/(key+'.rational'),''.join(f'{v}\n' for v in seq))
    print(f'{tag}: {key} {len(seq)} {"ceiling" if sign<0 else "floor"} verified', flush=True)

def replay(tag):
    n=size(tag)
    name=basepath(tag)
    if tag[0]=='u': d_slice(tag)
    upper=tag in ('b','c') or tag.startswith('u')
    basic=(tag=='a' or upper)
    if basic:
        assert Path(name+'.values').exists()
    else:
        assert all(not Path(name+'.'+x).exists() for x in ('ext','values','choice'))
    for row in R.lines(name+'.out'):root_schedule(row)
    lo=[];hi=[];counter=Counter()
    A.readbatch(name,lo,hi,counter,skip=not basic)
    assert len(lo)==n and len(hi)==(n//8 if basic else 0)
    store(tag,LOW,[x[4] for x in lo],True)
    print(tag,'basic audit',dict(counter),flush=True)
    del lo,hi
    if upper:
        low,high=R.run([name])
        assert len(low)==n and len(high)==n//8
        assert all(v[1]<=Fraction(114,100) for v in high)
        store(tag,UP,[v[1] for v in high],True)
        store(tag,'lower27',[v[1] for v in low])
        store(tag,'upper26',[v[0] for v in high])
    print(tag,'replay complete',flush=True)

if __name__=='__main__':
    files()
    for tag in sys.argv[1:] or ['a','b','c','d']: replay(tag)
