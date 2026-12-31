"""Two direct tests of the change in TV, using only batches from c onwards.

Run at the project root, e.g. python3 scripts/change.py c d
The two upper observation files and the lower audit streams must correspond
to exactly the same ordered complete batches (a through the last letter).
No solver or numerical third-party library is needed.
"""
import argparse
from fractions import Fraction as F
from functools import cache
from itertools import islice
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import audit as A
import refined as R
if not __debug__:raise RuntimeError('Use Python without -O.')
U=A.UNIT
B=A.VER
M=8
T=10_000
D=1040
C=46*U//100
STAKES=(160,240,320,400,520)
LEVELS=(40,200,2000,10**13)
assert U%T==0 and M==A.M==R.M
assert U==10**14 and B==2**256
assert max(R.ratio(1,l,b)*R.cost(l,b,1) for l in range(27)
           for b in range(1+l//2))==104
assert R.PRED[1]>=F(4,100) and A.PRED[0]>=0
assert max(A.pred(l,b,0) for l in range(27) for b in range(1+l//2))==100
assert M*1000*U>max(STAKES)*(U+C)
assert 1000*U>max(STAKES)*(214*U//100+D*(U//T)-C)


def integer(path,exclude):
    with path.open('rb') as f:
        assert sum(1 for _ in islice(f,exclude))==exclude
        for x in f:yield int(x)


def lower(path):
    """One fresh pair. Recheck the two lower observations as well."""
    inputs=R.lines(path+'.in')
    output=R.lines(path+'.out')
    for row in R.lines(path+'.labels'):
        bit,w=row.split()
        assert len(w)==26 and bit in (b'0',b'1')
        records=[]
        for _ in range(2):
            line,x=next(output),next(inputs)
            a=A.parse_root(line,x)
            records.append((a[2],a[4],R.Root(line,x)))
        (sx,_,x),(sy,u,y)=records[::1 if bit==b'0' else -1]
        word=A.reduce(w)
        assert A.apply(x.state,w)==A.apply(x.state,word)==A.ID
        k=A.types(word)
        a6=sx-F(A.pred(*k,0),100)+A.PRED[0]
        a7=R.ratio(1,*k)*(x.pos[1]-F(R.cost(*k,1),100))+R.PRED[1]
        h6=a6-sy+F(u,100)
        h7=list(R.lows(x,y,w))[1]
        assert h7==a7-y.pos[1]-R.linear(R.WX[1],x.f)+R.linear(R.WY[1],y.f)+R.tables().means[1]
        assert a6>=-1 and a7>=-1
        yield (int(a6*U//1),int(a7*U//1),sy,y.pos[1],int(h6*U//1),int(h7*U//1))
    assert next(inputs,None)==next(output,None)==None


def read(batches,folder):
    assert batches and ''.join(batches)=='cdefghijklmnopqrstuvwxyz'[:len(batches)]
    h6,h7,v6,v7=[integer(folder/(n+'.txt'),skip) for n,skip in zip(
        ['primary26','lower27','upper26','upper27'],[49152,32768,4096,4096],strict=True)]
    out=[[],[]]
    for letter in batches:
        assert len(letter)==1
        for rows in R.chunks(lower('results/confirm/'+letter)):
            a,b,f,g,r,s=zip(*rows)
            assert r==tuple(islice(h6,M)) and s==tuple(islice(h7,M))
            for data,x,z,upper in ((out[0],a,f,v7),(out[1],b,g,v6)):
                w=sum(z)*(U//M)+next(upper)
                assert w<=214*U//100
                data.append((x,w))
    for seq in (h6,h7,v6,v7):assert next(seq,None) is None
    assert len(out[0])==len(out[1])>0
    return out


def prepare(data):
    # Lower enclosures of the products involving only walk samples.
    records=[]
    den=M*1000*U
    for a,w in data:
        row=[]
        for k in STAKES:
            z=B
            for x in a:
                assert den+k*(x-C)>0
                z=z*(den+k*(x-C))//den
            row.append(z)
        records.append((row,C-w))
    return records


def invert(data):
    records=prepare(data)
    @cache
    def peak(t):
        assert -D<=t<=D
        high=0
        p=[B]*len(STAKES)
        den=1000*U
        for group,base in records:
            z=base-t*(U//T)
            p=[h*walk*(den+k*z)//(B*den)
               for h,walk,k in zip(p,group,STAKES,strict=True)]
            high=max(high,sum(p))
        return high//(len(p)*B)
    ans=[]
    for level in LEVELS:
        a,b=-D-1,D+1
        while b-a>1:
            m=(a+b)//2
            if peak(m)>=level:a=m
            else:b=m
        assert a< -D or peak(a)>=level
        assert b>D or peak(b)<level
        # |d26-d27|<0.104 holds without sampling.
        ans.append(max(a,-D))
    return ans


def decimal(t):
    return ('-' if t<0 else '')+str(abs(t)//T)+'.'+f'{abs(t)%T:04d}'


def report(batches,folder,tex=None):
    a,b=read(batches,folder)
    print('Fresh paired groups',len(a),'batches',*batches)
    for data,tag in [(a,'26 minus 27'),(b,'27 minus 26')]:
        mean=F(sum(sum(x)-M*w for x,w in data),M*U*len(data))
        print(tag,'rounded mean contrast',mean)
    low=invert(a)
    high=[-t for t in invert(b)]
    for level,x,y in zip(LEVELS,low,high,strict=True):
        print('joint error <= 2/'+str(level),decimal(x),'< d26-d27 <',decimal(y))
    if tex:
        with tex.open('x') as f:
            print('% From scripts/change.py, using fresh groups only.',file=f)
            for label,x,y in zip(('NinetyFive','NinetyNine','PointNine','Strict'),low,high,strict=True):
                print('\\newcommand{\\Direct'+label+'}{('+decimal(x)+', '+decimal(y)+')}',file=f)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('batches',nargs='+')
    p.add_argument('--folder',type=Path,default=Path('results/scores'))
    p.add_argument('--tex',type=Path)
    a=p.parse_args()
    report(a.batches,a.folder,a.tex)
