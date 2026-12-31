"""A short alternative check of d26 > 1/4 using only two event counts.

No numerical package, random draws, eigenvectors or search tables. This
assumes the same fixed classifier on both samples. Replaying the actual
cube words is a separate check performed by invert.py and recheck.cpp.
This additional calculation spends none of the paper's main error budget.
"""
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from words import counts, G
from verify_files import verify

if not __debug__:raise RuntimeError("Run with assertions enabled")
raw=18**26
heat={(a+2*b,b):G*w for (a,b),w in counts(26).items()}


def accept(line):
    code,*solutions=line.rstrip(b'\n').split(b',')
    assert len(code)==20
    if any(len(w)<=16 for w in solutions):
        return 1
    edge=sum((2 if ((c-65)%16)//4==i//4 else -1)*(1 if c<81 else -1)
             for i,c in enumerate(code[8:]))
    score=(7*edge-600)*raw
    for w in solutions:
        l=len(w)
        assert l in (17,18)
        b=sum((a-65)//6==(c-65)//6 for a,c in zip(w,w[1:]))
        score+=(40 if l==17 else 30)*raw+(1000 if l==17 else 1350)*heat[l,b]
    return int(score>=0)


def run(letters):
    assert ''.join(letters)=='abcdefghijklmnopqrstuvwxyz'[:len(letters)]
    n=x=y=0
    for letter in letters:
        base=Path('results/confirm')/letter
        with base.with_suffix('.out').open('rb') as f, base.with_suffix('.labels').open('rb') as g:
            for line in g:
                assert line[:2] in (b'0 ',b'1 ')
                a,b=accept(next(f)),accept(next(f))
                if line[0]==49:a,b=b,a
                x+=a;y+=b;n+=1
            assert next(f,None) is None
        print(f"Through {letter}: pairs={n}, accepted walk={x}, accepted uniform={y}")
        k=n+x-y
        m=2*n
        if k*8<=5*m:
            print('No rejection with the displayed bound')
            continue
        # Integrate the likelihood ratio over q in [5/8,1]. The omitted
        # integral on [0,5/8] is <=5/8. Use the complete beta integral.
        divisor=(m+1)*comb(m,k)*5**k*3**(m-k)
        floor=(8**(m+1)-5*divisor)//(3*divisor)
        print(f"K={k}, lower bound on mixture floor={floor}, >=10^13: {floor>=10**13}")
        if letter=='b':
            assert (n,x,y)==(49152,23575,9960)
            assert floor>488_900_000_000_000


if __name__=='__main__':
    verify('results/confirm/design.sha256')
    run(sys.argv[1:] or ['a','b'])
