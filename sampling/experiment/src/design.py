"""Fixed analysis and random sampling for the confirmatory experiments."""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import os,sys
from proposal import prefix, qgiven, uniform, nums, counts, G
from geom import mv

F=Fraction
def letter(c):return ord(c)-65
class Stream:
    # Independent uniform integer draws, subject to the usual ideal random
    # bytes assumption. The actual selected values are saved for auditing.
    def __init__(self): self.b=b'';self.i=0
    def randrange(self,n):
        if n<=0:raise ValueError(n)
        if n==1:return 0
        bits=(n-1).bit_length(); k=(bits+7)//8
        while True:
            if self.i+k>len(self.b):self.b=os.urandom(65536);self.i=0
            x=int.from_bytes(self.b[self.i:self.i+k],'little') & ((1<<bits)-1)
            self.i+=k
            if x<n:return x
@lru_cache(None)
def law(n):return counts(n)
@lru_cache(None)
def weight(n,l,b):return F(G*law(n)[l-2*b,b],18**n)
def value(n,w):return weight(n,*nums(w))
def split(line):
    x,*v=line.strip().split(',')
    return x,v
def edge_stat(x):
    # 2 or -1 for equal or different slice, times the flip sign.
    return sum((2 if (letter(a)&15)//4==j//4 else -1)*(1-2*(letter(a)>>4))
               for j,a in enumerate(x[8:]))
def feat(line,n):
    x,v=split(line)
    short=[w for w in v if len(w)<=17]; long=[w for w in v if len(w)==18]
    S=sum((value(n,w) for w in short),F(0))
    A=sum((value(n,w) for w in long),F(0))
    return S,A,len(short),len(long),edge_stat(x)
def classifier(line):
    x,v=split(line)
    if any(len(w)<=16 for w in v):return 1
    S,A,i,j,e=feat(line,26)
    return int(1000*S+1350*A+40*i+30*j+7*e>=600)
def simple(line):
    S=feat(line,26)[0]
    return int(S>=F(11,100))
def control(line):
    S,A,i,j,e=feat(line,27)
    return max(F(0),min(F(3,5),(460-650*S-800*A-20*i-26*j-6*e)/1000))
BASE=(12,12,12,11,9,6,4,2,1,1)
MID=(8,8,8,7,6,4,3,2,1,1)
LOW=(4,4,4,4,3,2,2,1,1,1)
def budget(line):
    S,A,i,j,e=feat(line,27)
    if S+A>=1:return (0,)*10
    if S+A>=F(2,5) or j>=14:return LOW
    if S+A>=F(1,4) or j>=10:return MID
    return BASE
M=8
LAMBDA_LOW=tuple(F(i,1000) for i in [4,8,12,16,20,24,28,32,40,50,60,75,100])
LAMBDA_HIGH=tuple(F(i,100) for i in [5,10,15,20,25,30,35,40,45,50,55,60,65,70,73])
@lru_cache(None)
def actions():return mv('c'),mv('e')
def invword(word):
    # 20 entries for the inverse of a physical scramble, in destination order.
    cs,es=actions()
    def pieces(m,mod,b):
        import numpy as np
        p=np.arange(24)
        for c in word:p=m[letter(c),p]
        return ''.join(chr(65+int(v)//mod+b*((-int(v))%mod)) for v in p[::mod])
    return pieces(cs,3,8)+pieces(es,2,16)

def roots(name,num):
    rng=Stream()
    with open(name+'.in','x') as states,open(name+'.labels','x') as labels:
        for i in range(num):
            w=''.join(chr(65+rng.randrange(18)) for _ in range(26))
            a=[invword(w),uniform(rng)]
            bit=rng.randrange(2)
            print(a[bit],file=states);print(a[1-bit],file=states)
            print(bit,w,file=labels)
def urows(name):
    with open(name+'.labels') as labels,open(name+'.out') as sol:
        for lab in labels:
            a=sol.readline().strip();b=sol.readline().strip()
            if not b:break
            if lab[0]=='1':a,b=b,a
            yield b
def ext(name):
    rng=Stream()
    U=list(urows(name))
    if len(U)%M:raise ValueError('group size')
    with open(name+'.ext','x') as f,open(name+'.choice','x') as ix:
        for r in range(0,len(U),M):
            i=rng.randrange(M);print(i,file=ix)
            row=U[r+i];x,v=split(row)
            ps=[]
            for j,count in enumerate(budget(row),start=1):
                if j==1:
                    a=list(range(18))
                    for _ in range(count):ps.append(chr(65+a.pop(rng.randrange(len(a)))))
                else:
                    for _ in range(count):ps.append(prefix(j+18,18,rng))
            print(x,*ps,file=f)
if __name__=='__main__':
    if sys.argv[1]=='roots':roots(sys.argv[2],int(sys.argv[3]))
    elif sys.argv[1]=='ext':ext(sys.argv[2])
    else:raise ValueError(sys.argv)

def reduce_word(seq):
    a=[]
    for c in seq:
        m=letter(c)
        if a and a[-1][0]==m//6:t=a[-1]
        else:t=[m//6,0,0];a.append(t)
        k=1+(m//3)%2
        t[k]=(t[k]+1+m%3)%4
        if t[1]+t[2]==0:a.pop()
    return ''.join(chr(65+6*j+3*i+v-1) for j,*pair in a for i,v in enumerate(pair) if v)
# Controls and stakes are fixed before any confirmatory input is generated.
def predictor(l,b,short=False):
    if l<=16:return 100
    if l==17:return (100 if b>=2 else [42,56][b]) if short else (95 if b>=3 else [53,65,81][b])
    return ([36,31,28,25,23,22,21,20,19] if short else [46,36,31,28,26,25,24,23,22])[l-18]
@lru_cache(None)
def predict_mean(short=False):
    from words import size
    return F(sum(size(a,b)*v*predictor(a+2*b,b,short)
                 for (a,b),v in counts(26).items()),100*18**26)
