"""Exact reduced word weights in the free product of three C4 x C4 factors."""
from collections import Counter
from math import comb, factorial
G = factorial(8)*3**7*factorial(12)*2**10
def size(a,b):
    k=a+b
    return 3*2**(k-1)*comb(k,b)*6**a*9**b if k else 1
def advance(p):
    q=Counter()
    q[0,0]=18*p[1,0]
    for a,b in p:
        for c,d in ((a+1,b),(a,b+1),(a,b),(a-1,b+1) if a else (a,b)):
            if c>0:
                q[c,d]=p[c-1,d]+2*p[c,d]+3*p[c-1,d+1]+12*p[c+1,d]
            if d>0:
                r=2*p[c+1,d-1]+4*p[c,d]+12*p[c+1,d]
                if c>0: assert q[c,d]==r
                q[c,d]=r
    return +q
def counts(n):
    p=Counter({(0,0):1})
    for i in range(n):
        p=advance(p)
        assert sum(w*size(*ab) for ab,w in p.items())==18**(i+1)
    return p
def bound(n,report=False):
    p=counts(n)
    t=18**n
    mass=Counter()
    extra=Counter()
    num=Counter()
    for (a,b),w in p.items():
        l=a+2*b
        mass[l]+=size(a,b)*w
        num[l]+=size(a,b)
        extra[l]+=size(a,b)*max(0, G*w-t)
    if report:
        for l in range(12,n+1):
            print(l, "%.6f %.6f %.6g"%(mass[l]/t,extra[l]/(t*G),num[l]/G), ' '.join('%.4g'%(p[l-2*b,b]*G/t) for b in range(l//2+1)))
    return sum(extra.values())/(t*G)
if __name__=='__main__':
    print(G)
    for n in range(22,33):
        print(n,bound(n,n in [25,26,27]))
