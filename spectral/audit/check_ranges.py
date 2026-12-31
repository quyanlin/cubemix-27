"""Integer range checks for the active recurrence branches.

These are mathematical bounds on the formulas, conditional on the
assertions in the replayed sources. They are not a proof of a C++ compiler.
"""
import argparse
from pathlib import Path

def fits(x,bits,what,signed=True):
    if not 0<=x<2**(bits-int(signed)):
        raise ArithmeticError((what,x,bits))

def expect(x):
    if not x:
        raise ValueError("Unexpected configuration or source guard")

def check(folder):
    src=folder/"src/gap"
    texts=[(src/f).read_text() for f in ("transfer.cpp","bundle.cpp","quartet.cpp","global.cpp")]
    trans,bundle,four,six=texts
    types=(src.parent/"spectrum/modes.hpp").read_text()
    for s in ("using I=int64_t","using Int=__int128_t","using Z=__uint128_t",
              "assert(INT64_MIN<x&&x<=INT64_MAX)"):
        expect(s in types)
    for t in texts:
        expect("assert(~Z(0)-" in t and "#define NDEBUG" not in t)
    expect("h>-(Int(1)<<61)&&h<(Int(1)<<61)" in trans)
    expect("tight?50:53" in bundle and bundle.count("&&z.b<bound)")>=1)
    expect("assert(std::abs(y)<(I(1)<<45))" in four)
    expect("assert(std::abs(b[j])<(1LL<<50))" in six)
    # The rounded initial corrections in the first four direct modes.
    D=2**50
    rc=8*6*3024
    re=30240
    ck=48+4*7*7*7
    c=ck+2*8*6*8*2
    perm=rc//9+ck
    edge=3*2*1687
    num=2**54*(c*edge+perm*(re//720))
    fits(num+rc*re,128,"constant initialization")
    expect(2**54+num//(rc*re)+1<2**61)
    for twist in (0,1):
        proj=7*2*D*12*463
        rotated=proj*(2 if twist else 56)
        den=(18144//8 if twist else 5*18144)*60480
        fits(den*(2*D+1)+rotated,128,"modes one to three")
        expect(2*D+rotated//den+1<2**61)
    # In a rotated complex coordinate both input components can enter with
    # opposite signs. In a centered real row, the average can double the cap.
    cap=2**62
    fits(cap,64,"single component after phase or centering")
    fits(1099*12*cap+3796*cap+4096,128,"direct affine numerator and rounding")
    fits(cap*2**31,128,"direct sum")
    fits(3*cap*cap,128,"direct squared norm of one coordinate",False)
    # Before narrowing the direct recurrence uses rnd and a checked 128-bit
    # subtraction. Total energy is accumulated with a checked unsigned add.
    fits(2**64,128,"direct subtraction")
    print("Seven direct modes. Initialization, phase, sum, recurrence and per-entry norm fit.")
    for tight,bits,u,v,r in [(False,53,35,116,128),(True,50,277,940,1024)]:
        a=2**bits
        x=(u*24+v)*a+r
        fits(x,64,"nine-extension numerator")
        fits(x//r+a,64,"nine-extension next")
        fits(3*a*a,128,"nine-extension squared modulus",False)
        print("Bundle", "tight" if tight else "ordinary",
              "upper estimate on |rounded numerator|",x,"<",2**63)
    # Four faces. A constant subtraction can at most double the checked cap.
    # The initial corrections are bounded by the coefficient formula.
    for k,n,m in ((2,44352,336),(4,285120,24)):
        w=12*(12-k)
        # For one fixed target j the coordinates of a tuple are distinct.
        # At most one of the signed factors 12*indicator-1 is positive.
        lim=k*11*(11*(13-k)+(k-1)+(12-k))
        num=(w+lim)*m if k==4 else w*m+lim
        fits(num,32,"four-face starting numerator")
        fits(num*2**40,128,"four-face starting correction")
        expect(2**40+1+num*2**40//(n*w)<2**46)
    cap=2**46
    temp=(12*1108+2*(3*996-1108))*cap+4096
    fits(temp,64,"four affine numerator")
    fits(temp//4096+cap,64,"four recurrence")
    fits(285120*cap,128,"four signed sum")
    fits(285120*cap**2,128,"four column",False)
    # Six faces. For the signed plane the initial correction is <= 2M/N+1.
    cap=2**51
    temp=2*(18*8+39)*cap+43
    fits(temp,64,"six affine numerator")
    fits(temp//87+cap,64,"six recurrence")
    fits(133056*cap,128,"six signed sum")
    fits(133056*cap**2,128,"six column",False)
    for s in (four,six):
        expect("assert(ss<=~Z(0)/" in s)
    print("Four- and six-face affine rows and individual column sums fit. Orbit weights and total sums have runtime guards.")
    print("Unsigned Eisenstein products may wrap modulo 2^128. The nonnegative final modulus squared fits exactly.")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spectral",type=Path)
    check(p.parse_args().spectral)
