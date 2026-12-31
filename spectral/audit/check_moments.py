"""Cross-check ReturnData.trace against the two archived integer files.

Usage: python3 -B check_moments.py /path/to/spectral

All arithmetic is integral. The polynomial is in z = D*x. Factor out every
low root twice, then interpolate the remaining factor at the high nodes by
successive Newton corrections. No eigensolver or numerical root is used.
See Rubik.majorant_unique in Cube/Interpolation.lean.
"""
from __future__ import annotations

import argparse
from math import gcd
from pathlib import Path


def require(test, msg):
    if not test:
        raise ValueError(msg)


def extend(p, z):
    """Multiply by (X-z), with constant coefficient first."""
    return [c-z*d for c,d in zip([0]+p, p+[0])]


def value_derivative(p, x):
    v, d = 0, 0
    for c in reversed(p):
        v, d = x*v+c, x*d+v
    return v, d


def solve(low, high, u):
    left = [1]
    for x in low:
        left = extend(extend(left, x), x)
    # Keep a common denominator even for the enormous coefficients.
    denom, q, prod = 1, [], [1]
    for z in [u]+[r for x in high for r in (x,x)]:
        a, da = value_derivative(left,z)
        b, db = value_derivative(prod,z)
        c, dc = value_derivative(q,z)
        if b:
            num, den = denom-a*c, a*b
        else:
            require(a*c == denom and db != 0, "Repeated node")
            num, den = -(da*c+a*dc), a*db
        require(den != 0, "Zero denominator")
        common = gcd(num, den)
        num, den = num//common, den//common
        q = [den*i+num*j for i,j in zip(q+[0], prod)]
        denom *= den
        prod = extend(prod,z)
    if denom < 0:
        q, denom = [-v for v in q], -denom
    require(len(q)+len(left)-2 <= 424, "Degree")
    for z in [u]+high:
        a, da = value_derivative(left,z)
        c, dc = value_derivative(q,z)
        require(a*c == denom, "Value at the upper node")
        if z != u:
            require(da*c+a*dc == 0, "Multiplicity at the upper node")
    return left, q, denom


def check(folder):
    directory = folder / "results" / "gap"
    D, u, *nodes = map(int, (directory/"ru.nodes").read_text().split())
    require(D > 0 and u*100000**2 == D*(6*91635-200000)**2, "cut r")
    require(len(nodes) == len(set(nodes)) == 212 and u not in nodes, "Nodes")
    low = sorted(z for z in nodes if z<u)
    high = sorted(z for z in nodes if z>u)
    require((len(low),len(high)) == (199,13), "Node counts")
    raw = []
    for row in (directory/"long.dat").read_text().splitlines():
        i,*limbs = map(int,row.split())
        require(len(raw)==i and len(limbs)==1+i//16, "Moment index")
        require(all(0 <= v < 2**64 for v in limbs), "Limb")
        raw.append(sum(v << (64*j) for j,v in enumerate(limbs)))
        require(0 < raw[-1] <= 16**i, "Moment range")
    require(len(raw)==501 and raw[:5] == [1,4,28,232,2092], "Return counts")
    left, q, den = solve(low,high,u)
    print("Checked the degree and all 425 interpolation conditions in integer arithmetic.",flush=True)
    # Apply the moment functional to left(D*x)*q(D*x) without expanding
    # the full list of 425 coefficients over a very large denominator.
    mu = [v*(73483200//4)*D**i for i,v in enumerate(raw[:425])]
    num = sum(c*sum(v*t for v,t in zip(left,mu[i:])) for i,c in enumerate(q))
    require(4555*den < num and num*1000 < 4555008*den, "Trace")
    units = 10**29
    lo = num*units//den
    print(f"Trace in [{lo}, {lo+1}] / 10^29. Strictly between 4555 and 4555.008.")
    return lo


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectral",type=Path)
    check(parser.parse_args().spectral)
