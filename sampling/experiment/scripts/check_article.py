"""Independent evaluations of the formulas in Sections 2 and 3 and Appendix B.

Run this file to check all the block-size patterns through step 27.
scripts/article_numbers.py imports the remaining functions to reconstruct
the lower observations, the upper adjustments and the repeat-trial scores.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
import sys
if not __debug__: raise RuntimeError("Use ordinary Python, without -O.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"src"))
import audit,refined


def check_block_table():
    """Implement the four transitions in Section 3.1 on ordered block sizes.

    Store a leading 1 and one bit per block. A 0 bit is a single, a 1 a double.
    Each integer count is a number of original move sequences, not a probability.
    """
    states = {1: 1}
    for n in range(1, 28):
        new = Counter()
        for w, count in states.items():
            if w == 1:
                new[2] += 18*count
                continue
            if not w & 1:
                new[w >> 1] += count
                new[w] += 2*count
                new[w ^ 1] += 3*count
            else:
                new[w] += 4*count
                new[w ^ 1] += 2*count
            new[w << 1] += 12*count
        states = new
        assert sum(states.values()) == 18**n
        if n < 26:
            continue
        predictor = 0
        for w, count in states.items():
            blocks = w.bit_length() - 1
            b = w.bit_count() - 1
            length = blocks + b
            size = 3*2**(blocks-1)*6**(blocks-b)*9**b if blocks else 1
            assert count == size*audit.COEF[length, b][n]
            if n == 26:
                predictor += count*audit.pred(length, b, 0)
        if n == 26:
            assert Fraction(predictor, 100*18**26) == audit.PRED[0]
        print(f"Section 3.1, n={n}, all {len(states):,} ordered block patterns verified.")


def edge_score(state):
    """Compute F from sticker locations using the cyclic rule in Section 2."""
    stickers = audit.sticker_state(state)
    labels = list(audit.slots())
    score = 0
    for first in range(24, 48, 2):
        home, first_axis = labels[first]
        new, axis = labels[stickers[first]]
        missing, current = home.index(0), new.index(0)
        assert first_axis == (missing + 1) % 3
        assert axis != current and labels[stickers[first+1]][0] == new
        sign = 1 if axis == (current + 1) % 3 else -1
        score += sign * (2 if missing == current else -1)
    return score


def event(record):
    state, *words = record.split(b",")
    counts, weights = [0, 0], [0, 0]
    edges = sum((2 if (x-65) % 16 // 4 == slot//4 else -1)
                * (-1 if x-65 >= 16 else 1) for slot, x in enumerate(state[8:]))
    assert edges == edge_score(state)
    for word in words:
        length, doubles = audit.types(word)
        i = int(length == 18)
        counts[i] += 1
        weights[i] += audit.numerator(26, (length, doubles))
    value = 1000*weights[0] + 1350*weights[1]
    value += 18**26 * (40*counts[0] + 30*counts[1] + 7*edges - 600)
    return int(value >= 0 or any(len(w) <= 16 for w in words)), edges


def uniform_rows(name):
    rows = refined.lines(name + ".out")
    for label in refined.lines(name + ".labels"):
        a, b = next(rows), next(rows)
        yield a if label.startswith(b'1 ') else b
    assert next(rows, None) is None


def numerical_prediction(features, weights, offset):
    """Evaluate the predictor in DETAILS.md using exact arithmetic in units of 1/100000."""
    dot = sum(a*b for a, b in zip(features, weights, strict=True))
    scaled = offset - Fraction(dot, 2**40)
    return Fraction(min(75000, max(0, ceil(scaled))), 100000)


def rates(row, cube):
    code, *words = row.split(b',')
    assert code == cube.x
    s = t = j = 0
    for word in words:
        w = Fraction(audit.numerator(27, audit.types(word)), 18**27)
        if len(word) == 18:
            j += 1
            t += w
        else:
            s += w
    r = s + t
    assert r == cube.root[1]
    if r >= 1:
        budget = (0,)*9
    elif r >= Fraction("0.4") or j >= 14:
        budget = (4, 4, 4, 4, 3, 2, 2, 1, 1)
    elif r >= Fraction("0.25") or j >= 10:
        budget = (8, 8, 8, 7, 6, 4, 3, 2, 1)
    else:
        budget = (12, 12, 12, 11, 9, 6, 4, 2, 1)
    assert tuple(cube.bs[:9]) == budget
    h = numerical_prediction(cube.f, (1100, 530, 450, 340),
                             38700-115000*s-108000*t-900*j)
    assert h*100000 == cube.h[1]
    assert (h <= Fraction("0.037")) == bool(cube.pos[1])
    return h, Fraction(4000 + floor(100000*min(1, r)), 100000)


def adjustments(group, index, extra, rows):
    data = [rates(next(rows), cube) for cube in group]
    # The continuous sum of the eight capped adjustments vanishes here.
    beta = sum(h for h, _ in data) / 8
    for _ in range(8):
        u = [min(beta-h, cap) for h, cap in data]
        if sum(u) == 0:
            break
        active = [(h, cap) for h, cap in data if beta-h < cap]
        beta -= sum(u) / len(active)
    assert sum(u) == 0 and u[index] == refined.adjust(group, index, 1)
    sign = 1 if data[index][0] < Fraction('0.085') else -1
    assert sign == group[index].side()

    def group_average(g):
        return sum(numerical_prediction(f, (1290, 674, 578, 486), 24300) for f in g)/8

    c0 = group_average([x.f for x in group])
    cap = Fraction('0.1')
    c = sum(min(cap, max(-cap, group_average(g)-c0)) for g in extra)/4
    assert c == refined.center(group, extra, 1)
    return u[index] + c, sign


def repetitions(r, sign, ds):
    if r >= 1:
        assert all(d <= 0 for d in ds)
        return 0
    z = max(0, ds[0])
    if len(ds) == 1:
        assert sign * ds[0] <= 0
        return z
    assert len(ds) == 4
    k = sum(sign*d > 0 for d in ds)
    loss = min(sum(max(0, d) for d in ds), sum(max(0, -d) for d in ds))
    zs = [max(0, d) - (Fraction(loss, k) if sign*d > 0 else 0) for d in ds]
    assert sum(zs) == max(0, sum(ds))
    return zs[0]


if __name__=='__main__': check_block_table()
