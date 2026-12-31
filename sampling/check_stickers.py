"""Check the two-sticker proof and its connection to the stored scores.

Run from the sampling directory. No numerical packages are needed.
"""
import sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / "experiment" / "src"))
import audit

# Opposite pairs are indexed from zero in this program. The two stickers
# of a given edge occupy consecutive entries in the permutation table.
slots = list(audit.slots())
axes = [a for _, a in slots]
turns = tuple(audit.TURN.values())
assert len(turns) == 18

def u(a, b, axis):
    return int(axes[a] == axis) - int(axes[b] == axis)

def check_stickers():
    expected = {1: (16, 2, 0), 0: (2, 14, 2), -1: (0, 2, 16)}
    for a in range(24, 48):
        b = a ^ 1
        assert slots[a][0] == slots[b][0]
        for turn in turns:
            assert turn[b] == (turn[a] ^ 1)
        for axis in range(3):
            from_score = u(a, b, axis)
            count = Counter(u(turn[a], turn[b], axis) for turn in turns)
            assert tuple(count[i] for i in (1, 0, -1)) == expected[from_score]
            assert count[1] - count[-1] == 16 * from_score
        for home in range(24, 48, 2):
            difference = u(a, b, axes[home]) - u(a, b, axes[home+1])
            sign = 1 if a % 2 == 0 else -1
            assert difference == sign * (3 * (home//8 == a//8) - 1)
            assert difference == u(b, a, axes[home+1]) - u(b, a, axes[home])
    print("All 24 oriented positions, three axes, 18 moves and 12 choices of original edge passed.")

def check_averages():
    # Expand in formal, ordered products of the projections. The only
    # reduction needed here is A_f A_f = A_f, even for noncommuting faces.
    first, second, expected = Counter(), Counter(), Counter()
    for f in range(6):
        expected[(f,)] += Q(1, 24)
        for g in range(6):
            expected[(f,) if f == g else (f,g)] += Q(3, 4*36)
    for i in range(3):
        for k in range(6):
            if k // 2 == i:
                continue
            row = (2*i, 2*i+1, k, k)
            for f in row:
                first[f] += Q(1, 12*4)
                for g in row:
                    second[(f,) if f == g else (f,g)] += Q(1, 12*16)
    assert first == Counter({f: Q(1,6) for f in range(6)})
    assert second == expected
    assert (4 * Q(15,16) - 1)/3 == Q(11,12)
    assert (4 * Q(11,12) - 1)/3 == Q(8,9)
    print("The two averaging identities hold coefficient by coefficient.")

def check_example():
    counts = Counter(audit.ID.translate(turn).translate(other) for turn in turns for other in turns)
    for i, expected in ((3,2),(6,1)):  # R1L1 and R1U1
        cube = audit.ID.translate(turns[0]).translate(turns[i])
        assert cube != audit.ID and all(cube != turn[:48] for turn in turns)
        assert counts[cube] == expected
    expanded = bytes([65,68,71,73,66])  # R1 L1 U1 U3 R2
    reduced  = bytes([67,68])           # R3 L1
    assert audit.apply(audit.ID,expanded)==audit.apply(audit.ID,reduced)
    print("The reduction example and both two-move counts agree.")

def check_records():
    count = 0
    for batch in "abcd":
        with (root / "experiment" / "results" / "confirm" / (batch + ".in")).open("rb") as inp:
            for line in inp:
                cube = line.strip()
                state = audit.sticker_state(cube)
                total = 0
                for home in range(24, 48, 2):
                    a, b = state[home], state[home+1]
                    total += u(a,b,axes[home]) - u(a,b,axes[home+1])
                saved_rule = sum((3 * ((v-65)%16//4 == j//4) - 1)
                                 * (1 if v-65 < 16 else -1)
                                 for j, v in enumerate(cube[8:]))
                assert total == saved_rule
                count += 1
    assert count == 2 * 104448
    print("F agrees with the experimental formula for all", count, "initial cubes.")

if __name__ == "__main__":
    check_stickers()
    check_averages()
    check_example()
    if "--full" in sys.argv:
        check_records()
