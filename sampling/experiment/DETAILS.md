# Numerical choices for Appendix B

This file records the constants behind the two estimates in the table. See the separate figure directory for the parameters used by the plot. The mathematical definitions of the bounds and the confidence argument are in the paper.

## Search and observations

Uniform integers are drawn by rejection sampling. We model the operating system's random bits as independent and fair. The solver receives only the two configurations in a randomized order. It checks lengths in increasing order through 18 and retains at most 32 distinct reduced words per length. Stop at the first length for which any of these conditions holds.

* The length is at most 15 and a solution is found.
* The length is 16 and at least six solutions are found, or a solution has at least three doubles at that length.
* The list at this length has reached 32 solutions.

Each suffix search credits at most 96 solutions compatible with the prefix. All words used in the scores are checked for length, distinctness, reduction and their effect on the stickers. The deterministic search schedule is checked in scripts/consistency.py. No claim of shortest length is required.

For the lower observation H, the prediction 100 g is 100 for a word through length 16. At length 17 the values for 0, 1, 2 and at least 3 doubles are respectively 53, 65, 81 and 95. At lengths 18 through 26, respectively, the values are 46, 36, 31, 28, 26, 25, 24, 23 and 22. The exact centering constant is computed in src/audit.py. For an independent derivation see the block recurrence in scripts/check_article.py.

## Prefix counts

Use the first applicable row in each trial, with R the sum of the short-solution contributions at move 27 and j the number of solutions found at length 18.

| Condition | Counts for prefix lengths 1 to 9 |
|---|---|
| R at least 1 | 0, 0, 0, 0, 0, 0, 0, 0, 0 |
| R at least 0.4 or j at least 14 | 4, 4, 4, 4, 3, 2, 2, 1, 1 |
| R at least 0.25 or j at least 10 | 8, 8, 8, 7, 6, 4, 3, 2, 1 |
| Otherwise | 12, 12, 12, 11, 9, 6, 4, 2, 1 |

At length 1 the individual proposals are uniform over the 18 moves, sampled without replacement. For longer prefixes, at total length l = 18 + k the proposal mass of a full reduced word with b double blocks is proportional to 4^(l-b) 9^b. Sum over all possible completions to obtain the prefix probability, with repeated draws retained.

## Group adjustments

Use the corner and edge sticker numbering of src/audit.py. The rows of results/focus/vectors.txt are triples (i,d,v), each with 576 entries in v, one per corner and edge sticker pair, corner first. For cube x permuting these pairs, component z_i(x) is 2^(-40) times the sum of d times the inner product of v and xv over rows with first entry i. Let [y] denote y rounded up to a multiple of 10^(-5) and clipped to [0,0.75]. With S, T from Section 3 at move 27, set

~~~text
h(x) = [0.387 - 1.15 S - 1.08 T - 0.009 j - 10^(-5) (1100,530,450,340) dot z(x)]
c(x) = [0.243 - 10^(-5) (1290,674,578,486) dot z(x)]
~~~

Use sign +1 when h is less than 0.085, and sign -1 otherwise. For the group of eight choose beta so the following eight entries sum to zero.

~~~text
u_i = min(beta - h(x_i), 0.04 + floor(10^5 min(1,R(x_i))) / 10^5)
~~~

The sum is continuous in beta and changes sign. For the correction C, use four fresh groups of eight uniform cubes. Subtract the mean value of c in the original group from that in each fresh group, clip each difference to [-0.1,0.1] and average. The functions rates, adjustments and repetitions in scripts/check_article.py reconstruct the observation equations. The additional three trials at 27 were needed for 489 of the 4,672 groups.

## Confidence calculation

Each entry below is divided by 1000. The mixture assigns the same mass to each entry in its row.

~~~text
H   4 8 12 16 20 24 28 32 40 50 60 75 100
V   40 80 120 160 200 250 300 350 400 460 520 580 640 700 760 820 880 940 1000
~~~

The verification rounds H down and V up in units of 10^(-14). It starts every product at 2^256 integer units and rounds down after each multiplication. The peak crossing is checked at the reported grid points and the adjacent millionths. A separate calculation in scripts/assert_limits.py encloses the processes from both sides using 2^192 units and the full observational roundoff intervals. The exact final-product check at one quarter uses integers without intermediate rounding.

The two streams may be dependent. The confidence level refers to the coverage of the stated procedure under the sampling assumptions. The rule for displaying a power of ten was fixed before collecting the extension samples. Coverage is asserted for each fixed level.
