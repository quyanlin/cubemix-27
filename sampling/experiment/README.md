# The quarter threshold

This archive contains the inputs, solutions, predictions and numerical checks for Section 3.4 of *Rubik's Cube Scrambling: 3, 9, and 27*. Nothing from the decay plot enters the two estimates. The archive can be checked without the search database. See [the numerical settings](DETAILS.md) for the search schedule, prefix counts, prediction constants and stake grids.

## Reproduce the reported bounds

Run from this directory using Python 3.10 or later, with assertions enabled. All four commands below use only the standard library.

~~~sh
python3 -B scripts/verify_extension.py --quick
python3 -B scripts/verify_extension.py
python3 -B scripts/assert_limits.py
python3 -B scripts/integer_check.py precision
~~~

The first command checks file integrity, the retained observations, the precision rule, exact sums and sums of squares, and the two confidence bounds. The second also checks each reported solution as a permutation of the 48 moving stickers, carries out the reductions, reconstructs the observations from the samples and checks the supplementary comparison. This can take several minutes. Reruns compare the regenerated records byte for byte with the supplied files. The third command bounds both roundoff directions at the printed endpoints and at the adjacent millionths. The fourth forms the final mixture at one quarter by exact integer products of the rounded observations.

For an additional check on the sample transformations and a separate reconstruction of the article formulas, run the following commands. The first needs NumPy.

~~~sh
python3 -B scripts/sampling_extension.py
python3 -B scripts/check_article.py
python3 -B scripts/article_numbers.py
~~~

The optional independent C++ reader uses all 54 sticker positions, a separate recurrence for the word counts, rational arithmetic and directed binary intervals. It requires a C++20 compiler and GMP with the C++ interface. It writes under work. Its companion compares every observation, both unrounded sums and sums of squares, and the two one-sided comparisons.

~~~sh
python3 -B scripts/cpp_replay.py
~~~

## Files and observations

| Path | Description |
|---|---|
| PLAN.md | Sample size and reporting rule for the precision extension |
| results/confirm | Original lower rule, blinded pairs, labels, initial solution lists, selected indices and first prefix trials |
| results/focus | Upper design, sticker vectors, additional trials, independent centering groups |
| observations | Exact rational scores and conservatively rounded integers by batch |
| precision/moments.json | Both original readouts, the scheduled precision checks and final values |
| precision/primary26.txt, precision/upper27.txt | Final ordered observations in units of 10 to the power minus 14 |
| precision/joint.json | Inversion, including the neighboring grid points and the terminal-only check |
| precision/rounding.json | Independent roundoff enclosures at the threshold and adjacent endpoints |
| precision/article-primary26.json, precision/article-upper27.json | Raw observations summarized before and after the controls |
| results/scores | Historical comparison data, before this extension |
| results/REPORTING.md | History of reporting levels in the earlier runs |
| results/replication, results/change | Earlier plans for supplementary checks on new observations only |
| precision/fresh-change.json | Separate paired comparison, based on complete new upper groups |

The first 16,384 pairs (a) contribute to H only. They were used to design the follow-up estimator V. The next 32,768 pairs (b) enter both streams. The added batch c contributes 4,096 pairs and 512 groups. Batch d contributes 51,200 pairs. Its first 512 uniform members supply the 64 groups called u01. These 512 pairs occur once in the lower estimate. The replay verifies the reused records against the corresponding prefix of d. The two estimators may be dependent. The individual observations within each experiment follow its fixed sampling law under the stated random-bit assumption.

The initial 4,608-group upper readout narrowly missed the SE target. The upper stream stopped at 4,672 groups. The moments file records every scheduled check. Raw sample variances use the divisor n minus one. The stopping checks compare the exact squared SE with the squared target. The confidence calculation uses the ordered observations, including every completed prefix, with equal noncoverage allocations to the two prespecified directions. It does not extrapolate a normal tail from the SEs. The calculation in rounding.json independently encloses the two processes at the printed endpoints and the adjacent grid points.

The archived first trials also include requests of length 28 for historical diagnostics. Those words have zero weight at move 27. Some repeat trials were triggered only at move 26. The reported upper statistic uses additional trials only when the trigger for move 27 fires.

The original hash lists and protocols are included. Hashes establish file consistency, not the date of a protocol or the randomness of the original entropy. Verification checks the recorded draws and computations under the assumptions in Appendix B. The original search program is included for inspection. Its large lookup tables are unnecessary for this replay.
