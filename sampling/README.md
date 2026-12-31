# The 27 · Monte Carlo estimates

[Paper results](../README.md) · [Main experiment](experiment/) · [Figure 1](figure/)

The main experiment estimates one lower bound at move 26 and one upper bound at move 27. The figure uses its own samples and a common design for moves 16 through 45. Each experiment has a separate directory.

## Run the checks

From the repository root, run either command using Python 3.10 or later. Both use only the standard library.

~~~sh
python3 -B sampling/verify.py
python3 -B sampling/verify.py --full
~~~

The first starts with saved observations. The second replays the retained solutions as permutations of the 48 moving stickers, reconstructs the statistics, checks the order of the samples, and verifies the endpoints from both sides. It also runs the independent [rational calculation](check_sampling.py). Neither command solves fresh cubes or requires a pruning database.

These additional checks are independent of one another.

| Command from the repository root | Purpose | Additional requirements |
|---|---|---|
| `python3 -B sampling/verify.py --cpp` | Second reconstruction with a 54-sticker C++ reader and rational arithmetic | C++20, GMP and its C++ interface |
| `(cd sampling/experiment && python3 -B scripts/sampling_extension.py)` | Check the sampling transformations | NumPy |
| `python3 -B sampling/verify.py --figure` | Reconstruct the plot from the compact records, replay the solution lists and regenerate the prefix draws | NumPy, C++20 |

## What was sampled?

| Batch | Pairs for $H$ | Groups for $V$ | Role |
|---|---:|---:|---|
| a | 16,384 | 0 | Used in designing the upper estimator |
| b | 32,768 | 4,096 | First upper sample |
| c | 4,096 | 512 | Precision extension |
| d | 51,200 | 64 | The upper groups, labeled `u01`, reuse the first 512 uniform members of d |
| **Total** | **104,448** | **4,672** | Each observation enters its own stream once |

The lower observation $H$ is computed from a 26-move scramble and an independent uniform cube. The upper observation $V$ uses a group of eight uniform cubes and four independent control groups. Conditional on the corresponding design, observations are iid within each stream. The streams share some uniform cubes. The [fixed rules](experiment/DETAILS.md) define the predictors, prefix budgets, shortcuts and bounded adjustments.

The [observations](experiment/observations/) are stored by batch as rational numbers and rounded integers. See [the final moments](experiment/precision/moments.json) for the sample means, standard errors and the precision checks, including the look at 4,608 groups. The article uses the final records for `primary26` and `upper27`.

## Confidence bounds

Appendix B uses a mixture of nonnegative supermartingales. The reported endpoints use the maximum over the ordered sample prefixes. For a joint level of $1-10^{-13}$, the threshold in each direction is $2\times10^{13}$. The table gives the floor of each peak for the exact rational observations, computed by [check_sampling.py](check_sampling.py), and the value at the next, more stringent grid point.

| Stream | Endpoint | Sample index at peak | Floor of peak | Adjacent grid point | Floor of adjacent peak |
|---|---:|---:|---:|---:|---:|
| Lower | 0.259082 | 103,685 | 20,042,661,692,806 | 0.259083 | 19,953,902,480,382 |
| Upper | 0.249473 | 4,661 | 20,083,191,834,778 | 0.249472 | 19,996,612,306,529 |

The [inversion](experiment/precision/joint.json) uses conservatively rounded observations. Its process values are slightly smaller and give the same endpoints. It also includes a final-sample calculation. The field `k` counts the nines after the decimal point in the confidence percentage, so $k=11$ gives $1-10^{-13}$. The [rounding checks](experiment/precision/rounding.json) enclose each process on both sides at the reported endpoint and the adjacent grid point.

The [first design](experiment/results/confirm/PLAN.md), [second design](experiment/results/focus/PLAN.md), [reporting history](experiment/results/REPORTING.md) and [extension plan](experiment/PLAN.md) document the sequence of analyses. These checks reuse observations. The confidence level is a property of the procedure at each fixed level, under the sampling assumptions of Appendix B.
