# Rubik’s Cube Scrambling: 3, 9, and 27

**Yanlin Qu** · Code, data and Lean proofs

At each step we choose one of the 18 face turns of a $3\times3\times3$ cube independently and uniformly. Let $d_n$ be the total variation distance from the uniform distribution after $n$ moves, starting from a solved cube.

The spectral gap is $1/9$. The Monte Carlo results put $d_{26}$ above $1/4$ and $d_{27}$ below $1/4$ at a simultaneous confidence level of $1-10^{-13}$. Since $d_n$ is nonincreasing, these comparisons give a mixing time of 27 moves.

| Paper | Directory | What to check |
|---|---|---|
| The 9 · Appendix A | [spectral](spectral/) | Group actions, exact moments, rounding bounds and the exclusion of larger eigenvalues |
| The 27 · Appendix B | [sampling](sampling/) | Scrambles, solutions, adjusted observations, confidence bounds and Figure 1 |
| Appendix C | [lean](lean/) | The mathematical deductions and their hypotheses, checked with Lean 4.19.0 and Mathlib |

## Start here

Run the following command from the repository root with Python 3.10 or later. It uses only the standard library and makes no network requests.

~~~sh
python3 -B verify.py
~~~

This checks the SHA-256 manifest, evaluates the spectral inequalities using the recorded integers, checks the two estimates from the ordered observations, and verifies all 45 pairs of plot coordinates. For the next step, reconstruct the main observations from the sampled configurations and solution lists.

~~~sh
python3 -B verify.py --full
~~~

Both commands leave the large solver tables out of the calculation. For independent checks, follow the links below. The full spectral rebuild is optional and is the only step requiring the large matrix recurrences.

- [Compare the generator tables and repeat the integer calculations](spectral/README.md)
- [Replay the main experiments and the separate figure experiment](sampling/README.md)
- [Compile the proofs and replay the declarations in the Lean kernel](lean/README.md)

## Numerical results

| Quantity | Sampling unit | Units | Estimate | SE | Simultaneous one-sided bound |
|---|---|---:|---:|---:|---:|
| $L_{26}\le d_{26}$ | Independent pair | 104,448 | 0.2733 | 0.0018 | $L_{26}>0.259082$ |
| $d_{27}\le U_{27}$ | Independent group | 4,672 | 0.2357 | 0.0018 | $U_{27}<0.249473$ |

The estimates are means of bounding statistics. The [confidence calculation](sampling/README.md#confidence-bounds) uses nonnegative supermartingales and permits monitoring. It accounts for dependence between the two experiments. The [figure](sampling/figure/) uses a separate sample and search design, including at moves 26 and 27.

![Figure 1. Estimated lower and upper bounds on total variation distance at moves 1 through 45. Both curves cross one quarter between moves 26 and 27.](sampling/figure/TV-decay.png)

## Scope of verification

[The spectral theorem](lean/Cube/TheNine.lean) takes `SpectralCertificate` as a hypothesis. Its finite inputs are checked by the programs in [spectral](spectral/). The [lower](lean/Cube/Search.lean) and [upper](lean/Cube/TheTwentySeven.lean) inequalities use no spectral certificate. The simulated observations and the confidence calculation are checked outside Lean. Replaying saved draws checks the recorded computations under the stated sampling assumptions. It cannot establish the independence of the original random bits.

The [citation file](CITATION.cff) identifies the project. When citing results, include the release or commit examined.
