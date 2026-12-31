# Reproducing the TV decay curve

The two ordinates are sample estimates of a probability difference and an average shortfall. Both refer to the whole cube. Solid lines join the estimates at consecutive integers. The pale shading spans the gap between the estimated bounds. It has no assigned coverage probability. The plot contains no fitted decay curve, interpolation across missing observations, or monotonicity correction.

Use the commands below from `sampling/figure`. Keep Python assertions enabled.

| Command | Inputs and checks |
|---|---|
| `python3 scripts/check_numerical_curve.py` | Standard library. Checks the exact initial values, the four archived means, all plotted points, pointwise intervals and stability comparisons. |
| `python3 decay/replay_numerical.py` | NumPy. Recomputes the reduced-word masses, both estimators and the moments for every group from the compact records. |
| `python3 decay/check_piece_scores.py` | NumPy. Reconstructs the fixed scores and independently replays the first 2,048 control paths using sticker permutations. |
| `python3 decay/plot.py TV-decay.csv redrawn` | NumPy and Matplotlib. Draws the full plot and the enlarged central region. |

For a word-by-word replay, run `python3 -B decay/verify_witnesses.py`. This reads the 13 XZ streams in [witnesses](../witnesses/) and checks their original byte digests. Add `--slots` to regenerate the random prefix slots with a C++20 compiler. The [batch checks](numerical/extension-checks.csv) record the counts, maximum discrepancy of two weight computations and a digest of the plan and records for each batch.

## Which values appear in the figure?

The first 15 points use exact sphere counts, with a separate treatment of move 1. Between 16 and 45 moves we use

$$
P_n(X_n\in A_n)-P_U(A_n)\leq \mathrm{TV}(X_n,X_\infty)
\leq E[(1-\widehat r_n(X_\infty))_+].
$$

Here $P_n$ denotes the law of the random walk and $U$ denotes the uniform law on the cube. Every estimate plotted in this range uses the same event construction and the same 15-move suffix search for longer solutions. The same 30 rows of [TV-decay.csv](../TV-decay.csv) supply the coordinates, the standard errors and the pointwise limits.

## Comparing the estimates at 26 and 27 moves

The [comparison file](comparison-26-27.csv) records the four earlier means alongside the corresponding plotted estimates. The signed displacement is the plotted estimate minus the earlier mean, multiplied by 630 pixels per unit of TV. The reference values are the means of the integer records below, divided by $10^{14}$.

| Move | Earlier lower estimate | Earlier upper estimate |
|---|---|---|
| 26 | 49,152 entries in primary26.txt | 4,096 entries in upper26.txt |
| 27 | 32,768 entries in lower27.txt | 4,096 entries in upper27.txt |

The estimates in Section 3.4 use the same two primary statistics with larger final samples. The [final observation summaries](../../experiment/precision/moments.json) report 104,448 pairs for the lower estimate at 26 and 4,672 groups for the upper estimate at 27. The other two files are included for context. The original upper estimate at 26 uses the four-trial construction with the weights for 26. The original lower estimate at 27 uses the event $h(x)\le0.037$ and the weight $P_{27}(w)/P_{26}(w)$ for reduced inverse words $w$ sampled at 26. Length 27 was left uncredited. These four streams use centered corrections and directed rounding to $10^{-14}$. The choice of event and sampling budget can affect the population bounds themselves. The curves have no role in the statistical test.

## The event and the sampled density

Write $U$ for the uniform distribution, $W$ for the reduced inverse of the random scramble, $L=|W|$, and $x(w)$ for the cube solved by $w$. In the following formulas, $n$ is fixed and the dependence on $n$ is implicit. A solution $w$ has weight $\omega_n(w)=N P_n(W=w)$. Section 3.1 gives the block recurrence. We divide the calculation by length and number of double blocks.

Let $s(x)$ be the sum of the weights of the short solutions found through length 18. For each length $\ell>18$ we use a **fixed** predictor $m_\ell(x)$ of relative frequency on that length. Write

$$
p_\ell=P_n(L=\ell),\qquad p=\sum_{\ell>18}p_\ell,\qquad
m(x)=\sum_{\ell>18}p_\ell m_\ell(x),\qquad
\phi(x)=\mathbf1_{\{s(x)+m(x)<1\}}.
$$

Use $A_n=\{\phi=0\}$. These predictors help choose a set. The inequality holds for any fixed set. The predictor for each length is the exponential of a linear predictor clipped to $[-4,2]$. The inputs are fixed functions of the pieces and short-solution lists. The guide through length 28 uses the earlier development records. Longer lengths use empirical piece means from 4,194,304 independent walks run to step 52. All lengths are combined with their exact reduced-word masses. A separate logistic prediction $b(x)$ of $\phi(x)$ helps reduce the variance. The exact coefficients, input transformations and score tables are in the compact records and replay programs. They use no asymptotic extrapolation. The development data include observations from the earlier experiments, so this check should not be treated as a second independent test.

For each $\ell>18$ split a solution into a prefix $u$ of length $\ell-15$ and a 15-move suffix $v$. Generate the first axis uniformly and choose the first or second face of that axis with probabilities $19/32$ and $13/32$. Choose a turn amount uniformly. After a first face, use the opposite face with probability $5/16$. Otherwise start a new block on one of the other two axes uniformly. A second face must be followed by a new block. This gives every reduced prefix a positive probability $q_\ell(u)$.

For one draw, add $\omega_n(uv)/q_\ell(u)$ for every retained $v$ that solves the cube and makes $uv$ reduced. Average these sums over the draws at that length. Let $Q$ denote the sum of these averages. The upper estimator uses $\widehat r=s+Q$. Each word occurs in only one length, with one split. Taking expectations over the prefix draws cancels their selection probabilities. Thus $E[\widehat r\mid x]\le r_n(x)$, which proves the upper inequality by convexity.

A length query that reaches 65,536 solutions is discarded as a whole. For a nonempty prefix, a singleton passes. When several suffixes are found, inspect them in lexicographic order. Start with a budget of 768 and retain each suffix whose cost $(9/4)^{d(uv)-d(u)}$ fits, subtracting that cost. Here $d(w)$ counts double blocks. This same deterministic rule applies to the recovery draws. Different draws of an identical prefix remain separate trials. All reported solutions are independently checked on stickers.

## Recovering omitted probability

Write $I(w)=1$ if the prescribed short search or the search with the specified prefix would fail to credit $w$. This includes the deterministic retention rule. A prefix that simply did not occur in a particular sample is **not** an omission. Define

$$
M_\phi=E_n[\phi(x(W))I(W)],\qquad
M_b=E_n[b(x(W))I(W)\mathbf1_{\{L>18\}}].
$$

These are computed on independently drawn words whose solutions are known in advance. Within a class $(\ell,d)$ sample a word uniformly. Sample the class in proportion to $a_{\ell d}=\max_{t\in J}P_t(L=\ell,d(W)=d)$ and put $Z=\sum_{\ell,d}a_{\ell d}$. Retain the factor $ZP_n(L=\ell,d(W)=d)/a_{\ell d}$. Unused or recovered words contribute zero.

* The earlier 98,304 trials use $J=\{16,\ldots,39\}$, all lengths through 39. Only the short words through length 18 contribute to the current correction. There was one short omission. For those lengths the maximum over the larger range through 52 is the same.
* The new 262,144 trials use $J=\{19,\ldots,52\}$ and only lengths 19 through 52. There were 1,398 omissions, including three queries reaching the count limit.

The 1,399 omitted states were searched again through length 18 to evaluate $\phi$ and $b$. Each observation retains its original index. The other observations, which are zero, are included in the denominators and in the sample variances.

## Estimating both bounds with shared data

The following identity explains the control variates. In expectations with subscript $U$, include the random prefixes whenever $Q$ occurs. Define

$$
\begin{aligned}
T={}&E_U[(1-s-m)_+ + b(m-p)]\\
   &+E_U[(\phi-b)(m-Q)]\\
   &+p E_U[b]-E_n[b(X_n)\mathbf1_{\{L>18\}}],\\
G={}&E_U[(1-s-Q)_+-\phi(1-s-Q)] .
\end{aligned}
$$

Because $E_U[bQ]=E_n[b(X_n)\mathbf1_{\{L>18\}}]-M_b$ and $(1-s-m)_+=\phi(1-s-m)$, we have $T=E_U[\phi(1-s-Q)]-M_b$. The two numerical targets are therefore

$$
\begin{aligned}
T+M_b-M_\phi &= P_n(X_n\in A_n)-P_U(A_n),\\
T+M_b+G &= E_U[(1-s-Q)_+] .
\end{aligned}
$$

Neither the predictor nor its accuracy enters the population upper bound. The $M_b$ correction cancels the term introduced by centering. The upper estimate does not give density credit for missed words.

## Allocation and repeated observations

We use the same samples at every move from 16 to 45. Under the random-draw model the sampling units within each group are independent. Contributions on one cube remain together, including all draws, all three terms sharing a cube, and any subtractions computed on it.

1. Estimate the first expectation in $T$ by an approximation using solutions through 17 on 98,304 uniform cubes and a difference on 16,384 other uniform cubes. On each of the latter cubes subtract the approximation through 17 from the same expression through 18. The terms through 17 cancel in expectation. At depth 17 the guide supplies the predicted contribution at length 18.
2. For the second expectation in $T$, pool independent draws within each length. There are 2,048 uniform cubes with 49,160 draws each and 864 other uniform cubes with 393,280 draws each. The first 208 of the 864, fixed by index, receive eight further batches of 380,873 draws each. That adds 633,772,672 draws, giving 1,074,246,272 prefix draws in total. The weights of the three groups at each length are their shares of all draws at that length. Each proposal is still averaged at its own length.
3. Average the last line of $T$ in 8,192 independent blocks. Each block uses 2,048 uniform cubes and 2,048 independent walks of 52 moves, giving 16,777,216 of each. Only the first 45 moves are used. The simulation tracks the reduced length along each path.
4. The upper target uses all prefix draws on each of the 208 extended cubes before taking a positive part. For $G$ also form an auxiliary value on all 864 cubes by replacing the new contributions with their fixed predictions at the corresponding lengths. Subtract its mean on the 208 and add its mean on the 864. These auxiliary terms cancel in expectation. In particular, through move 27 no added length has positive weight, so this reduces to the original mean on all 864 cubes.

The replay uses the unrounded group sums, sums of squares and the two signs of the correction terms. The file [numerical-moments.csv](numerical-moments.csv) contains all eight groups for three sample fractions. [Stability comparisons](stability.csv) use the first half and the first three quarters of each group. The 208 extended and 656 other cubes form separate groups. In each comparison the same number of prefix draws is used on each retained cube. The scale is 630 pixels per unit of TV in the 1220 by 800 PNG. The axes form a golden rectangle with half a grid cell of padding on each side. All 45 move labels and 21 vertical labels are present. The separate detail covers moves 23 through 38 with a vertical grid spacing of 0.025.

The [prefix comparison](prefix-stability.csv) holds the cubes, walks and recovery observations fixed and varies only the number of extra batches from one to eight. The file reports both estimates, the shaded width and the vertical displacement from the final plot in pixels. Averaging more prefixes before taking the positive part can tighten the upper bound itself. These shifts therefore describe the effect of the sampling budget, not just sampling noise. The additional batches only involve lengths of at least 28.

The original design allowed 52 moves. For the 45-move chart we retain only length strata through 45. These slots come first in the random stream of each cube and batch. The first 325 packets were trimmed to those slots and checked against the shortened plan. The remaining packets were generated directly from the shortened plan. This leaves the estimators through move 45 unchanged because all longer words have zero weight there. The existing recovery sample keeps its original proposal and denominator, including the observations with zero weight.

During the extension we switched from a compact lookup table to the full read-only table. We ran both implementations on the same eight pilot cubes, with 407,999 prefix draws per cube. The recorded solutions and prefix indices agreed byte for byte. Replaying the retained solutions does not require either lookup table.

## Reading the uncertainty columns

The reported standard error is the square root of the sum of the within-group sample variances divided by their respective sample sizes. Each pointwise interval describes the corresponding bound under the indicated sampling design. At all 30 sampled times we combine a 96% Welch approximation on the six nonsparse groups with bounded intervals for the sparse corrections. For a nonnegative component bounded by $c$, with empirical mean $y$ on $k$ draws, the interval consists of $\mu\in[0,c]$ satisfying

$$
 k\,\mathrm{KL}(\mathrm{Bern}(y/c)\,\|\,\mathrm{Bern}(\mu/c))\le\log(600).
$$

Here $c$ is the maximum possible importance factor for that time and range of lengths. A zero cap gives a zero interval. There are at most three signed parts per bound. Two tails at $1/600$ for each use at most 0.01 in all, by the bounded-variable Chernoff inequality. This treats even a zero observed correction as uncertain when a nonzero correction is possible. The remaining normal approximation makes the combined intervals approximate.

These are descriptive, pointwise 95% intervals. They do not cover the full curve simultaneously, account for the choice of design, or enter the reported test. A sample estimate of a bound need not itself bound the TV distance. The two one-sided tests in Appendix B.2 use only the archived primary observations and their own finite-sample argument.
