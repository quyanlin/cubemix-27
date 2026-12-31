# Direct check of the one-turn decrease

This supplementary calculation addresses the size of d26 minus d27. It was set out locally while the extra queries for b were in progress. No c inputs existed. Only the fresh data from c onwards are to be used, in the same order as in the main experiment. The original decision procedure for the mixing time and the fresh-data check of that decision remain unchanged. No extra solver requests are needed.

Take n,m equal to 26,27 or 27,26. Use the primary classifier and predictor at 26 and the follow-up classifier and predictor at 27. Let R be the usual ratio for the 26-step walk reweighted to n, let f be the classifier at n, let g be its word-type predictor in units of one (so the integer table is divided by 100), and set c = 0.46. Use

    A_i = R_i ( f(X_i) - g_i ) + E[R_i g_i]
    B   = V_m + sum_i f(Y_i)/8

where V_m is the follow-up observation on the same eight uniform states. A uses the walk sample only. B includes all dependence among the uniform states, including the selected index, control and extra packets. These nine variables, the eight A values and B, are mutually independent under the sampling assumptions. E[A_i] - E[B] <= d_n - d_m by the expectation inequalities of the original designs. No other controls are used in A or in f(Y).

For each threshold t test the null d_n - d_m <= t. Each group contributes the factor

    (1 + s(c - t - B)) product_i (1 + s(A_i - c)/8).

Use the equal-weight mixture of running products for s in {0.16,0.24,0.32,0.40,0.52}. Every factor is positive because A_i >= -1, B <= 2.14 and |t| <= 0.104. Independence gives the product of the expected factors for one group. The nine expected factors have arithmetic mean at most one under the null, hence their product is at most one. Use ordered prefix maxima. Floor A_i and round B up on the grid of spacing 10^-14. The walk subproduct and the updated cumulative product are rounded down in units of 2^-256. No pointwise rounding can increase the evidence. The precise calculation is in scripts/change.py.

Invert on [-0.104,0.104] with spacing 0.0001. The distance between the laws of the reduced words at times 26 and 27 is less than 0.104, which bounds the absolute change in distance by contraction. Use this deterministic endpoint if a grid search gives no rejection. For each direction use evidence cutoffs 40, 200, 2000 and 10^13. By a union bound the corresponding two-sided error probabilities are at most 0.05, 0.01, 0.001 and 2 times 10^-13, respectively, conditional on the data through b. Each row has its own coverage statement. Report the direct check separately. Do not choose between it and the interval from the four original endpoints or pool their evidence.
