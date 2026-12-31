# Reporting level for the quarter threshold

The original and follow-up designs each assigned 10^-13 to each of four tests. Those files and hashes have not changed. Both designs specify the same quarter threshold and allow consecutive ordered prefixes.

At 06:06:09 UTC on 28 December 2026 we considered a reporting level of 10^-10 per direction. This occurred after an interim look at 1,152 of 1,398 scheduled extra packets in batch b. The available lower bound on the upper-test peak at one quarter was 3,230,522,040. Its reciprocal is approximately 3.10 times 10^-10. The lower test at 26 had already exceeded 10^13. No fresh batch c had been drawn.

We retained the original primary lower test at 26 and the follow-up upper test at 27, completing the scheduled data for both batches. The observations, order, stakes, weights, corrections and search requests were unchanged. The readout at the initial 10^-13 level is included alongside that at 10^-10.

At 06:08:35 UTC the reporting level was settled at 10^-10 per direction, without splitting it. The choice of level was made during the experiment. The p-values themselves are functions only of the original tests and ordered observations. For the intersection–union test take the larger of the two anytime p-values. If the mixing time differs from 27, at least one of the two component nulls is true. The maximum is at least the p-value for that null. Its validity is unconditional over the experiment. The two individual numerical endpoints have simultaneous confidence at least 1 − 2 times 10^-10. The sensitivity check allowing a choice among three lower and two upper protocol tests is reported separately.

The proposed fresh-data checks in replication/ and change/ require new batches beginning with c. The two batches a and b suffice at the reported level. No further batch was used and no evidence from an unrun check is counted.

### Fixed-size readout

At 06:15 UTC we added a supplementary fixed-sample analysis.
For this comparison we use the entire second batch by itself for both of
the same tests, with 32,768 pairs and 4,096 groups. These batch sizes
were fixed before examining b. The choice to include this summary was
made later, after interim results, and is not presented as prospective.
Condition on the earlier information used to design the follow-up.
Use exactly the primary classifier, its controls and the two stake grids
specified above. Evaluate only the last product mixture within b for
each test. Markov's inequality bounds its fixed-size upper-tail p-value.
Show the usual one-sided, one-sample Student t reference values for the
same two sets of adjusted observations as approximations. Do not use
a normal or Student reference law to certify a tail at 10^-10.
The comparisons reuse b and do not constitute independent replication
or an alternative route to declaring 27 if the main tests fail.
