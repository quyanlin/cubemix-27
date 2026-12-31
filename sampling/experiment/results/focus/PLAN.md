# Follow-up protocol for the boundary at 26 and 27

The present protocol is a supplement to the original four tests. It uses batch a for tuning only. Batch b's raw randomized state inputs have already been generated, but have been left unexamined and have not yet been passed to the solver. This specification is fixed before solving b. Its samples start with b and continue in input order through any further independent batches. No observations from a or an exploratory pilot enter these new tests. The original readout can still use a. There is no independence requirement between different tests.

The scripts in the two design manifests specify all numerical choices. Each of the four new one-sided tests has a failure budget of 1e-13, in addition to the original four budgets. Use Ville's inequality and invert the monotone tests at thresholds between 0.18 and 0.32, with the exact integer lower enclosure of the product mixture. Assume independent unbiased random bits for all sampling, and the same fixed search map for each query of a given type. All checkpoints are complete prefixes. A row is never dropped on account of its result, its cost or a missing solution.

## Lower bounds

The pair design is unchanged. The set used at each time is determined by Root.pos and uses only the state and the deterministic root witness list. For n equal to 26 or 27, reweight the walk term by the mass ratio of its reduced word at n versus 26. This discards nonnegative mass at length 27. Center the function cost/100 under that same restricted law. Add centered linear controls from the fixed integer arrays in vectors.txt. Their two population means are computed exactly by a 26-step matrix power and transitivity on a corner sticker and an edge sticker. No claim about the accuracy of an eigenvector is required. Use the DOWN grid of stakes in thousandths with equal weights, applied to the lower observation minus the threshold.

## Upper bounds

Use the same eight uniform states, uniform index and first extension packet as in the original protocol. Each deficit is one minus an estimate of the density from distinct valid short words and the inverse-probability weighted valid extensions in that packet. Missing words receive zero weight. Conditional on the chosen state one could generate four independent packets with exactly the same budget and law. In fact, generate three more only on the union of the two triggers in refined.py. The side of the trigger is a function only of the root. For a given time, use the extra packets only when its own trigger fired.

For a list of four deficits let the correction be the smaller of the total positive part and the total negative part, divided by the number on the triggering side, and applied only when the first is on that side. The correction is zero when that count is zero. A root mass at least one also makes it zero. By exchangeability, the positive part of the first deficit minus this correction has the same expectation as the positive part of the mean of all four deficits. Jensen's inequality gives an upper bound on the total variation distance.

Add the zero-sum index adjustment in adjust and the average of four clipped differences in center. Each difference uses a fresh group of eight independent uniform states and has mean zero by exchangeability of the two groups. The upper observation is at most 1.14. Use the UP grid of stakes in thousandths with equal weights, applied to the threshold minus the upper observation. Different group sizes of the lower and upper tests play no role in validity.

## Audit

Use refine_inputs.py on each completed base batch and run the unmodified confirm extend solver on the new requests. Use refined.py with all follow-up batches for the complete readout. Do not mix a into the follow-up readout. Archive the actual inputs, randomized order labels, prefix requests, witnesses, group choices and cheap uniform states. The independent Python readout replays the words as permutations of the 48 moving stickers and recomputes probabilities and test decisions with integer or rational arithmetic.
