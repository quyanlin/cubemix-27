# Appendix C · Lean verification

[Theorem statements](Audit.lean) · [Kernel transcript](kernel-report.txt) · [Spectral inputs](../spectral/)

## Build and replay

The [toolchain](lean-toolchain) is Lean 4.19.0. The [Lake manifest](lake-manifest.json) pins Mathlib v4.19.0 and its transitive dependencies. From this directory, with Lean's toolchain manager and Python 3.10 or later installed, run

~~~sh
lake exe cache get
lake env python3 -B verify.py
~~~

The first command fetches dependencies and cached library objects. To use a prepared installation offline, pass the Lean executable and the paths containing the compiled dependencies directly. Use the platform's search-path separator if there are several directories.

~~~sh
python3 -B verify.py --lean /path/to/lean --deps /path/to/compiled/dependencies
~~~

[The driver](verify.py) compiles all project modules into a new temporary directory in dependency order. It enables `autoImplicit=false` and `warningAsError=true`, checks the axiom dependencies in [Audit.lean](Audit.lean), and launches [Tools/Kernel.lean](Tools/Kernel.lean) in a second process. This process imports only the external libraries and replays the local declarations with `Lean.Environment.replay`. The two checks use the same Lean kernel.

The [recorded run](kernel-report.txt) includes 49 local modules and 2,015 replayed declarations, of which 1,213 are theorems. All 48 explicit axiom checks used only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The replay skips compiler-generated unsafe or partial entries and rejects any skipped theorem or local axiom.

## Map from the paper to Lean

All names below are in the `Rubik` namespace.

| Claim | Main files | Declaration or input |
|---|---|---|
| Cube, 18 moves and total variation | [Geometry](Cube/Geometry.lean), [Walk](Cube/Walk.lean), [Regular](Cube/Regular.lean), [Distance](Cube/Distance.lean) | `P_score`, `score_witness`, `decay` |
| Theorem 1 | [TheNine](Cube/TheNine.lean) | `spectral_radius`, `theNine`, with `C : SpectralCertificate` |
| Count and weight of solutions | [Moves](Cube/Moves.lean), [Reduction](Cube/Reduction.lean), [Weights](Cube/Weights.lean), [Shapes](Cube/Shapes.lean), [Variation](Cube/Variation.lean) | `Reduction.weight_from_shape`, `Reduction.weight_identity` |
| Section 3.2 · Lower bound | [Variation](Cube/Variation.lean), [Search](Cube/Search.lean) | `lower_le`, `lower26` |
| Section 3.3 · Upper bound at move 27 | [TheTwentySeven](Cube/TheTwentySeven.lean) | `Design.tilde_le`, `upper27` for a valid four-trial protocol |
| Observation means and one-sided limits | [LowerObservation](Cube/LowerObservation.lean), [Shortcut](Cube/Shortcut.lean), [UpperObservation](Cube/UpperObservation.lean), [Link](Cube/Link.lean) | `H_mean`, `H_floor`, `V_mean`, `V_ceiling`, `lower_observation`, `upper_observation` |
| Crossing at one quarter | [TheTwentySeven](Cube/TheTwentySeven.lean) | `crossing` assumes $L_{26}>1/4$ and $U_{27}\le 1/4$ |

## Interface with the computations

The spectral proof establishes the implication from the finite hypotheses in [SpectralCertificate](Cube/TheNine.lean) to the gap, relaxation time and TV decay rate. The certificate has four fields.

| Field | Required information | Independent checks |
|---|---|---|
| `localChecks` | [LocalChecks](Cube/FourFaces.lean), including [two-face moments](Cube/TwoGroup.lean), [Gram data](Cube/Gram.lean), [three-face extensions](Cube/Extensions.lean) and four-face comparisons | [moments](../spectral/audit/check_moments.py), [modes](../spectral/audit/check_modes.py), [transports](../spectral/checks/transports.py), [subtractions](../spectral/audit/check_subtractions.py), [corner factorization](../spectral/audit/check_factor.py) |
| `table` | [Coset table](Cube/Branch.lean) for the four-face subgroup | [actions](../spectral/audit/check_actions.py), [coset words](../spectral/audit/check_words.py) |
| `chart` | [Coordinates](Cube/Blocks.lean) for the action on even edge reversals, including signs | [generator tables](../spectral/audit/check_actions.py) |
| `blocks` | [Twelve blocks](Cube/Columns.lean), [filter recurrences](Cube/Filter.lean) and [rounding](Cube/Grid.lean) | [integer ranges](../spectral/audit/check_ranges.py), [filter bounds](../spectral/audit/check_filters.py), [record comparison](../spectral/audit/check_records.py) |

The external programs and the identification of their data with the mathematical hypotheses remain part of the computer-assisted proof. They do not produce a Lean term of type `SpectralCertificate`. The two finite-time inequalities are independent of that certificate. In particular the upper bound is formalized for the design at move 27. The statistical evidence for the two comparisons in `crossing` is in [sampling](../sampling/).
