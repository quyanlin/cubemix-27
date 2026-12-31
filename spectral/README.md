# The 9 · Spectral calculation

[Lean hypotheses](../lean/README.md#interface-with-the-computations) · [Interpolation nodes](results/gap/ru.nodes) · [Trial vectors](results/gap/modes.dat) · [Independent checks](audit/)

The argument excludes nontrivial eigenvalues above $8/9$. It uses return counts for the two-face walk, spectral projections in the three-face walk, and polynomial bounds on the remaining four- and six-face representations. The recorded integers allow the inequalities to be checked without running the large recurrences.

| Calculation | Quantity checked | Result |
|---|---|---:|
| Two faces | Upper bound on the rank above the threshold | 4,555 |
| Two faces | Upper bound on squared Hilbert–Schmidt error | $2.408\times10^{-19}$ |
| Three faces | Sum of thirteen upper bounds | $<0.000289$ |
| Four faces | Rank bounds on the two larger spaces | $<0.01150$ and $<0.00189$ |
| Six faces | Largest rank bound across twelve blocks after exclusions | $<0.00483$ |

## Standard checks

Run these commands in this directory with assertions enabled.

~~~sh
python3 -B verify.py
python3 -B verify.py --actions
python3 -B verify.py --rebuild --threads 1
~~~

The first command uses just Python 3.10 or later. It checks file hashes, the group orders by a stabilizer chain on the 48 movable stickers, the edge scores, the corner comparison by exact elimination, the Hermite trace from the integer moments, and the inequalities derived from the integer norms. All threshold comparisons use integers or rational upper bounds. Printed decimal summaries are for reading.

The second command also compares the four- and six-face action tables with the sticker permutations. It uses a C++20 compiler to stream all generator entries in the three-face inductions to an independent Python reader. It rebuilds the cosets from the actual permutations of the 48 stickers, checks all phases and signs, and checks the marked-corner corrections.

The third command additionally rebuilds the 20 moment and norm files. It compiles six additional C++20 programs and runs the jobs in sequence. A full run takes hours and the largest recurrence uses about 9.1 GiB for two arrays. It needs a C++ compiler with 128-bit integers, such as Clang or GCC. The CXX environment variable selects the compiler. Do not disable assertions. The default is one worker. Increasing the thread count does not change any integer result. A valid, completed file under work/replay is checked and reused. An interrupted file ending in .partial is recomputed. To obtain an entirely fresh build, use a new extraction of this directory.

## Independent checks

Run `python3 -B audit/run.py` from this directory to compare the sticker actions with the Lean source, check coset representatives, check the allowed subtractions, and repeat the trace and norm calculations independently. This requires C++20, GMP with the C++ interface, and a 64-bit system. The check reads [the Lean sticker table](../lean/Cube/StickerTables.lean) as text. It does not invoke Lean. Add `--returns` to recompute the 501 closed-walk counts using non-backtracking walks.

The [second set of integer outputs](audit/Reports/replay/) comes from a separate run of the original 20 jobs. [The comparison](audit/check_records.py) checks 1,168 exact records. The independent Gram check enumerates all 73,483,200 elements of the two-face group. These give different checks of the data, with some shared code. See the [correspondence with the Lean hypotheses](../lean/README.md#interface-with-the-computations).

## Inputs

The inputs to the proof are the cube moves, a set of rational interpolation nodes and twelve small trial vectors. The supplied nodes and trial vectors may be regarded simply as witnesses. No eigenvalue or eigenvector returned by a numerical eigensolver is used as an exact value.

* src/audit.py constructs the 18 turns from the 48 moving stickers. Corners numbered 0 to 7 use x and y signs given by the two low bits and z equal to their product times the sign of the third bit. The corner sticker axes are in order 012 for the first four positions and 021 for the others. Edge labels use the missing axis, followed by the two sign bits in cyclic order. The independent C++ construction is in src/cube.hpp.
* results/gap/ru.nodes gives the common denominator, the scaled threshold and 212 scaled nodes. The Hermite trace is checked by polynomial division and logarithmic differentiation at the double roots. Each summand is enclosed separately.
* results/gap/modes.dat has twelve records. Each header gives the corner label k, edge label e, weight d, 10^15 times the trial eigenvalue and the number of entries. Each pair of integers x,y represents (x + y exp(2 pi i/3)) / 2^50. The first six records form results/modes.dat.
* For k = 0 mark one active corner. Otherwise use the six ternary digits of |k| in increasing place order. Take their orbit under H, subtracting the last digit from all digits modulo three. Sort by the resulting base-three integer, with slot zero least significant. Negative k adds the reordering sign of the two equal digits specified in the paper. Edge labels 0, 1, 2 and 3 mean no mark, one mark, an unordered pair and an alternating pair. Positions are numbered in increasing order. Edge coordinates run fastest, in lexicographic order. The zeroth trial is the constant 1.
* The indicator of the high subspace on L excludes all types in W3. The direct induced actions and the nine extensions are implemented by coset transport. For a coset representative c, write cm = h c' after a move m and act on the label by h. Only the base coset initially has nonzero entries before subtractions. Parity causes no loss of cosets as the seven active edges permit both parities.

### How the inputs were chosen

The optional command below uses NumPy and SciPy. It writes candidates in a new directory. Numerical eigensolver output can differ slightly across platforms, so the computations above use the archived rational inputs.

~~~sh
python3 -B prepare.py work/candidates
~~~

For the nodes we use a 213-point Gauss–Radau rule with the threshold $u$ fixed. The monic degree-212 polynomial $p$ with the other nodes as roots satisfies $L((y-u)y^i p(y))=0$ for $0\le i<212$, where $L(y^k)=\operatorname{tr}((TT^*)^k)$. We refine the roots numerically and round them to multiples of $10^{-64}$. The trace verification uses only the resulting rational nodes and integer moments.

An optional [integer check of the node construction](audit/check_nodes.cpp) verifies that the 212 moment equations have a unique monic solution. It then checks a sign change in each of 212 disjoint rounding intervals. This check uses GMP and `pkg-config` and needs no numerical eigensolver.

~~~sh
mkdir -p work
c++ -std=c++20 -O2 audit/check_nodes.cpp -o work/check_nodes $(pkg-config --cflags --libs gmpxx)
./work/check_nodes results/gap/long.dat results/gap/ru.nodes
~~~

For each trial representation we select an approximate unit eigenvector near the target in [prepare.py](prepare.py), rotate its phase so that a largest coordinate is positive real, and round the coefficients in the basis $1,\exp(2\pi i/3)$ to multiples of $2^{-50}$. Both the residual calculation and the direct Gram calculation use these rounded values. Candidate generation can be skipped entirely.

## Integer records

| Program | File under results | Quantity checked |
|---|---|---|
| returns | gap/long.dat | Number of walks returning to a fixed left vertex at each even time through 1000, low 64-bit limbs first |
| gram | gap/gram.log | Two exact squared norms, one by direct evaluation and one by Parseval |
| transfer | gap/i0.log through i6.log | Single columns for the first seven terms in the trace on L |
| bundle | gap/b7.log through b12.log | Nine single columns for each remaining term |
| bundle | final/t7.log and t8.log | Higher degree at the zero extension for terms 7 and 8 |
| quartet | gap/m2.log and m4.log | Squared Frobenius norms on the four-face modules |
| global | gap/g.log | Squared Frobenius norms on the twelve six-face blocks |

Each norm is an integer sum of squares prior to division by the square of the working scale. Only the header and the integer columns enter the verification. Program timings and floating point displays are ignored. The corner action on D uses its own exact check in checks/corners.py.

The polynomial parameters in the notation of Appendix A are as follows. At the two indicated extensions the higher-degree result replaces the original result.

| Columns | a | b | m | f | B |
|---|---|---|---|---|---|
| L, term 0 | 0.9165 | 999/1099 | 86 | 30 | 2^54 |
| L, terms 1 to 6 | 0.9165 | 999/1099 | 86 | 30 | 2^50 |
| L, terms 7 to 12 | 0.9165 | 31/35 | 42 | 20 | 2^49 |
| L, terms 7 and 8 at the zero extension | 0.9165 | 249/277 | 124 | 8 | 2^49 |
| M, both modules | 0.901 | 996/1108 | 108 | 0 | 2^40 |
| G, all twelve blocks | 1333/1500 | 7/8 | 42 | 0 | 2^38 |

The checker allows one unit of error even for a real L entry. For M and G a real entry has half a unit of error. The binomial formula for Chebyshev polynomials and upward integer square roots give the upper bounds.

## Implementation checks

The return calculation uses an equitable partition. It verifies the four neighbor classes, with multiplicity, at every vertex and verifies that the starting class is a singleton. At time s the largest possible value is 4^s. The code provides floor(s/32)+1 limbs and checks the final carry.

The Gram calculation evaluates five successive three-point Fourier transforms over the Eisenstein integers. At an intermediate stage each term pairs distinct input entries and distinct output entries up to unit phases. Cauchy–Schwarz bounds the total complex modulus by 2^100 times tr(B), with tr(B) < 4556. An Eisenstein coordinate has modulus at most twice this, so signed 128-bit arithmetic suffices. For D = 2^50 the coefficient of B at g is an integer divided by 2 D^2 |K|. The direct line of gram.log gives the sum of the squares of these integer numerators in radix 2^32, low terms first, without carrying. Dividing this sum by 4 D^4 |K| gives tr(B^2) exactly.

For an independent calculation before the Fourier transform, write v(q) for its input at twist character q. Twice the real part of the transform is the transform of v(q) plus the conjugate of v(-q). The parseval line gives four times the sum of squared moduli of these symmetrized inputs. Orthogonality requires 243 times this integer to equal four times the direct sum. Each squared numerator is accumulated in seven convolution columns. Each weighted 32-bit digit product contributes below 6 times 2^64 to a column, and fewer than 8 times |K| products contribute per column, well within 128 bits.

In the direct induction for term 0 the corrections are pure corner coset functions and products of a function of one inactive sticker with functions of at most two marked edges. For term 1 the corner factor tracks one marked position or one inactive sticker. For terms 2 and 3 it is a function of the marked position multiplied by the inverse phase of its representative twist. This is the one-sticker Fourier component because the transported twist plus the original twist equals the new twist plus the stabilizer twist. Each term in kernelE depends on just two current edge positions. Terms 4 through 6 have no such subtraction. Removing the mean from real columns is permitted. All these subtractions vanish under the required projection. The optional recentering and relative-twist corrections in the exploration code are disabled by the commands in verify.py.

For the nine extensions, the largest allowed component magnitudes are 2^53 for the usual steps and 2^50 for the higher degree steps. Multiplication by a cube root of unity costs at most a factor two per component. The absolute sum of the move weights is 12. Thus 35 times 24 plus 116 is below 1024 and 277 times 24 plus 940 is below 8192. The componentwise bounds and the rounding offsets keep the step numerators within signed 64-bit integers. The direct induction uses 128-bit intermediates. Every recurrence checks the resulting ranges and the square sums. On the four- and six-face modules the programs also check all permutations used for reducing the number of columns.
