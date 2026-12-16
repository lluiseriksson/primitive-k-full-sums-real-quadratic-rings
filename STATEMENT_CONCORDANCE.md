# Statement concordance

All theorem names below are in the Lean namespace `RealKFull`. The paper is [main.pdf](paper/main.pdf). The independent executable entry point is [verify_zero_float.py](verify/verify_zero_float.py). The [audit](Audit.lean) names every theorem in the development. The replay compares its output against [axioms.txt](verify/axioms.txt) and checks the dependency list of each theorem.

## Logical scope

Theorem 1.1 combines three results with different hypotheses.

* Section 9 proves the all-unit classification without any height hypothesis. Its exponent sieve for exactly two units is exhaustive through the displayed cutoffs. The extension to arbitrary exponents uses Theorem 1.2.
* Section 10 proves the unconditional classification through \(M\le2^{40}\). The large joins are computer-assisted calculations outside the Lean kernel.
* Theorem 1.2 uses the absolute spectral height inequality [E] and its stability consequence. The spectral estimates, their local coefficient-ring setup and the field and real analysis arguments are mathematical inputs to the arithmetic certificates. The assignment of ideal orders and the identification of canonical representatives with the abstract triples also use the paper's proofs.

The Lean declaration `classified` is a formal bookkeeping (assembly) implication, not a formalization of Theorem 1.1. It quantifies over an uninterpreted proposition `inside : Prop`, standing for membership in the searched height window, and takes two explicit premises. The premise `spectral` takes the certified comparison below the search threshold to `inside`. The premise `search` takes `inside` and order-five fullness to membership of the canonical triple and its orders in the catalog. The kernel only composes these premises with the verified lemmas `coverage` and `lowerOrder` and the catalog filter. The mathematical substance checked by Lean lies in the separately verified finite cover, cap and unit sieve lemmas listed below. No proof of the spectral theorem or of an exhaustive C++ run is embedded in Lean, and none of the Lean files contains `sorry` or an added axiom.

Hypothesis (S) is the specialization of Theorems 2.1 and 3.3 of the external, unrefereed preprint [E]. Appendix A of the monograph quotes those two theorems, the pivot lemma (Lemma 2.2 of [E]) and the data they use verbatim, and derives each line of the dictionary of Section 4 (units, heights, masses and the threshold \((R+W)/2\), the reflection sign replaced by \(+1\), the bound \(\Delta_\alpha\le h(P)+h(\alpha)\) and the continuity extension to real shifts). In particular `firstOrder` is a minimality assertion for the numerical test. No solution above the cutoff is implied.

## Height chain

| Paper | Kernel certificates | Independent computation and mathematical step |
|---|---|---|
| Section 2 | `productNorm`, `fundamental`, `selection`, `selectionStep` | `arithmetic.py` tests both norm equations in the box and computes splitting. The text proves the lattice bound and the simultaneous extremum. The integer selection step uses a common denominator. |
| Lemma 3.1 | `leader`, `cubic` as used by `archTwelve`, `archSix` | `bounds.arch` bisects both cubic majorants on every cell. The text derives the exact means, applies concavity and distinguishes the three possibilities for leadership. |
| Proposition 4.1 | `tailBound`, `logTable`, `machin`, `gammaBound`, `fee`, `overweight` | `constant_check` integrates the ordered reciprocal intervals with rational log enclosures and checks the three scalar overlaps. The paper applies the two spectral statements and handles a rational overweight mark separately. |
| Section 5 | `word121`, `word22`, `closeCosts` | The local lifting and kernel restrictions are proved in the text. The integer inequalities use a common scale for the actual loss and its bound. The dyadic cost function takes eight times the loss and returns the numerator over 368. |
| Section 6 | `gainRows`, `edgeLogs`, `edgeGains`, `increment`, `starts`, `propagate`, `debt_antitone` | `integral` partitions at every affine crossing. The kernel uses the closed form, twice the depths and weights in thousandths. Both test gains at scale \(10^8\). The proof of superadditivity is in the text. |
| Propositions 7.1, 7.2 and 7.3 | `oddCosts`, `ternaryCosts`, `dyadicTwelve`, `dyadicSix` | `local_check` checks the rational majorants. The paper proves the tame and wild depth bounds, counts the quarter and half fibres, and normalizes split and ramified weights. |
| Theorem 1.2 and Section 8 | `table`, `row_valid`, `affine_ratio`, `tailForm`, `strict_tail`, `strict_step`, `den_pos`, `smallHeight` | `cap` computes (14) as a fraction. The Lean quotient `num / den` represents \(10^5\mathcal H_D(k)\) and all comparisons are cross-products. The first three steps are finite tests, followed by a strict tail for all orders from eight. |
| Nonunit corollary in Section 8 | `finiteRecipTable`, `reciprocal`, `transport` | `reciprocal` in Python finds the last order permitted by the comparison and the lower log grid for the minimum norm. Lean propagates exclusion beyond this order and checks every remaining product. The norm gap is proved in the text. |
| Exhaustion after Theorem 1.2 | `coverage`, `firstOrder` | For each field the comparison at five exceeds 40 times the upper endpoint for log two. At six it is below 40 times the lower endpoint. This establishes the exact first covered order. |

## Unit and search chain

| Paper | Kernel certificates | Independent computation and mathematical step |
|---|---|---|
| Proposition 9.1 | `unitBoxes`, `fundamental` | The two real triangle equalities force the largest exponent to be twice the middle one. Equivalently both successive gaps are at most one since every fundamental unit has square greater than two. The kernel checks the resulting signs and exponents. |
| Section 9 | `exponentLimits`, `fiveSieve`, `eightSieve`, `twelveSieve`, `thirteenSieve`, `seventeenSieve`, `exceptionalNorm` | `unit_sieve` uses coordinates. Lean uses the signed trace recurrence and evaluates both signs at every exponent below the strict endpoints. The rejected norm 64 at seventeen has prime ideal orders three. |
| Residual power test | `consecutiveBounds`, `gapExcludes` | Lean proves exclusion of every possible residual power from certified consecutive bounds. The single-prime reduction and the trial division invariant are justified in Section 9. |
| Section 10.1 | `productNorm` | `join.cpp` uses prime generators and recursive products. `validate_anchors` checks all 2,249,265 anchors for range, distinctness in each field and full equality of norm multiplicities against `euler`, computed from splitting symbols. |
| Lemma 10.1 and Section 10.3 | `binaryResidue`, `residueKey`, `pageCover`, `idealMinors` | The paper proves the unit interval, the target ranges, necessary congruences, page traversal and gcd criterion. The join tests 34,360,768,956 pairs across the five rings. Key collisions are resolved by exact coordinates. |
| Section 10.4 | `witnesses`, `factorizations`, `catalogProof` | Lean checks the sums, squared heights, unit multipliers and Bézout identities. A separate computation on the catalog checks the gcd and recovers the positive orders by division. The paper identifies the indicated bases as primes. Python computes ideal orders and orbits and independently joins all signed pairs through \(2^{10}\). |
| Theorem 1.1 | `lowerOrder`, `finiteCounts`, `persistent`, `classified` (bookkeeping implication with premises `spectral`, `search` and uninterpreted `inside : Prop`) | The catalog contains eight records of a canonical triple with the positive orders in term order. Empty orders mean all units. The two conjugate order-seven rows remain separate. Only the unit row persists from eight. |

## Independent SymPy/mpmath cross-check

[check_independent_sympy.py](checks/check_independent_sympy.py) shares no code with `verify/`. It works with SymPy rationals, symbolic integration and mpmath at 50 digits. It recomputes the fee \(\Phi=-0.33454748554\ldots\) from the definitions of Section 4 and from its closed form, and all eighteen calibration rows by quadrature with exact margins. The fifteen tuned rows have margins of 0.295 to 9.696 units of \(10^{-8}\). The rows (2,1,0), (5/2,1,0) and (5/2,1,1) have margins of \(4.30\cdot10^{-4}\), \(8.49\cdot10^{-4}\) and \(5.54\cdot10^{-4}\). The script also checks every budget of Propositions 5.3 and 7.1 to 7.3, the twenty cap cells against `results.txt`, the constants \(N,C\) and \(k_0=6\), the unit sieve cutoffs \(j_*\) with their norm survivors, and the catalog. Run it with `python3 checks/check_independent_sympy.py` using any Python that has SymPy and mpmath.

## Reproduction and provenance

The [results transcript](verify/results.txt) includes exact cap fractions, exponent cutoffs, every surviving signed norm, join sizes, signed norms, heights, minimum orders and coverage. The zero-float audit parses every Python file in the verifier and counts floating or complex literals, true-division operations and calls to floating conversion or dynamic evaluation. The numerical code uses integers and rational fractions throughout.

The source fingerprints in [foundations.sha256](verify/foundations.sha256) correspond in order to references [E], [B], [R], [K] and [Q]. They identify conventions and the conditional input. Those external source files are unnecessary for replay. The project checksum list covers the local review payload.
