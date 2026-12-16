# Primitive k-full sums in five real quadratic Euclidean rings

[![CI](https://github.com/lluiseriksson/primitive-k-full-sums-real-quadratic-rings/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/primitive-k-full-sums-real-quadratic-rings/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Lluis Eriksson

Companion code for the monograph *Primitive k-full sums in five real quadratic Euclidean rings*, published on AIRR.SCIENCE as [ARR-2026-1WV0KZE3TQ8E2907](https://airr.science/papers/ARR-2026-1WV0KZE3TQ8E2907/).

[Monograph](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Statement concordance](STATEMENT_CONCORDANCE.md) · [Exact results](verify/results.txt) · [Lean audit](verify/axioms.txt) · [Independent SymPy check](checks/check_independent_sympy.py) · [Checksums](SHA256SUMS)

## Results

We count primitive signed triples of nonzero algebraic integers with sum zero in the real quadratic fields of discriminants 5, 8, 12, 13 and 17, where every prime ideal dividing a term occurs at least k times. Terms are pairwise comaximal, and triples are taken up to permutation and one common unit. The height is the multiplicative height M, the geometric mean of the largest absolute values at the two real embeddings.

* **Unconditional.** An exhaustive search through M at most 2^40 finds eight classes at order five, three at orders six and seven, and one at every higher order. All-unit triples are settled at every height.
* **Conditional.** Assuming the absolute spectral height inequality of the external, unrefereed preprint [E] and its stability consequence (hypothesis (S), stated in Section 4 and derived line by line from the quoted theorems in Appendix A), these counts are complete at arbitrary height for every k of at least 6. Among triples with exactly two units, the only conditional class at order five lies in discriminant 8 and fails at six.
* **Open.** At order five, triples with at most one unit could still occur in five finite height intervals above 2^40, one per field. No all-height classification at order five is claimed.

Strict cap per cell: the bound on H = log M, followed by the strict binary exponent for M.

| D | k = 5 | k = 6 | k = 7 | k = 8 | Classes at 5 through the cutoff | Classes at 6 and 7 |
| -: | -: | -: | -: | -: | -: | -: |
| 5 | 32.66215, 48 | 16.55657, 24 | 15.93473, 23 | 15.55739, 23 | 1 | 1 |
| 8 | 34.89883, 51 | 16.51683, 24 | 15.89653, 23 | 15.52012, 23 | 1 | 0 |
| 12 | 37.95527, 55 | 17.85139, 26 | 17.17946, 25 | 16.77173, 25 | 0 | 0 |
| 13 | 39.86489, 58 | 19.91639, 29 | 19.16458, 28 | 18.70837, 27 | 1 | 0 |
| 17 | 41.88709, 61 | 20.85967, 31 | 20.07137, 29 | 19.59303, 29 | 5 | 2 |

## Verification boundary

This repository is **not** a formal proof of either main theorem. The scopes are as follows (Section 11 of the monograph and [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md)).

* **Lean 4.36.0 kernel** (pure `Init`, no Mathlib, no `sorry`, no added axioms, no `native_decide`). The 61 audited theorems check the integer and rational endpoints of the analytic estimates, the directed-rounding log enclosures, the calibration inequalities, the cap and order implications, the fundamental-unit boxes, the full finite exponent sieve, arithmetic identities and explicit witnesses. The passage from these integer certificates to statements about real logarithms is argued in the text.
* **`classified` is a bookkeeping implication.** It quantifies over an uninterpreted `inside : Prop` (membership in the searched height window) and takes two explicit premises: `spectral` (the certified comparison implies `inside`) and `search` (`inside` and order-five fullness imply catalog membership). Neither premise is proved in Lean.
* **Computer-assisted, outside the kernel.** The 2^40 enumeration (five joins, about 34.4 billion pair comparisons) runs in signed 128-bit C++, with independent Python checks of norm multiplicities, returned triples and small joins.
* **Mathematical arguments in the text.** The number field arguments, the real and local analysis, enumeration coverage and the specialization of [E].
* **Independent cross-check.** `checks/check_independent_sympy.py` shares no code with `verify/`. Using SymPy rationals and mpmath at 50 digits, it recomputes the fee, the eighteen calibration rows with exact margins, every budget of Propositions 5.3 and 7.1 to 7.3, the twenty cap cells, the constants N and C, and the unit sieve cutoffs.

## Layout

| Path | Contents |
| - | - |
| `RealKFull/`, `RealKFull.lean` | Lean 4.36.0 library (Init only) |
| `Audit.lean`, `verify/axioms.txt` | `#print axioms` for all 61 theorems and the expected output |
| `verify/verify_zero_float.py` | Exact integer and rational verifier; compiles and runs `verify/join.cpp` for the five searches |
| `verify/arithmetic.py`, `verify/bounds.py` | Exact arithmetic and bound modules used by the verifier and tests |
| `verify/test_verify.py` | 36 pytest cases |
| `verify/results.txt` | Expected verifier output |
| `verify/replay.sh` | Full offline replay, including the byte-identical PDF rebuild |
| `checks/check_independent_sympy.py` | Independent SymPy and mpmath cross-check |
| `paper/` | Monograph source and PDF |

## Reproduce

Requirements: Lean 4.36.0 (via `elan`, pinned in `lean-toolchain`), Python 3.12 with pytest, SymPy and mpmath, and GNU C++ with `__int128` support.

```sh
sha256sum --strict --check SHA256SUMS
lake build --wfail
lake env lean Audit.lean | diff -u verify/axioms.txt -
python -W error -u verify/verify_zero_float.py | diff -u verify/results.txt -
pytest -W error -p no:cacheprovider -q verify
python -W error checks/check_independent_sympy.py
```

The joins take about a minute on a few cores. Set `JOIN_WORKERS=1` on machines with limited memory. `bash verify/replay.sh` runs every step above in a clean temporary copy and also rebuilds the monograph with three pdfLaTeX passes. Byte-identical PDF output requires TeX Live 2023.

Continuous integration runs the Lean build with `--wfail`, the axiom audit diff, the zero-float verifier with all five joins, the pytest suite and the independent SymPy check on every push.

## Citation

Lluis Eriksson, *Primitive k-full sums in five real quadratic Euclidean rings*, AIRR.SCIENCE ARR-2026-1WV0KZE3TQ8E2907 (2026). <https://airr.science/papers/ARR-2026-1WV0KZE3TQ8E2907/>

## License

Code, Lean sources and verification scripts are released under the [MIT License](LICENSE). Copyright (c) 2026 Lluis Eriksson.
