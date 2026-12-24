# Formalization of Brevig, Ortega-Cerdà and Seip, *Idempotent Fourier multipliers acting contractively on H^p spaces* (2021)

A Lean 4 / Mathlib formalization of

> O. F. Brevig, J. Ortega-Cerdà, K. Seip, *Idempotent Fourier multipliers acting contractively on H^p spaces*, Geom. Funct. Anal. **31** (2021), 1377–1413. [doi:10.1007/s00039-021-00586-0](https://doi.org/10.1007/s00039-021-00586-0). arXiv:2103.16186. MR4386412.

The formalization was directed by one of the authors.

For a set `Γ` of frequencies, `P_Γ` keeps the Fourier coefficients of a function in `Γ` and deletes the others. The paper describes the sets `Γ ⊆ ℕ₀^d` for which `P_Γ` is a contraction on the Hardy space `H^p(𝕋^d)`. If `p` is not an even integer, they are the restrictions of cosets of `ℤ^d`. If `p = 2(n+1)`, they are the sets with `E_n(Γ) = Γ`, where `E_n` is an extension defined by the integer geometry of `Γ`, and the answer depends on `d` and on the dimension of `Γ`. On `𝕋^∞` this gives an operator that is bounded on `H^p` if and only if `p = 2, 4, …, 2(n+1)`.

## What is proved

All the numbered results of the paper with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `IdempotentHardy`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1: contractive projection sets for `L^p` | `theorem_1_1`, `IsCoset.isContractiveLp` | `LpSets.lean`, `Sufficiency.lean` |
| (2.1), translations | `isContractiveLp_translate_iff` | `Sufficiency.lean` |
| (2.2), Examples 2.1, 2.2 | `coeff_average_annihilatorMeasure`, `example_2_1`, `example_2_2` | `Sufficiency.lean` |
| Lemmas 2.3, 2.4 and the expansions of the norms | `lemma_2_3`, `lemma_2_4`, `lemma_2_4_top`, `integral_norm_rpow_line`, `integral_norm_rpow_plane` | `Perturbation.lean` |
| Lemma 2.5, Theorem 1.2 for `p = ∞` | `lemma_2_5`, `eq_cosetSpan_inter_of_top` | `Top.lean` |
| Theorem 1.2: the contractive restriction property | `theorem_1_2`; for `𝕋^∞`, `theorem_1_2_infinite` | `Main.lean` |
| Lemma 3.1, Shapiro's characterization of orthogonality | `lemma_3_1`, `shapiro` | `Duality.lean` |
| Theorem 1.2 for `p < ∞` not an even integer | `eq_cosetSpan_inter_of_not_even` | `NotEven.lean` |
| Theorem 1.3: `P_Γ` is a contraction on `H^{2(n+1)}` iff `E_n(Γ) = Γ` | `theorem_1_3` | `EvenExponent.lean` |
| (1.1), (3.2), completions, Lemmas 3.2, 3.3 | `exists_isRep_of_mem`, `mem_nExt_iff`, `nExt_nCompletion`, `lemma_3_2`, `lemma_3_3` | `Extension.lean` |
| (2.10) is false | `not_affineIndependent_generates` | `Extension.lean` |
| Lemmas 3.8, 3.9: sets of dimension two | `lemma_3_8`, `lemma_3_9` | `Planar.lean` |
| Lemmas 3.10, 3.11: sets of full dimension in `ℕ₀²`, `ℕ₀³` | `lemma_3_10`, `lemma_3_11` | `FullDimension.lean` |
| Examples 3.4–3.7 | `example_3_4`, …, `example_3_7`, `exists_hasDim_of_three_le` | `Examples.lean` |
| Theorem 1.4: the operator on `H^p(𝕋^∞)` | `theorem_1_4`, `dense_trigPoly`, `dense_trigPoly_top` | `InfiniteTorus.lean` |
| Section 4.2: the Bohr correspondence, Corollary 4.2 | `tendsto_besicovitchMean`, `dirichletNorm_eq`, `corollary_4_2` | `Dirichlet.lean` |
| `f ≠ 0` a.e. for `f ∈ H^1` (quoted in the paper) | `MemHardy.ae_ne_zero` | `Nonvanishing.lean` |

**All the theorems of the paper are true. Some of its proofs are not correct as printed**: the claim (2.10), that a set of frequencies contains affinely independent generators of its coset, is false, and the proofs of Lemmas 3.8–3.11 contain false steps. They are repaired here; Lemmas 3.8, 3.9 and 3.11 have new, shorter proofs. See [`NOTEBOOK.md`](NOTEBOOK.md) and the corrected paper in `fixed/`.

Not formalized: results that the paper quotes and does not use (Helson–Rudin–Cohen, Andô, Douglas, Bayart–Mastyło), Problem 4.1, which is open, and some remarks. The complete list is in [`blueprint/README.md`](blueprint/README.md).

## Statements

- The definitions are in [`IdempotentHardy/Defs.lean`](IdempotentHardy/Defs.lean).
- The torus is `ι → Circle` for a countable set `ι`, with its Haar measure of mass 1: `ι = Fin d` is `𝕋^d` and `ι = ℕ` is `𝕋^∞`. Frequencies are finitely supported functions `ι →₀ ℤ`.
- `H^p` is the space of functions of `L^p` whose Fourier coefficients vanish outside `ℕ₀^d` (`MemHardy`).
- `IsContractiveHp p Γ`: for every `f` in `H^p` there is a `g` in `H^p` with the coefficients of `P_Γ f` and `‖g‖_p ≤ ‖f‖_p`. By `isContractiveHp_iff_operator` and `isContractiveHp_iff_trigPoly` this is the same as a linear operator of norm at most one, and as a contraction on the polynomials.
- `cosetSpan Γ` is `Λ(Γ)`, `extDist` is the distance `d(Γ, λ)`, `nExt n Γ` is `E_n(Γ)` and `nCompletion n Γ` is `E_n^∞(Γ)`.

## Repository

| Path | Content |
|---|---|
| `IdempotentHardy/` | the formalization |
| `IdempotentHardyChallenge.lean`, `IdempotentHardySolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 65 main theorems. `IdempotentHardyChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `IdempotentHardy/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems of `IdempotentHardy/` are `propext`, `Classical.choice` and `Quot.sound`.
- `IdempotentHardy/` has @FILES@ files and about @LINES@ lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build IdempotentHardy
```
