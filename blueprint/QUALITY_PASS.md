# Quality pass (Tau Ceti filters)

One pass (2026-12-24) by two agents that had not written the proofs, one for `Torus`, `Average`, `CircleUniqueness`, `Nonvanishing`, `Sufficiency`, `Perturbation`, `LpSets`, `Top`, `Duality`, `NotEven`, `EvenExponent`, the other for `Extension`, `Planar`, `FullDimension`, `Examples`, `Main`, `InfiniteTorus`, `Dirichlet`, following `GUIDE_quality.md`. `Defs.lean` was not changed. Of the statements of the tag `scaffold-reviewed` one was changed: `nExt_nCompletion` lost the hypothesis `T ⊆ ℕ₀^d`, which is not needed.

## Mechanical checks on the final tree
* `scripts/lbuild IdempotentHardy`: success, no warning (Mathlib standard linter set). The challenge and solution files build too.
* `#lint in IdempotentHardy` (14 linters): 478 declarations plus 479 generated ones, no error.
* Axioms of all the constants of `IdempotentHardy/` (958, of which 873 theorems, private and generated ones included): `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-reviewed .`: no statement changed except the approved one.
* `scripts/check_constants.sh`: the 155 constants of `IdempotentHardyChallenge.lean` (65 main theorems) are equal to those of the project.
* `scripts/check_binders.py IdempotentHardy`: nothing to review. `NatBinders`: only indices, dimensions, exponents and integer coefficients.
* No `sorry`, `axiom`, `native_decide` or `set_option` in `IdempotentHardy/`. 19 files, 9105 lines.

## Q1. Library duplicates: changed
* `Continuous.memLp_of_hasCompactSupport` instead of `MemLp.of_bound` and compactness (`InfiniteTorus`, `Dirichlet`); `Ring.map_choose` instead of a lemma on real binomial coefficients; `integral_eq_zero_of_mul_left_eq_neg` for the orthogonality of the monomials; `Measure.haarMeasure_unique` for `Circle.toCircle`.

Left, since no library lemma was found (searches by name and keyword, not exhaustive): `enorm_le_eLpNorm_top`, `exists_fin_of_card_eq`, `choose_eq_prod`, `choose_two_complex`, `abs_rpow_sub_rpow_le`, and the private lemmas of `CircleUniqueness`.

## Q2. Project duplicates: changed
* `Torus`: public lemmas for the components of `monoMap`, `mono_sum`, `mono_mulSingle`, `trigPoly_sub`, `trigPoly_sum`, `trigPoly_eq_linearCombination`, `integrable_mul_conj_mono`, `integral_coe_zpow_haarMeasure`, instead of private copies. `multiplier_apply` is stated once, in `Average`.
* `Extension`: `mem_cosetSpan_range`, `sum_zsmul_mem_nExt` (the padding argument, before in three files), `add_sub_mem_of_nExt_eq` (three copies), `nExt_eq_self_of_le`.
* No name is declared twice. The only declarations without a use are statements of the reviewed list.

Left: the Taylor estimates of `(1+w)^s` in `Perturbation` and `NotEven`, which have different forms; the integrability argument inside `coeff_Lp_add`, which the self-contained statement file copies; `multiplierPNat`, the analogue of `multiplier` for another index type.

## Q3. Hypotheses and imports: changed
`nExt_nCompletion` (above). Two imports removed (`Main`, `CircleUniqueness`). The other imports were checked by reading, only two of them by removal.

## Q4. Proofs: changed
No declaration has more than 60 lines (before: 16 had). The proofs were split into private lemmas (`Average`, `Torus`, `Perturbation`, `Top`, `Duality`, `Examples`, `Extension`, `FullDimension`, `Planar`) or shortened with the new lemmas of `Torus` (`Top`, `NotEven`). The mathematical arguments are the same.

## Q5. Names and docstrings: changed
Every declaration has a docstring. `theorem` is used uniformly. Remarks on the paper refer to the items of `NOTEBOOK.md`. The provenance lines of `CircleUniqueness` and `Dirichlet` stay.

## Q6. Blueprint: changed
The documents A–F describe the final proofs.
