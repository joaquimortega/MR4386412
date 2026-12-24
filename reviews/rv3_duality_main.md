# Referee rv3: duality, `p = ∞`, `p` not even, Theorems 1.2, 1.3, 1.4, Dirichlet series

Scope: `Top`, `Duality`, `NotEven`, `EvenExponent`, `Main`, `InfiniteTorus`, `Dirichlet`; the definitions of `Defs` that they use; `blueprint/C_duality.md` (without "Nonvanishing"), `blueprint/F_main.md`; pages 1378–1381, 1386–1392, 1407–1410 of the PDF. The commit reviewed is the scaffold; `Average.lean` was changed (after rv1) while I worked, see finding 1.

**No false statement, no blocker.** One major finding on an interface (already solved by the later change of `Average.lean`), one major erratum missing in the notebook (found also by rv1).

## Verdicts
| Module | Verdict |
|---|---|
| `Top` | accept |
| `Duality` | accept (minor 2, 3) |
| `NotEven` | accept |
| `EvenExponent` | accept |
| `Main` | accept (minor 4) |
| `InfiniteTorus` | accept with the new `exists_trigPoly_tendsto` (major 1); minor 5, 6 |
| `Dirichlet` | accept (minor 7) |
| `C_duality.md`, `F_main.md` | proofs correct; complete up to 1, 3, 5 |
| `NOTEBOOK.md` 1, 9, 10, 19, 20 | correct (additions proposed for 10 and 20); 11 has to be rewritten |

## Findings on statements and documents
1. **`dense_trigPoly_top` ↔ `exists_trigPoly_tendsto` (major, interface).** The proof in `F_main.md` ("the Fejér means converge in `L²`, a subsequence a.e.") does not follow from the `exists_trigPoly_tendsto` of the scaffold: for `p = ∞` it gives the bound of the norms and the convergence of each coefficient, but no convergence in any `L^q`; and the "private version" announced in `A_torus.md` cannot be used from `InfiniteTorus`.
 *Fix:* polynomials `c` independent of `p`. The new version in `Average.lean` (`f` integrable, then `∀ p, 1 ≤ p → MemLp f p → …`) does it: use `p = ∞` for the bound and `p = 1` for the convergence. I proved `dense_trigPoly_top` in Lean from this version (commit `3ae7f49`): `tendstoInMeasure_of_tendsto_eLpNorm`, then `TendstoInMeasure.exists_seq_tendsto_ae`.
 Update `A_torus.md` (delete the private version) and `F_main.md` (`L¹` is enough).
2. **`lemma_3_1` (minor, optional).** `hΓ : Γ ⊆ cone ι` is not necessary for the truth: `P_Γ = P_{Γ ∩ ℕ₀^d}` on `H^p`, and the written proof works with `f = P_Γ h`, whose frequencies are in `Γ ∩ ℕ₀^d`. It is used only because `isContractiveHp_of_integral_eq_zero` asks the condition for all `c` with support in `Γ`. The paper has the hypothesis, so keep it; do not weaken the auxiliary lemma to `Γ ∩ cone ι`, because then `hΓ` would become unused.
3. **`C_duality.md`, small gaps (minor).** (a) Shapiro (⇐): "divide" needs the case `‖f‖_p = 0`, which is trivial. (b) Lemma 3.1, sufficiency, is not mentioned: apply the previous lemma, a polynomial with frequencies in `Γ ⊆ ℕ₀^d` is in `H^p` (`coeff_trigPoly`). (c) `eq_cosetSpan_inter_of_not_even`: `G` is continuous only for `εn < 1`; this is also what Fubini needs.
 (d) `Ring.choose s k ≠ 0` for `s ∉ ℕ`: name the lemma, `Ring.descPochhammer_eq_factorial_smul_choose`, and the product `∏_{i<k}(s-i)`.
4. **`theorem_1_2_infinite` (minor, coverage).** `k` is finite. For `d = ∞` the definition on p. 1379 (`1 ≤ k ≤ d`) can be read to include sets of infinite dimension. The result is still true: the positive part does not use the dimension, and for `p = 2(n+1)` the set of Example 3.7 with infinitely many unit vectors is closed by (*) of `E_examples.md` (`C` is a finite sum). *Fix:* one line in "Not formalized" of `README.md` ("sets of infinite dimension in `𝕋^∞`").
5. **`exists_blockWeight_large`, document (minor).** `‖∏_j F(z_{block j})‖_p = ‖F‖_p^m` is quoted with `measurePreserving_monoMap` and `haarT_eq_pi`; these give the product measure over `Fin m × Fin r`, not over `Fin m → (Fin r → Circle)`, and the step between them is missing.
 *Fix:* add: "the image of `haarT ℕ` under `z ↦ (block_j z)_j` is `Measure.pi fun _ ↦ haarT (Fin r)`: `measurePreserving_monoMap` for the family `(j,i) ↦ single (r j + i) 1`, `haarT_eq_pi`, `Measure.infinitePi_map_curry` with `infinitePi_eq_pi`; then `integral_fintype_prod_eq_pow` for `|F|^p`". For `p = ∞`: `‖F‖_∞` is attained by compactness, and `enorm_le_eLpNorm_top`. Also say that `r ≥ 1` (for `r = 0`, `0 ∉ Γ` gives `Γ = ∅`, which is contractive).
6. **Boundedness in Theorem 1.4 (minor, deviation without a reason).** The paper takes `‖T_{m,n}‖ = ‖P_Γ‖^m = 1` from (4.1); the document uses Theorem 1.3 on `𝕋^∞` for `S_m`. This is correct (`E_{k-1}(S_m) = S_m` block by block, because `E_{k-1}(Γ) = Γ`). *Fix:* write the reason: it avoids Fubini with the operator acting on some of the variables.
7. **`README.md`, "Not formalized" (minor).** Not in the list: the formula of p. 1410 for the projection on `Ω(n) = m` (`example_2_2` has finitely many variables, so it does not cover it), and the isomorphism `(ℚ₊,×) ≅ ℤ^(∞)` (only its part `ℕ → ℕ₀^(∞)`, in `range_bohrLift`).
8. **`README.md`, diagram (minor).** "all → Main → (Examples, …) → InfiniteTorus" is not the import graph: `InfiniteTorus` imports `EvenExponent, NotEven, Top, Examples`, and `Main` is a leaf.

## Errata
### Items reviewed
- **1: correct.** `Γ = {0,6,10,15}`: the differences are `6,10,15,4,9,5` and `1` is in none of the six cosets. Both repairs are complete. For `p = ∞` independence is not needed since `|g₁(z)| = |(F-εz^m)(w(z))|` is at most the norm on the whole torus. For `p` not even: `∫_ζ∫_z G(ζw(z)) = ∫G`.
- **9: correct**, checked with the TeX (l. 881–890) and the PDF. The line with `|1+z_j| ≥ (2-ε)` is true as printed but it is not what is needed.
 **10: correct;** add that for `p = 1` the sentence "`log|f|` will be in `L^1`" (p. 1390) needs `f ≢ 0`; for `f = 0` (3.1) is trivial.
- **11: rewrite.** As it stands it says that the frequencies are those of `E_n(Γ)`, which is what the paper says; there is no misprint. Proposed: "p. 1391–1392, proof of Theorem 1.3: `Γ₀` must be chosen. If `λ ∈ E_n(Γ)∖Γ`, take `Γ₀` finite containing the points of a representation of `λ` of cost `≤ n`; then the integral in (3.1) is positive. The frequencies outside `ℕ₀^d` play no role." It is a clarification.
- **19: correct.**
- **20: correct.** The tail `∏_{k>d}u_k(z_k)` is independent of the first `d` variables and `ess sup |T-c| = 1+|c| ≥ 1` for every `c`. Two steps should be added: (i) the product converges: the partial products are unimodular and `‖f_n-f_m‖₂² = 2-2exp(-∑_{m<k≤n}ε_k) → 0`, so `f ∈ H^∞`; (ii) full range: `u_k(e^{iθ}) = exp(-iε_k cot(θ/2))` and `cot` takes all real values.
 **Add p. 1410, Corollary 4.2:** the same remark for `ℋ^∞`, by the Bohr correspondence.

### Missing
9. **p. 1378, after Theorem 1.1 (major: a false assertion, quoted and not used).** "`P_Λ` defines a bounded linear operator on `L^1(𝕋^d)` if and only if `Λ = ⋃_{k=1}^n Λ_k`" with cosets `Λ_k`. False: for `Λ = ℤ∖{0}`, `P_Λf = f - f̂(0)` has norm `≤ 2`, but `ℤ∖{0}` is not a finite union of cosets. If `K ≥ 1` is a common multiple of the moduli of the progressions in the union, a multiple of `K` that is in one of them implies that `0` is too; so the multiples of `K` are covered only by the finitely many singletons.
 The theorem of Helson, Rudin and Cohen has the coset ring: finite unions, intersections **and complements** of cosets. (I found this before reading rv1, finding 11, which says the same.)
10. p. 1409, line before (`Γ_m`): "contractive project sets" → "projection sets"; "This representations associates" → "This representation associates".
11. p. 1387, "every 1-extension is the same as a linear reflection or a triangular reflection": the points must be allowed to be collinear in the triangular reflection, which is defined on p. 1386 for affinely independent points (also rv1, 15). `nExt_one_eq` is the correct form.

## What was checked
**Truth, junk values.** In this Mathlib `eLpNorm` is `∞` for functions that are not a.e. strongly measurable; in my modules all functions are continuous or in `L^p`, so nothing changes.
- `lemma_2_5`: `d = 0` is false (`0 < ε`), so `hd` is needed; `α = 0` is true. Grid check for `d = 2` and five `α`.
- `shapiro`: `μ` arbitrary, also not σ-finite. Where `f = 0` the integrand is `0` for every `p` (`0 ^ (p-2) * 0`), also for `p = 2` and `p = 1`. `h1` is needed, and only in (⇒): for `p = 1`, `f = 1_B`, `h = s1_B + 1_A` with `A`, `B` disjoint and `0 < |s| m(B) ≤ m(A)`, `f` is orthogonal to `span{h}` but the integral is `s̄ m(B) ≠ 0`.
- `isContractiveHp_of_integral_eq_zero`: true for every `Γ`, also `∅` and `Γ ⊄ ℕ₀^d`. `lemma_3_1`: for `p = 1` and `f = 0` a.e. the integral is `0`.
- `tendsto_integral_div_pow`: true for every real `q`, `d = 0` and `m = 0` included (limit `1`). Numerical check for `q ∈ {-1, 0.3, 1, 1.5, 3, 4, 5}` and eight `m` with up to three variables: agreement. It is `c_M` of p. 1391, with `binom(p/2-1,m_+) + binom(p/2-1,m_+-1) = binom(p/2,m_+)`.
- `theorem_1_3`: `n = 0` (`E_0(Γ) = Γ`, `H²`) and `Γ = ∅` agree on both sides.
- `theorem_1_2`: `p = ∞` satisfies `p ≠ 2n`, so all the cases have the property, as in the paper; `n = 0` in `∀ n, p ≠ 2n` is harmless as `p ≥ 1`. `Γ = ∅` is excluded by `HasDim Γ k`, `k ≥ 1`. The cases (a), (b), (c) are those of the paper, and `k ≤ d` is needed (for `k > d` the property is vacuous).
- `blockSet`: `m` blocks for `m ≥ 1`, disjoint for different `m`, the blocks of p. 1408 counted from `0`. `0 ∉ Γ` is what makes `T_{m,n}f = 0` for large `m`, and it is used in both halves. The series of `blockWeight` converges always.
- `exists_contractive_iff`: brute force for Examples 3.4 (`E_1`, `E_2`) and 3.6 (`n = 2,…,5`): `E_n(Γ_n) = Γ_n` and `E_{n+1}(Γ_n)∖Γ_n = {(0,n+1,1,0)}`.
- `theorem_1_4`: the second part is stronger than "does not extend". `C ≤ 0` is included. `corollary_4_2`: `C` real, negative values harmless.
- `dirichletNorm`: `limUnder` is the limit by `tendsto_besicovitchMean`, `iSup` is over a nonempty set and bounded by `∑|a_n|`; `toReal` is applied to finite norms. `primeIndex` is `α(n)` of p. 1409.

**Faithfulness.** Theorems 1.2, 1.3, 1.4, Lemma 3.1 and Corollary 4.2 are the statements of the paper; `𝕋^∞` is included. Theorem 1.4 states also the "if", which is in the abstract and in the proof. "Densely defined" is in the separate statements `dense_trigPoly`, `dense_trigPoly_top`.

**Interfaces, tested in Lean** with short proofs from the `sorry`ed statements, against the scaffold. They compile for: `theorem_1_2` (c); `theorem_1_2` (b) for `d = k = 3`; the equivalence of `exists_contractive_iff` for any `Γ` with the properties of Examples 3.4 and 3.6; `corollary_4_2` complete, from `theorem_1_4`, `dirichletNorm_eq`, `range_bohrLift`, `ae_eq_of_coeff_eq`; `dense_trigPoly_top` from the new `exists_trigPoly_tendsto`. The other cases of Theorem 1.2 were checked by reading only.

**Library names** that I looked up and exist: `hasSum_zeta_two`, `one_add_cpow_hasFPowerSeriesOnBall_zero`, `Filter.Tendsto.limUnder_eq`, `integral_fintype_prod_eq_pow`, `infinitePi_map_curry`; in `MR2811605`, `norm_dirichletPoly_le_of_re_nonneg` (sup on `Re s ≥ 0` from the line) and `supNorm_le_of_forall_torus` serve for `p = ∞`. That project has coefficients `ℕ → ℂ` and sums over `n ≤ N`, so a translation is needed.
