# Referee rv1: torus, averages, Theorem 1.1, zeros of `H^1`

Scope: `Defs`, `Torus`, `Average`, `Sufficiency`, `Perturbation`, `LpSets`, `Nonvanishing`; `blueprint/A_torus.md`, `B_lp.md`, section "Nonvanishing" of `C_duality.md`; pages 1377–1386 of the PDF (read as page images, because the text layer drops `≠`, `∪` and conjugations).

**No false statement, no blocker.** One hypothesis is superfluous in a frozen statement and should go before the freeze (finding 1); one assertion of the paper is false and is missing in the notebook (finding 11).

## Verdicts
| Module | Verdict |
|---|---|
| `Defs` | accept (minor 7) |
| `Torus` | accept after minor 2, 3, 4 |
| `Average` | accept after minor 5, 6 |
| `Sufficiency` | accept (minor 8, 9) |
| `Perturbation` | accept after major 1 |
| `LpSets` | accept |
| `Nonvanishing` | accept (minor 10) |
| `A_torus.md`, `B_lp.md`, `C_duality.md` (Nonvanishing) | proofs correct and complete up to the details below |
| `NOTEBOOK.md` 5–8 | correct; 11–14 are missing |

## Findings on statements and documents
1. **`integral_norm_rpow_plane`, `integral_norm_rpow_line` (major: superfluous hypothesis in a statement to be frozen).** `hq : 1 ≤ q` is not used by the written proof of the plane expansion: `|1+w|^q = |(1+w)^{q/2}|²` holds for every real `q` if `|w| < 1`, and the coefficients are polynomials in `q`. Numerically the remainder divided by `ε⁶` stays bounded for `q = -3, -1, 0, 1/2` too. The proof would leave an unused variable, which the project does not allow to silence.
 The line expansion needs only `q ≠ 0` (for `q = 0` it is false, since `2 / 0 = 0` gives the coefficient `-1`).
 *Fix:* `theorem integral_norm_rpow_plane (q c : ℝ) : …`; `theorem integral_norm_rpow_line {q : ℝ} (hq : q ≠ 0) (c : ℝ) : …`. (Keeping `1 ≤ q` in the second one is also acceptable: there it is used, to get `q ≠ 0`.)
2. **`norm_coeff_le` (minor: unused hypothesis).** `hf : Integrable f` is not needed: `norm_integral_le_integral_norm` has no hypothesis. Checked in Lean: `refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_); simp [norm_mono]`. *Fix:* delete `hf`, make `f` explicit or implicit as preferred.
3. **`exists_trigPoly_near` (minor: unused instance).** The statement does not mention `haarT`, but the section variable `[Countable ι]` is included (seen with `#check`). Stone–Weierstrass on the compact space `ι → Circle` does not need it. *Fix:* move the theorem above `variable [Countable ι]`.
4. **Parseval is missing in `Torus` (minor: interface).** It is used in `exists_multiplier_of_trigPoly` for `p = ∞`, in `isContractiveHp_two` and, in one variable, in Lemma 2.4, but no public statement gives it. *Fix:* add
 `theorem integral_norm_sq_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : ∫ z, ‖trigPoly c z‖ ^ 2 ∂haarT ι = c.sum fun _ a ↦ ‖a‖ ^ 2` and a line in `A_torus.md` (expand the square, `mono_sub`, `integral_mono`).
5. **`exists_trigPoly_tendsto` (minor: too weak for its use).** The document says itself that for `p = ∞` the same `c_N` is needed in `L²` and `L^∞`, and proposes a private second version. Better one statement with `c` independent of `p`:
 `theorem exists_trigPoly_tendsto {f} (hf : Integrable f (haarT ι)) : ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ N α, coeff f α = 0 → c N α = 0) ∧ (∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α))) ∧ (∀ p, 1 ≤ p → ∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧ ∀ p, 1 ≤ p → p ≠ ∞ → MemLp f p (haarT ι) → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)`.
 It is true with the written proof (`c_N(α) = ν̂_N(α) f̂(α)`). The uses for a fixed `p` follow at once.
6. **`exists_multiplier_of_trigPoly` (minor: document).** `C : ℝ` may be negative; then `ENNReal.ofReal C = 0` and the bound `|w α| ≤ C` of the document is false. The statement remains true (`w = 0` on `S`, `g = 0`). *Fix:* either `C : ℝ≥0` in the statement, or in the document `|w α| ≤ max C 0` and the same constant in the Cauchy estimates.
7. **`negIndex` (minor: faithfulness).** The paper (p. 1403) defines `ind(U)` for a set `U` of `d` vectors in `ℤ^d`; Lean has only two vectors. This is enough for Lemma 3.10 (`d = 2`), the only place where it is used, since the proof of Lemma 3.11 was replaced. *Fix:* say it in the docstring ("the paper's `ind(U)` for `U = {u, v}`, the case `d = 2`; for `d = 3` it is not needed, see NOTEBOOK C.2").
8. **`L²` (minor: a remark of the paper is missing).** On p. 1378: "every non-empty subset of `ℤ^d` is trivially a contractive projection set for `L²(𝕋^d)`". Only the `H²` version is stated. *Fix:* add `theorem isContractiveLp_two (Λ : Set (ι →₀ ℤ)) : IsContractiveLp 2 Λ` before `isContractiveHp_two`, which follows from it in four lines (checked in Lean). The proof is the same, with `S = univ`.
9. **Examples 2.1, 2.2 (minor: coverage).** The formulas are right, also for `k = 1`, every `r ∈ ℤ`, and an empty set of variables. Not formalized and not listed in `README.md`: `(kℤ)^⊥ = {ω^j}` and `Λ₀^⊥ = {(w,…,w)}` with their Haar measures, and the remark that the examples give all the contractive projection sets for `L^p(𝕋)`.
 *Fix:* add them to "Not formalized", or state the easy one: `IsCoset Λ ↔ ∃ (r k : ℤ), Λ = {α : Fin 1 →₀ ℤ | α 0 ≡ r [ZMOD k]}` (`k = 0` gives the singletons).
10. **Details of the written proofs (minor).**
 - `A_torus.md`, `ae_eq_of_coeff_eq`: `ae_eq_zero_of_forall_integral_contDiff_smul_eq_zero` does not exist in Mathlib under this name; it is mentioned only to be discarded, so delete it. `MeasureTheory.ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero` exists and fits: approximate the indicator of a closed set by continuous functions (`thickenedIndicator`) and use dominated convergence.
 - `B_lp.md`, `exists_mem_annihilator_mono_ne_one`: `CharacterModule` has values in `AddCircle (1 : ℚ)` and I found no ready map to `AddCircle (1 : ℝ)`. Say how to build it: `QuotientAddGroup.map` of `Rat.castAddHom ℝ`, injective because a rational number that is an integer in `ℝ` is an integer; then `AddCircle.toCircle`, `AddCircle.injective_toCircle one_ne_zero`.
 - `B_lp.md`, Lemmas 2.3 and 2.4, `q < ∞`: add the last step, `eLpNorm f q = ofReal ((∫‖f‖^q)^{1/q})`, strictly monotone in the integral, and the difference of the two expansions is `(q-2)²/4 ε² + O(ε³)`, respectively `(q²/4)(q/2-1)² ε⁴ + O(ε⁶)`.
 - `C_duality.md`, circle: the file `CircleUniqueness.lean` is announced but it is not in the table of `blueprint/README.md`. The Tau Ceti modules that `Vanishing.lean` imports are all compiled in the store, so the copy is feasible.
 - The deviation from the paper in `Nonvanishing` (invariance of the zero set instead of `log|f| ∈ L^1`) has its reason in the document. Accepted.

## Errata: items 5–8 of the notebook
- 5: correct ("For Λ a non-empty subset", p. 1377; the statement on p. 1378 says "A subset").
- 6: correct: `Λ = ℤ` is neither a progression with `k > 1` nor a singleton.
- 7: correct. One can add that `p = ∞` was covered on p. 1383–1384 by Riesz–Thorin, and that the direct proof uses Lemma 2.3 (`p = ∞` included) for dependent and (2.6) for independent elements.
- 8: correct; `ℕ₀³` on p. 1386 checked in the image.

### Missing
11. **p. 1378, after Theorem 1.1 (major: false assertion, quoted and not used).** "`P_Λ` defines a bounded linear operator on `L^1(𝕋^d)` if and only if `Λ = ⋃_{k=1}^n Λ_k`, where `Λ_1, …, Λ_n` are cosets" is false. `Λ = ℤ∖{0}`: `P_Λf = f - f̂(0)` is bounded, with norm `≤ 2`, but `ℤ∖{0}` is not a finite union of cosets: with `K` a common multiple of the moduli of the infinite progressions, their union is `K`-periodic and does not contain `0`, so it contains no point of `Kℤ`, and finitely many singletons do not cover `Kℤ∖{0}`.
 The theorem of Helson, Rudin and Cohen has the *coset ring*: `Λ` is obtained from finitely many cosets by unions, intersections **and complements**. Add it to the notebook and correct it in `fixed/`. (Finite unions do give bounded operators.)
12. p. 1383: "Douglas proved that any projection in `L^1` that fixes the constants is in fact a conditional expectation": "any *contractive* projection". `P_{0,1}f = f̂(0) + f̂(1)z` is a bounded projection of `L^1(𝕋)` that fixes the constants and is not a conditional expectation (it does not preserve real functions).
13. p. 1382, last display: Minkowski's inequality gives the factor `μ(Λ^⊥)`, not `μ(Λ^⊥)^{1/p}`. Harmless, as `μ(Λ^⊥) = 1`; `μ` must be called the *normalized* Haar measure.
14. p. 1377, 1378: "densely defined on `L^p(𝕋^d)`" and "extends to a contraction" are not literally right for `p = ∞`, where the polynomials are not dense, already for `d = 1`. The meaning is that the multiplier `f̂ ↦ 1_Λ f̂` maps `L^∞` to `L^∞` with norm `≤ 1`; `isContractiveLp_iff_trigPoly` shows that this is the same as contractivity on the polynomials. Item 20 says it only for `𝕋^∞`; a sentence there is enough.
15. Outside my pages, for the referee of p. 1387: "every 1-extension is the same as a linear reflection or a triangular reflection", but on p. 1386 triangular reflections are defined for affinely independent points. For `Γ = {0,1,4}`, `3 = 0 + 4 - 1 ∈ E_1(Γ)` is neither (the linear reflections are `-4, -2, -1, 2, 7, 8`). It has to be reached by iterating linear reflections, as in the Euclidean algorithm of p. 1386. A clarification, not an error of a theorem.

## What was checked
**`Defs`.** `cosetSpan` (`affineSpan ℤ`) is `γ + ⟨Γ-Γ⟩`, empty for `Γ = ∅`; `HasDim` uses the real span, as the paper. `IsRep` lets the base point vary, as "all possible representations". `extDist` is `sInf ∅ = 0` outside `Λ(Γ)`, harmless because `nExt` asks `l ∈ cosetSpan Γ`. `nCompletion` starts at `k = 1`. `ContractiveRestrictionProperty` would be suspicious for `k = 0` (`Γ = ∅`), but Theorem 1.2 has `1 ≤ k`.
 `dirichletNorm`, `besicovitchMean`, `primeIndex` agree with p. 1409. For `p < 1` the coefficients of non-integrable functions are the junk value `0`; every theorem that needs `1 ≤ p` has it.

**Statements without `1 ≤ p`.** `isContractiveLp_translate_iff` holds for all `p`, because the integrands of the coefficients agree pointwise. `IsContractiveLp.inter_cone` holds for all `p` (proved in Lean).

**`Torus`, `Average`.** Checked for `ι` empty (one point, only the frequency `0`), finite and infinite, and `κ` empty in `measurePreserving_monoMap`. `coeff_sub` and `coeff_average` do need integrability. `eLpNorm_average_le` is right for singular `ν` and for `‖f‖_p = ∞`: the exceptional set for `ζ ↦ f(ζz)` is null for almost every `z` by Fubini. The count for the Fejér kernel, `∏(1 - |α_i|/(N+1))`, is right.
 The subtraction in the integrals of `Perturbation` parses as `(∫ …) - (…)` (checked by `rfl`).

**`Perturbation`.** Both expansions derived by hand and compared with quadrature (`q` between `1` and `4.7`, several `c`): the remainders are `O(ε³)` and `O(ε⁶)`. At `p = ∞` the junk value `2 / toReal ∞ = 0` gives the right `c_∞ = -1`; in `lemma_2_4` the hypothesis `p ≠ ∞` is necessary (`toReal ∞ = 0` gives `c = 1` and `(1+ε)² > 1+2ε`). (2.6) follows from `lemma_2_4_top` (proved in Lean).

**`LpSets`.** `hΛ : Λ.Nonempty` is necessary (`∅` is contractive for every `p`, proved in Lean, and is not a coset). In the reflection lemma `α = β` is trivial, and in the lemma of the sum the four frequencies are different. The modified Euclidean algorithm was run for all `|a|, |b| ≤ 40` and ends in `gcd(a, b)`; it is the argument of the paper.

**`Nonvanishing`.** The coefficients of `h_n` and of `1_E` were recomputed; the signs are right, and `f̂(β) = 0` for `β_i = -(n+1)` is exactly the hypothesis `β ∉ ℕ₀^d`. It includes `ι` infinite.
