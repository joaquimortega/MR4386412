# A. Torus and averages (`Defs`, `Torus`, `Average`)
## Torus
`mono α z = ∏ z_i^{α_i}`; it is the coercion of `monoMap (fun _ : Unit ↦ α) z`, so algebraic identities can be proved in `Circle`. `haarT` is `haarMeasure ⊤` on the compact group `ι → Circle` (`BorelSpace` needs `ι` countable); total mass `haarMeasure_self`.
- `haarT_eq_pi`: both are Haar probability measures (instance `Measure.pi.isHaarMeasure`); uniqueness (`isHaarMeasure_eq_of_isProbabilityMeasure` or `isMulLeftInvariant_eq_smul`).
- `integral_norm_sq_trigPoly` (Parseval): expand the square, `mono_sub`, `integral_mono`.
- `integral_mono`: if `α_i ≠ 0`, take `ζ = Pi.mulSingle i w` with `w = e^{iπ/α_i}`; then `ζ^α = -1` (`mono_mulSingle`), and by invariance `I = -I`, so `I = 0`. The same `w` gives `∫ w^n dw = 0`, `n ≠ 0`, on the circle (`integral_coe_zpow_haarMeasure`).
- `coeff_trigPoly`: linearity and `mono_sub`. `norm_coeff_le`: `|z^α| = 1`.
- `exists_trigPoly_near`: Stone–Weierstrass (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`): the range of `trigPoly` is a star subalgebra (`mono_add`, `mono_neg`) and the `z_i = mono (single i 1)` separate points.
- `eq_haarT_of_integral_mono`: the integrals of trigonometric polynomials agree, hence those of continuous functions by the previous item; `ext_of_forall_integral_eq_of_IsFiniteMeasure`.
- `ae_eq_of_coeff_eq`: for `h = f - g` with zero coefficients, `∫ h · conj q = 0` for every polynomial `q`, hence `∫ h F = 0` for every continuous `F`; so `h = 0` a.e. (the last step is a separate lemma, with `MeasureTheory.ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero`: approximate the indicator of a closed set by the continuous functions `thickenedIndicator` and use dominated convergence).
- `measurePreserving_monoMap`: `ν = (haarT ι).map (monoMap a)` is a probability measure with `∫ mono α dν = ∫ mono (∑ α_k a_k) = 0` for `α ≠ 0`, by independence; apply `eq_haarT_of_integral_mono`.
- `enorm_le_eLpNorm_top`: the Haar measure is positive on nonempty open sets; a continuous function bounded a.e. by `M` is bounded by `M`.
## Average
`average ν f z = ∫ f(ζ z) dν(ζ)`, `ν` a probability measure on the torus. It is Minkowski's inequality of p. 1382 for a general `ν`.
- `eLpNorm_average_le`. Take a strongly measurable `g = f` a.e.; since `(ζ, z) ↦ ζ z` maps `ν ⊗ m` to `m`, for a.e. `z` the averages of `f` and `g` agree. For `p < ∞`: `‖∫ g(ζz) dν‖ ≤ eLpNorm (g(·z)) 1 ν ≤ eLpNorm (g(·z)) p ν` (probability measure), then Tonelli and invariance. For `p = ∞`: `‖g(ζz)‖ ≤ ‖f‖_∞` for a.e. `(ζ, z)`.
- `coeff_average`: Fubini; `∫ f(ζz) conj(z^α) dz = ζ^α f̂(α)`.
- `exists_fejer`. Let `e : ι → ℕ` be injective, `S_N = {i : e i < N}` (finite), `B_N` the finite set of frequencies supported in `S_N` with values in `[0, N]`, `D_N = ∑_{β∈B_N} z^β`, `K_N = |D_N|²/#B_N ≥ 0`, `ν_N = K_N m`. Then `∫ ζ^α dν_N = #{(β,β') ∈ B_N² : β' = β + α}/#B_N`: mass one for `α = 0`, zero outside the finite set `B_N - B_N`,
 and for `N` large (`supp α ⊆ S_N`, `|α_i| ≤ N`) equal to `∏_{i ∈ supp α} (1 - |α_i|/(N+1)) → 1`. (Compare `fejerKer` in `MR4198688/SchwarzConverse/Fejer.lean`, `Fin 2`.) Any other choice with the three properties is fine.
- `exists_trigPoly_tendsto`: `c_N(α) = ν̂_N(α) f̂(α)`; `average ν_N f = trigPoly c_N` a.e. by uniqueness; norm by `eLpNorm_average_le`. Convergence for `p < ∞`: polynomials are dense in `L^p` (continuous functions are, `MemLp.exists_boundedContinuous_eLpNorm_sub_le`, and `exists_trigPoly_near`), and for a polynomial `q`,
 `‖f - A_N f‖ ≤ 2‖f - q‖ + ‖q - A_N q‖`, the last term a finite sum that tends to 0.
- `exists_multiplier_of_trigPoly`. With `α ∈ S` and `c = single α 1`: `|w α| ≤ C⁺ = max C 0` (`C` may be negative; then `ofReal C = 0`, `w = 0` on `S`; use `C⁺` in all the estimates). Let `f_N = A_N f` (frequencies in `S`), `g_N` its image. `p < ∞`: `‖g_N - g_M‖ ≤ C‖f_N - f_M‖`, so `g_N` converges in `L^p`; pass to the limit in the coefficients (`norm_coeff_le`) and the norm. `p = ∞`: `f ∈ L²`; by Parseval `g_N` is Cauchy in `L²`
 (`|w| ≤ C⁺` on `S`, by testing with monomials: `norm_le_of_trigPoly_multiplier`), with limit `g`; a subsequence converges a.e., so `|g| ≤ C‖f‖_∞` a.e. The same `f_N` serves for `L²` and `L^∞`, because in `exists_trigPoly_tendsto` the coefficients do not depend on `p`.
- `isContractive…_iff_trigPoly`: (⇐) previous item with `w = 1_Λ`, `C = 1`, `S = univ` or `cone`. (⇒) `coeff g = coeff (trigPoly (c.filter _))`, so they are equal a.e.
- `isContractive…_iff_operator`: `T f` is the class of the `g` of the definition; it is linear because the coefficients determine the class; `‖T‖ ≤ 1` by `LinearMap.mkContinuous`.
- `isContractiveLp_two`, `isContractiveHp_two`: Parseval for polynomials.
