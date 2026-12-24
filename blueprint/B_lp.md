# B. Contractive projections of `L^p` (`Sufficiency`, `Perturbation`, `LpSets`)
## Sufficiency (p. 1382–1383)
- `exists_mem_annihilator_mono_ne_one`: the class of `α` in `ℤ^(ι)/H` is not zero, so there is a character `ψ` of the quotient with values in `ℚ/ℤ` and `ψ(α) ≠ 0` (`CharacterModule.exists_character_apply_ne_zero_of_ne_zero`); compose with `ℚ/ℤ → ℝ/ℤ → Circle` and put `ζ_i = ψ(e_i)`. Then `ζ^β = ψ(β)` for all `β`. The map `AddCircle (1:ℚ) → AddCircle (1:ℝ)` is not in Mathlib: `QuotientAddGroup.map` of `Rat.castAddHom ℝ`, injective because a rational number that is an integer in `ℝ` is an integer; then `AddCircle.toCircle`, `AddCircle.injective_toCircle`.
- `integral_mono_annihilatorMeasure`: `1` if `α ∈ H`; otherwise invariance under the `ζ` of the previous item gives `I = ζ^α I`.
- (2.2) is `coeff_average` with this measure. `IsCoset.isContractiveLp`: translate to a subgroup ((2.1): multiplication by `z^l` is an isometry that shifts the coefficients), then `eLpNorm_average_le`.
- Example 2.1: the sum is a finite sum of translates; the coefficient at `α` is multiplied by `(1/k)∑_j ω^{j(α_0 - r)}`, which is `1` or `0`. Example 2.2: Fubini; the coefficient is multiplied by `∫ w^{∑α_i - m} dw`.
## Perturbation
**Lemma 2.3**, `p = q < ∞`. `|cε z̄ + 1 + ε z|² = 1 + u`, `u = ε(1+c)(z+z̄) + ε²((1+c²) + c(z²+z̄²))`. Real Taylor formula `(1+u)^{q/2} = 1 + (q/2)u + (q/2)(q/2-1)/2 u² + O(u³)` uniformly for `|u| ≤ 1/2`, integrate: `∫(z+z̄) = 0`, `∫(z+z̄)² = 2`, `∫(z²+z̄²) = 0`.
Coefficient of `ε²`: `(q/2)(1+c²) + (q/2)(q/2-1)(1+c)² = q²/4 (c+1-2/q)² + q - 1`. For `c = 2/q - 1` it is `q-1`, for `c = 0` it is `q²/4`, and `q²/4 - (q-1) = (q-2)²/4 > 0`.
`p = ∞`, `c = -1`: `|1 + ε(z - z̄)|² = 1 + 4ε²(Im z)² ≤ 1 + 4ε² < (1+ε)²` for `0 < ε < 2/3`, and `‖1+εz‖_∞ = 1 + ε` (value at `1`, `enorm_le_eLpNorm_top`).
**Lemma 2.4**, `p = q < ∞`. `|1+w|^q = |(1+w)^{q/2}|²` with `w = ε(z₁+z₂) + cε² z₁z₂`, `|w| ≤ (2+|c|)|ε|`. Taylor up to order 5: `(1+w)^{q/2} = ∑_{j≤5} binom(q/2,j) w^j + O(ε⁶)`, uniformly (`one_add_cpow_hasFPowerSeriesOnBall_zero`). Order by powers of `ε` and drop the terms of degree `≥ 6`, which are `O(ε⁶)`: `A = ∑_{m≤5} ε^m P_m(z)`, `P_m` homogeneous of degree `m`; then `|1+w|^q = |A|² + O(ε⁶)`.
Homogeneous functions of different degrees are orthogonal (the invariance of the Haar measure under `(z₁,z₂) ↦ (ζz₁,ζz₂)` gives `I = ζ^{m-n} I`; take `ζ = e^i`), so `P_m ⊥ P_n`:
`∫|A|² = ∑ ε^{2m}‖P_m‖² = 1 + ε²‖P₁‖² + ε⁴‖P₂‖² + O(ε⁶)`, `P₁ = (q/2)(z₁+z₂)`, `P₂ = (q/2)(c+q/2-1)z₁z₂ + binom(q/2,2)(z₁²+z₂²)`.
Both expansions hold for all real `q` (for the first, `q ≠ 0`). Last step in both lemmas, `q < ∞`: `eLpNorm f q = ofReal ((∫‖f‖^q)^{1/q})` is strictly monotone in the integral.
Compare `c = 1 - q/2` with `c = 0`: the difference of the coefficients of `ε⁴` is `(q²/4)(q/2-1)² > 0`.
(2.6): `|1+z₂ + z₁(1-z₂)| ≤ |1+z₂| + |1-z₂| ≤ 2√2` because `|1+z₂|²+|1-z₂|² = 4`; equality at `z₁ = z₂ = i`.
## LpSets (p. 1385–1386)
Use `isContractiveLp_iff_trigPoly`.
- Reflection: if `α ≠ β` and `2β-α ∉ Λ`, take `f = z^β(c_pε w̄ + 1 + εw)`, `w = z^{α-β}`; `P_Λ f = z^β(1+εw)`; norms are those of Lemma 2.3 by `measurePreserving_monoMap` for the family `![α-β]`. Contradiction.
- Sum of independent `α, β`: the same with Lemma 2.4 and `![α, β]`; for `p = ∞` use (2.6). The four frequencies `0, α, β, α+β` are different.
- `theorem_1_1`: translate so that `0 ∈ Λ`. Negatives: reflection through `0`. Sum of `α, β ≠ 0`: if they are dependent, `sα + tβ = 0` with `s, t ≠ 0`, w.l.o.g. coprime, `us + vt = 1`; then `γ = vα - uβ` satisfies `α = tγ`, `β = -sγ`. The set `S = {n ∈ ℤ : nγ ∈ Λ}` contains `0` and is closed under `(x,y) ↦ 2y - x`.
 *Modified Euclidean algorithm:* if `a, b ∈ S` then every `n` that is divisible by all the common divisors of `a` and `b` is in `S`. All the multiples of an element of `S` are in `S`, by successive reflections; so `-S = S`. For `0 ≤ a ≤ b` use induction on `a+b`: if `a = 0` or `a = b`, `n` is a multiple of `b`; otherwise replace `b` by `|2a - b| < b`, which has with `a` no new common divisor. So `a + b ∈ S`.
