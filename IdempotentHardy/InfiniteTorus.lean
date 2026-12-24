/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.EvenExponent
public import IdempotentHardy.NotEven
public import IdempotentHardy.Top
public import IdempotentHardy.Examples

/-!
# Theorem 1.4: an operator on `H^p(𝕋^∞)` bounded only for `p = 2, 4, …, 2(n+1)`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public noncomputable section

namespace IdempotentHardy

/-- The frequency of the `j`-th block of `r` variables of `𝕋^∞ = 𝕋^r × 𝕋^r × ⋯`. -/
@[expose] def block (r : ℕ) (j : ℕ) (α : ℕ →₀ ℤ) : Fin r →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ α (r * j + i)

/-- The set of frequencies of the projection `T_{m,n}`: the blocks `m(m-1)/2, …, m(m+1)/2 - 1` of
the frequency are in `Γ`. The blocks are counted from `0`. -/
@[expose] def blockSet {r : ℕ} (Γ : Set (Fin r →₀ ℤ)) (m : ℕ) : Set (ℕ →₀ ℤ) :=
  {α | ∀ j ∈ Finset.Ico (m * (m - 1) / 2) (m * (m + 1) / 2), block r j α ∈ Γ}

open Classical in
/-- The multiplier `∑_{m ≥ 1} m^{-2} 1_{S_m}` of the operator `T_n = ∑_{m ≥ 1} m^{-2} T_{m,n}`. -/
@[expose] def blockWeight {r : ℕ} (Γ : Set (Fin r →₀ ℤ)) (α : ℕ →₀ ℤ) : ℂ :=
  ∑' m : ℕ, if α ∈ blockSet Γ (m + 1) then ((m + 1 : ℂ) ^ 2)⁻¹ else 0

/-- The set `Γ_n` of the proof of Theorem 1.4: Example 3.4 for `n = 1` and Example 3.6 for `n ≥ 2`
is a contractive projection set only for `p = 2, 4, …, 2(n+1)`. -/
theorem exists_contractive_iff {n : ℕ} (hn : 1 ≤ n) : ∃ (r : ℕ) (Γ : Set (Fin r →₀ ℤ)),
    Γ ⊆ cone (Fin r) ∧ 0 ∉ Γ ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → (IsContractiveHp p Γ ↔ ∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k) := sorry

/-- The lower bound in (4.1): if `Γ` is not a contractive projection set for `H^p(𝕋^r)`, there is
`δ > 0` such that the norm of `T_n` is at least `(1 + δ)^m / m²` for every `m ≥ 1`. -/
theorem exists_blockWeight_large {r : ℕ} {Γ : Set (Fin r →₀ ℤ)} (h0 : 0 ∉ Γ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : ¬ IsContractiveHp p Γ) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ c : (ℕ →₀ ℤ) →₀ ℂ, (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ ∧
        0 < eLpNorm (trigPoly c) p (haarT ℕ) ∧
        ENNReal.ofReal ((1 + δ) ^ m / m ^ 2) * eLpNorm (trigPoly c) p (haarT ℕ) ≤
          eLpNorm (trigPoly (multiplier (blockWeight Γ) c)) p (haarT ℕ) := sorry

/-- **Theorem 1.4.** For every `n ≥ 1` there is a linear operator `T_n`, a Fourier multiplier
defined on the polynomials in infinitely many variables, which extends to a bounded operator on
`H^p(𝕋^∞)`, `1 ≤ p ≤ ∞`, if and only if `p = 2, 4, …, 2(n+1)`. In these cases the norm of the
extension is at most `π²/6`; in the others `T_n` is unbounded on the polynomials. -/
theorem theorem_1_4 {n : ℕ} (hn : 1 ≤ n) : ∃ w : (ℕ →₀ ℤ) → ℂ, ∀ p : ℝ≥0∞, 1 ≤ p →
    ((∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k) → ∀ f, MemHardy p f →
      ∃ g, MemHardy p g ∧ (∀ α, coeff g α = w α * coeff f α) ∧
        eLpNorm g p (haarT ℕ) ≤ ENNReal.ofReal (Real.pi ^ 2 / 6) * eLpNorm f p (haarT ℕ)) ∧
    ((¬ ∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k) → ∀ C : ℝ,
      ∃ c : (ℕ →₀ ℤ) →₀ ℂ, (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ ∧
        ENNReal.ofReal C * eLpNorm (trigPoly c) p (haarT ℕ) <
          eLpNorm (trigPoly (multiplier w c)) p (haarT ℕ)) := sorry

/-- The domain of `T_n`, the polynomials, is dense in `H^p(𝕋^∞)` if `p < ∞`. -/
theorem dense_trigPoly {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {f : (ℕ → Circle) → ℂ}
    (hf : MemHardy p f) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ c : (ℕ →₀ ℤ) →₀ ℂ,
      (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ ∧ eLpNorm (f - trigPoly c) p (haarT ℕ) < ε := sorry

/-- If `p = ∞` the polynomials are dense in the following weaker sense: every `f` in `H^∞(𝕋^∞)` is
the limit almost everywhere of polynomials bounded by `‖f‖_∞`. -/
theorem dense_trigPoly_top {f : (ℕ → Circle) → ℂ} (hf : MemHardy ∞ f) :
    ∃ c : ℕ → (ℕ →₀ ℤ) →₀ ℂ, (∀ N, ((c N).support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ) ∧
      (∀ N, eLpNorm (trigPoly (c N)) ∞ (haarT ℕ) ≤ eLpNorm f ∞ (haarT ℕ)) ∧
      ∀ᵐ z ∂haarT ℕ, Tendsto (fun N ↦ trigPoly (c N) z) atTop (𝓝 (f z)) := sorry

end IdempotentHardy
