/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Sufficiency
public import IdempotentHardy.Nonvanishing
public import IdempotentHardy.Extension

/-!
# Duality: Shapiro's theorem and Lemma 3.1
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

/-- Shapiro's characterization of orthogonality, for a subspace `Y` of `L^p`, `1 ≤ p < ∞`: `f` is
orthogonal to `Y`, that is `‖f‖_p ≤ ‖f + h‖_p` for `h ∈ Y`, if and only if
`∫ |f|^{p-2} f h̄ = 0` for `h ∈ Y`. If `p = 1` it is assumed that `f ≠ 0` a.e. -/
theorem shapiro {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) {f : X → ℂ} (hf : MemLp f p μ) (h1 : p = 1 → ∀ᵐ x ∂μ, f x ≠ 0)
    (Y : Submodule ℂ (X → ℂ)) (hY : ∀ h ∈ Y, MemLp h p μ) :
    (∀ h ∈ Y, eLpNorm f p μ ≤ eLpNorm (f + h) p μ) ↔
      ∀ h ∈ Y, ∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * f x * conj (h x) ∂μ = 0 := sorry

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞}

/-- The part of Lemma 3.1 that uses only polynomials: if (3.1) holds for the polynomials with
frequencies in `Γ`, then `Γ` is a contractive projection set. -/
theorem isContractiveHp_of_integral_eq_zero (hp : 1 ≤ p) (hpt : p ≠ ∞) {Γ : Set (ι →₀ ℤ)}
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ Γ →
      ∀ l ∈ (cosetSpan Γ ∩ cone ι) \ Γ, ∫ z, ((‖trigPoly c z‖ ^ (p.toReal - 2) : ℝ) : ℂ) *
        trigPoly c z * conj (mono l z) ∂haarT ι = 0) : IsContractiveHp p Γ := sorry

/-- **Lemma 3.1.** For `1 ≤ p < ∞`, a subset `Γ` of `ℕ₀^d` is a contractive projection set for
`H^p(𝕋^d)` if and only if `∫ |f|^{p-2} f conj(z^l) = 0` for every `f` in `H^p(𝕋^d)` with frequencies
in `Γ` and every `l` in `(Λ(Γ) ∩ ℕ₀^d) \ Γ`. -/
theorem lemma_3_1 (hp : 1 ≤ p) (hpt : p ≠ ∞) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι) :
    IsContractiveHp p Γ ↔ ∀ f, MemHardy p f → (∀ α ∉ Γ, coeff f α = 0) →
      ∀ l ∈ (cosetSpan Γ ∩ cone ι) \ Γ, ∫ z, ((‖f z‖ ^ (p.toReal - 2) : ℝ) : ℂ) *
        f z * conj (mono l z) ∂haarT ι = 0 := sorry

end IdempotentHardy
