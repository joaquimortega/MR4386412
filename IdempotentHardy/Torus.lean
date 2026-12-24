/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Defs

/-!
# Fourier analysis on the torus

Monomials, orthogonality, uniqueness of the Fourier coefficients, and the image of the Haar measure
under a family of independent monomials.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

variable {ι κ : Type*}

/-- The map `z ↦ (z^{a_k})_k` between tori given by a family `a` of frequencies. -/
@[expose] def monoMap (a : κ → ι →₀ ℤ) (z : ι → Circle) : κ → Circle :=
  fun k ↦ (a k).prod fun i n ↦ z i ^ n

theorem mono_zero (z : ι → Circle) : mono 0 z = 1 := sorry

theorem mono_add (α β : ι →₀ ℤ) (z : ι → Circle) : mono (α + β) z = mono α z * mono β z := sorry

theorem mono_neg (α : ι →₀ ℤ) (z : ι → Circle) : mono (-α) z = conj (mono α z) := sorry

theorem mono_sub (α β : ι →₀ ℤ) (z : ι → Circle) :
    mono (α - β) z = mono α z * conj (mono β z) := sorry

theorem mono_single (i : ι) (n : ℤ) (z : ι → Circle) :
    mono (Finsupp.single i n) z = (z i : ℂ) ^ n := sorry

theorem mono_apply_mul (α : ι →₀ ℤ) (z w : ι → Circle) :
    mono α (z * w) = mono α z * mono α w := sorry

theorem mono_apply_one (α : ι →₀ ℤ) : mono α (1 : ι → Circle) = 1 := sorry

theorem norm_mono (α : ι →₀ ℤ) (z : ι → Circle) : ‖mono α z‖ = 1 := sorry

theorem continuous_mono (α : ι →₀ ℤ) : Continuous (mono α) := sorry

theorem continuous_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : Continuous (trigPoly c) := sorry

theorem trigPoly_add (c c' : (ι →₀ ℤ) →₀ ℂ) (z : ι → Circle) :
    trigPoly (c + c') z = trigPoly c z + trigPoly c' z := sorry

theorem trigPoly_single (α : ι →₀ ℤ) (a : ℂ) (z : ι → Circle) :
    trigPoly (Finsupp.single α a) z = a * mono α z := sorry

theorem continuous_monoMap (a : κ → ι →₀ ℤ) : Continuous (monoMap a) := sorry

/-- Composition of a monomial with `monoMap`. -/
theorem mono_monoMap (a : κ → ι →₀ ℤ) (α : κ →₀ ℤ) (z : ι → Circle) :
    mono α (monoMap a z) = mono (α.sum fun k n ↦ n • a k) z := sorry

/-- The trigonometric polynomials are uniformly dense in the continuous functions. -/
theorem exists_trigPoly_near {F : (ι → Circle) → ℂ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (ι →₀ ℤ) →₀ ℂ, ∀ z, ‖F z - trigPoly c z‖ < ε := sorry

variable [Countable ι]

instance : IsProbabilityMeasure (haarT ι) := sorry

instance : (haarT ι).IsHaarMeasure := sorry

/-- For finitely many variables the Haar measure of the torus is the product measure. -/
theorem haarT_eq_pi (ι : Type*) [Fintype ι] :
    haarT ι = Measure.pi fun _ ↦
      Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle) := sorry

theorem integral_mono (α : ι →₀ ℤ) [Decidable (α = 0)] :
    ∫ z, mono α z ∂haarT ι = if α = 0 then 1 else 0 := sorry

/-- The Fourier coefficients of a trigonometric polynomial are its coefficients. -/
theorem coeff_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) : coeff (trigPoly c) = c := sorry

/-- Parseval's formula for trigonometric polynomials. -/
theorem integral_norm_sq_trigPoly (c : (ι →₀ ℤ) →₀ ℂ) :
    ∫ z, ‖trigPoly c z‖ ^ 2 ∂haarT ι = ∑ α ∈ c.support, ‖c α‖ ^ 2 := sorry

theorem coeff_congr {f g : (ι → Circle) → ℂ} (h : f =ᵐ[haarT ι] g) : coeff f = coeff g := sorry

theorem coeff_sub {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) : coeff (f - g) = coeff f - coeff g := sorry

theorem norm_coeff_le (f : (ι → Circle) → ℂ) (α : ι →₀ ℤ) :
    ‖coeff f α‖ ≤ ∫ z, ‖f z‖ ∂haarT ι := sorry

/-- A probability measure whose nontrivial Fourier coefficients vanish is the Haar measure. -/
theorem eq_haarT_of_integral_mono {ν : Measure (ι → Circle)} [IsProbabilityMeasure ν]
    (h : ∀ α : ι →₀ ℤ, α ≠ 0 → ∫ z, mono α z ∂ν = 0) : ν = haarT ι := sorry

/-- An integrable function is determined by its Fourier coefficients. -/
theorem ae_eq_of_coeff_eq {f g : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι))
    (hg : Integrable g (haarT ι)) (h : coeff f = coeff g) : f =ᵐ[haarT ι] g := sorry

/-- Independent monomials are independent variables with uniform distribution. -/
theorem measurePreserving_monoMap [Countable κ] {a : κ → ι →₀ ℤ} (ha : LinearIndependent ℤ a) :
    MeasurePreserving (monoMap a) (haarT ι) (haarT κ) := sorry

/-- The essential supremum of a continuous function is a lower bound for its values. -/
theorem enorm_le_eLpNorm_top {F : (ι → Circle) → ℂ} (hF : Continuous F) (z : ι → Circle) :
    ‖F z‖ₑ ≤ eLpNorm F ∞ (haarT ι) := sorry

end IdempotentHardy
