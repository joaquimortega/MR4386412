/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Average

/-!
# Cosets are contractive projection sets for `L^p`

The first half of Theorem 1.1, formula (2.2), and Examples 2.1 and 2.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

variable {ι : Type*} {p : ℝ≥0∞}

/-- The annihilator `H^⊥ = {z ∈ 𝕋^d : z^α = 1 for every α ∈ H}` of a subgroup `H` of `ℤ^d`. -/
@[expose] def annihilator (H : AddSubgroup (ι →₀ ℤ)) : Subgroup (ι → Circle) where
  carrier := {z | ∀ α ∈ H, mono α z = 1}
  mul_mem' hz hw α hα := by rw [mono_apply_mul, hz α hα, hw α hα, one_mul]
  one_mem' α _ := mono_apply_one α
  inv_mem' {z} hz α hα := by
    have h := mono_apply_mul α z z⁻¹
    rwa [mul_inv_cancel, mono_apply_one, hz α hα, one_mul, eq_comm] at h

theorem isClosed_annihilator (H : AddSubgroup (ι →₀ ℤ)) :
    IsClosed (annihilator H : Set (ι → Circle)) := sorry

instance (H : AddSubgroup (ι →₀ ℤ)) : CompactSpace (annihilator H) := sorry

/-- The annihilator separates the points of `ℤ^d / H`. -/
theorem exists_mem_annihilator_mono_ne_one {H : AddSubgroup (ι →₀ ℤ)} {α : ι →₀ ℤ} (hα : α ∉ H) :
    ∃ ζ ∈ annihilator H, mono α ζ ≠ 1 := sorry

variable [Countable ι]

/-- The normalized Haar measure of the annihilator, as a measure on the torus. -/
@[expose] def annihilatorMeasure (H : AddSubgroup (ι →₀ ℤ)) : Measure (ι → Circle) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (annihilator H))).map Subtype.val

instance (H : AddSubgroup (ι →₀ ℤ)) : IsProbabilityMeasure (annihilatorMeasure H) := sorry

/-- `1_H(α) = ∫_{H^⊥} ζ^α dμ(ζ)`. -/
theorem integral_mono_annihilatorMeasure (H : AddSubgroup (ι →₀ ℤ)) (α : ι →₀ ℤ) :
    ∫ ζ, mono α ζ ∂annihilatorMeasure H = (H : Set (ι →₀ ℤ)).indicator 1 α := sorry

/-- Formula (2.2): `P_H f(z) = ∫_{H^⊥} f(ζ z) dμ(ζ)` for a subgroup `H`. -/
theorem coeff_average_annihilatorMeasure (H : AddSubgroup (ι →₀ ℤ)) {f : (ι → Circle) → ℂ}
    (hf : Integrable f (haarT ι)) :
    coeff (average (annihilatorMeasure H) f) = (H : Set (ι →₀ ℤ)).indicator (coeff f) := sorry

/-- Formula (2.1): translations of `Λ` do not change its being a contractive projection set. -/
theorem isContractiveLp_translate_iff (Λ : Set (ι →₀ ℤ)) (l : ι →₀ ℤ) :
    IsContractiveLp p {α | α + l ∈ Λ} ↔ IsContractiveLp p Λ := sorry

/-- **Theorem 1.1**, sufficiency. -/
theorem IsCoset.isContractiveLp (hp : 1 ≤ p) {Λ : Set (ι →₀ ℤ)} (h : IsCoset Λ) :
    IsContractiveLp p Λ := sorry

/-- Example 2.1: F. Wiener's projection on the arithmetic progression `r + kℤ` is
`(1/k) ∑_{j<k} f(ω^j z) ω^{-jr}` with `ω = e^{2πi/k}`. -/
theorem example_2_1 {f : (Fin 1 → Circle) → ℂ} (hf : Integrable f (haarT (Fin 1))) {k : ℕ}
    (hk : 0 < k) (r : ℤ) :
    coeff (fun z ↦ (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k,
        f (fun i ↦ Circle.exp (2 * Real.pi * j / k) * z i) *
          (Circle.exp (2 * Real.pi * j / k) : ℂ) ^ (-r)) =
      {α | α 0 ≡ r [ZMOD k]}.indicator (coeff f) := sorry

/-- Example 2.2: the projection on the `m`-homogeneous terms is
`∫ f(z_1 w, …, z_d w) w^{-m} dm_1(w)`. -/
theorem example_2_2 {ι : Type*} [Fintype ι] {f : (ι → Circle) → ℂ}
    (hf : Integrable f (haarT ι)) (m : ℤ) :
    coeff (fun z ↦ ∫ w : Circle, f (fun i ↦ z i * w) * (w : ℂ) ^ (-m)
        ∂Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) =
      {α : ι →₀ ℤ | ∑ i, α i = m}.indicator (coeff f) := sorry

end IdempotentHardy
