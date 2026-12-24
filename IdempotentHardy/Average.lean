/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Torus

/-!
# Averages over translations

For a probability measure `ν` on the torus the operator `f ↦ ∫ f(ζ z) dν(ζ)` is a contraction of
`L^p` and multiplies the Fourier coefficients by those of `ν`. This is used for the annihilator of a
subgroup, formula (2.2), and for the Fejér kernels, which give the density of the polynomials in
`H^p`. It follows that contractive projection sets can be tested with polynomials.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞}

/-- The average `∫ f(ζ z) dν(ζ)` of the translates of `f`. -/
@[expose] def average (ν : Measure (ι → Circle)) (f : (ι → Circle) → ℂ) (z : ι → Circle) : ℂ :=
  ∫ ζ, f (ζ * z) ∂ν

/-- Minkowski's inequality for the average. -/
theorem eLpNorm_average_le (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν] (hp : 1 ≤ p)
    {f : (ι → Circle) → ℂ} (hf : AEStronglyMeasurable f (haarT ι)) :
    eLpNorm (average ν f) p (haarT ι) ≤ eLpNorm f p (haarT ι) := sorry

theorem memLp_average (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν] (hp : 1 ≤ p)
    {f : (ι → Circle) → ℂ} (hf : MemLp f p (haarT ι)) : MemLp (average ν f) p (haarT ι) := sorry

/-- The average multiplies the Fourier coefficients of `f` by those of `ν`. -/
theorem coeff_average (ν : Measure (ι → Circle)) [IsProbabilityMeasure ν]
    {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) (α : ι →₀ ℤ) :
    coeff (average ν f) α = (∫ ζ, mono α ζ ∂ν) * coeff f α := sorry

/-- The Fejér kernels: probability measures with finitely many nonzero Fourier coefficients that
converge to `1`. -/
theorem exists_fejer (ι : Type*) [Countable ι] : ∃ ν : ℕ → Measure (ι → Circle),
    (∀ N, IsProbabilityMeasure (ν N)) ∧ (∀ N, {α | ∫ ζ, mono α ζ ∂ν N ≠ 0}.Finite) ∧
    ∀ α, Tendsto (fun N ↦ ∫ ζ, mono α ζ ∂ν N) atTop (𝓝 1) := sorry

/-- The Fejér means of an integrable function: polynomials with frequencies in the spectrum of `f`
whose coefficients converge to those of `f`. If `f` is in `L^p`, their norms are at most `‖f‖_p`,
and they converge to `f` in `L^p` if `p < ∞`. The polynomials do not depend on `p`. -/
theorem exists_trigPoly_tendsto {f : (ι → Circle) → ℂ} (hf : Integrable f (haarT ι)) :
    ∃ c : ℕ → (ι →₀ ℤ) →₀ ℂ, (∀ N α, coeff f α = 0 → c N α = 0) ∧
      (∀ α, Tendsto (fun N ↦ c N α) atTop (𝓝 (coeff f α))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → MemLp f p (haarT ι) →
        (∀ N, eLpNorm (trigPoly (c N)) p (haarT ι) ≤ eLpNorm f p (haarT ι)) ∧
        (p ≠ ∞ → Tendsto (fun N ↦ eLpNorm (f - trigPoly (c N)) p (haarT ι)) atTop (𝓝 0)) := sorry

/-- A multiplier that is bounded on the polynomials with frequencies in `S` extends to the functions
of `L^p` with spectrum in `S`, with the same bound; also for `p = ∞`. -/
theorem exists_multiplier_of_trigPoly (hp : 1 ≤ p) (S : Set (ι →₀ ℤ)) (w : (ι →₀ ℤ) → ℂ) (C : ℝ)
    (h : ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ S →
      eLpNorm (trigPoly (multiplier w c)) p (haarT ι) ≤
        ENNReal.ofReal C * eLpNorm (trigPoly c) p (haarT ι))
    {f : (ι → Circle) → ℂ} (hf : MemLp f p (haarT ι)) (hS : ∀ α ∉ S, coeff f α = 0) :
    ∃ g, MemLp g p (haarT ι) ∧ (∀ α, coeff g α = w α * coeff f α) ∧
      eLpNorm g p (haarT ι) ≤ ENNReal.ofReal C * eLpNorm f p (haarT ι) := sorry

open Classical in
/-- `Λ` is a contractive projection set for `L^p(𝕋^d)` if and only if `P_Λ` is contractive on the
trigonometric polynomials. -/
theorem isContractiveLp_iff_trigPoly (hp : 1 ≤ p) (Λ : Set (ι →₀ ℤ)) :
    IsContractiveLp p Λ ↔ ∀ c : (ι →₀ ℤ) →₀ ℂ,
      eLpNorm (trigPoly (c.filter (· ∈ Λ))) p (haarT ι) ≤ eLpNorm (trigPoly c) p (haarT ι) := sorry

open Classical in
/-- `Γ` is a contractive projection set for `H^p(𝕋^d)` if and only if `P_Γ` is contractive on the
polynomials. -/
theorem isContractiveHp_iff_trigPoly (hp : 1 ≤ p) (Γ : Set (ι →₀ ℤ)) :
    IsContractiveHp p Γ ↔ ∀ c : (ι →₀ ℤ) →₀ ℂ, (c.support : Set (ι →₀ ℤ)) ⊆ cone ι →
      eLpNorm (trigPoly (c.filter (· ∈ Γ))) p (haarT ι) ≤ eLpNorm (trigPoly c) p (haarT ι) := sorry

/-- `Λ` is a contractive projection set for `L^p(𝕋^d)` if and only if there is a linear operator of
norm at most one on `L^p(𝕋^d)` that acts as `P_Λ` on the Fourier coefficients. -/
theorem isContractiveLp_iff_operator [Fact (1 ≤ p)] (Λ : Set (ι →₀ ℤ)) :
    IsContractiveLp p Λ ↔ ∃ T : Lp ℂ p (haarT ι) →L[ℂ] Lp ℂ p (haarT ι), ‖T‖ ≤ 1 ∧
      ∀ f, coeff (T f) = Λ.indicator (coeff f) := sorry

/-- `H^p(𝕋^d)` as a subspace of `L^p(𝕋^d)`. -/
@[expose] def hardySubmodule (ι : Type*) [Countable ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (haarT ι)) where
  carrier := {f | ∀ α ∉ cone ι, coeff f α = 0}
  add_mem' {f g} hf hg α hα := by
    have hi (f : Lp ℂ p (haarT ι)) : Integrable (fun z ↦ f z * conj (mono α z)) (haarT ι) :=
      ((Lp.memLp f).integrable Fact.out).mul_bdd (c := 1)
        (Complex.continuous_conj.comp (continuous_mono α)).aestronglyMeasurable
        (.of_forall fun z ↦ by simp [norm_mono])
    rw [coeff_congr (Lp.coeFn_add f g)]
    simp only [coeff, Pi.add_apply, add_mul]
    rw [integral_add (hi f) (hi g)]
    exact (congrArg₂ _ (hf α hα) (hg α hα)).trans (add_zero 0)
  zero_mem' α _ := by
    rw [coeff_congr (Lp.coeFn_zero ℂ p (haarT ι))]
    simp [coeff]
  smul_mem' c f hf α hα := by
    rw [coeff_congr (Lp.coeFn_smul c f)]
    simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    exact (congrArg _ (hf α hα)).trans (mul_zero c)

/-- `Γ` is a contractive projection set for `H^p(𝕋^d)` if and only if there is a linear operator of
norm at most one on `H^p(𝕋^d)` that acts as `P_Γ` on the Fourier coefficients. -/
theorem isContractiveHp_iff_operator [Fact (1 ≤ p)] (Γ : Set (ι →₀ ℤ)) :
    IsContractiveHp p Γ ↔ ∃ T : hardySubmodule ι p →L[ℂ] hardySubmodule ι p, ‖T‖ ≤ 1 ∧
      ∀ f, coeff (T f : Lp ℂ p (haarT ι)) = Γ.indicator (coeff (f : Lp ℂ p (haarT ι))) := sorry

/-- A contractive projection set for `L^p` restricts to one for `H^p`. -/
theorem IsContractiveLp.inter_cone {Λ : Set (ι →₀ ℤ)} (h : IsContractiveLp p Λ) :
    IsContractiveHp p (Λ ∩ cone ι) := sorry

/-- Every set is a contractive projection set for `L^2`. -/
theorem isContractiveLp_two (Λ : Set (ι →₀ ℤ)) : IsContractiveLp 2 Λ := sorry

/-- Every set is a contractive projection set for `H^2`. -/
theorem isContractiveHp_two (Γ : Set (ι →₀ ℤ)) : IsContractiveHp 2 Γ := sorry

end IdempotentHardy
