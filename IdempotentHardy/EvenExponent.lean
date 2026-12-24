/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Duality

/-!
# Theorem 1.3: contractive projection sets for `H^{2(n+1)}`
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

public section

namespace IdempotentHardy

private lemma mono_finset_sum {ι κ : Type*} (s : Finset κ) (a : κ → ι →₀ ℤ) (z : ι → Circle) :
    mono (∑ k ∈ s, a k) z = ∏ k ∈ s, mono (a k) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [mono_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, mono_add, ih]

/-- The `n`-th power of a polynomial, expanded over the words of length `n` in its frequencies. -/
private lemma trigPoly_pow {ι : Type*} (c : (ι →₀ ℤ) →₀ ℂ) (n : ℕ) (z : ι → Circle) :
    trigPoly c z ^ n = ∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ c.support,
      (∏ i, c (s i)) * mono (∑ i, s i) z := by
  rw [trigPoly, Finsupp.sum, Finset.sum_pow']
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, mono_finset_sum]

open Classical in
/-- The Fourier coefficient of `|f|^{2n} f` at `l`, for a polynomial `f`. -/
private lemma integral_trigPoly_weight {ι : Type*} [Countable ι] (c : (ι →₀ ℤ) →₀ ℂ) (n : ℕ)
    (l : ι →₀ ℤ) :
    ∫ z, ((‖trigPoly c z‖ ^ (((2 * (n + 1) : ℝ≥0∞)).toReal - 2) : ℝ) : ℂ) * trigPoly c z *
      conj (mono l z) ∂haarT ι =
    ∑ s ∈ Fintype.piFinset fun _ : Fin (n + 1) ↦ c.support,
      ∑ t ∈ Fintype.piFinset fun _ : Fin n ↦ c.support,
        (∏ i, c (s i)) * (∏ i, conj (c (t i))) *
          if ∑ i, s i - ∑ i, t i = l then 1 else 0 := by
  have he : ((2 * (n + 1) : ℝ≥0∞)).toReal - 2 = ((2 * n : ℕ) : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top]
    simp
    ring
  have hexp : ∀ z, ((‖trigPoly c z‖ ^ (((2 * (n + 1) : ℝ≥0∞)).toReal - 2) : ℝ) : ℂ) *
      trigPoly c z * conj (mono l z) =
      ∑ s ∈ Fintype.piFinset fun _ : Fin (n + 1) ↦ c.support,
        ∑ t ∈ Fintype.piFinset fun _ : Fin n ↦ c.support,
          (∏ i, c (s i)) * (∏ i, conj (c (t i))) * mono (∑ i, s i - ∑ i, t i - l) z := by
    intro z
    have h2 : ((‖trigPoly c z‖ ^ (2 * n) : ℝ) : ℂ) * trigPoly c z =
        trigPoly c z ^ (n + 1) * conj (trigPoly c z ^ n) := by
      rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow,
        map_pow, pow_succ]
      ring
    rw [he, Real.rpow_natCast, h2, trigPoly_pow, trigPoly_pow, map_sum, Finset.sum_mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mono_sub, mono_sub, map_mul, map_prod]
    ring
  have hint : ∀ (a : ℂ) (α : ι →₀ ℤ), Integrable (fun z ↦ a * mono α z) (haarT ι) := fun a α ↦
    ((continuous_mono α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul a
  simp only [hexp]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ fun t _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, integral_mono]
  simp only [sub_eq_zero]

/-- **Theorem 1.3.** A subset `Γ` of `ℕ₀^d` is a contractive projection set for `H^{2(n+1)}(𝕋^d)` if
and only if `E_n(Γ) = Γ`. Here `ι` is any countable set of variables. -/
theorem theorem_1_3 {ι : Type*} [Countable ι] (n : ℕ) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι) :
    IsContractiveHp (2 * (n + 1)) Γ ↔ nExt n Γ = Γ := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 2 * (n + 1) :=
    one_le_two.trans (le_mul_of_one_le_right zero_le le_add_self)
  have hpt : (2 * (n + 1) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  constructor
  · intro H
    refine Subset.antisymm (fun l hl ↦ ?_) (subset_nExt hΓ)
    obtain ⟨hcone, s, t, hs, ht, hst⟩ := mem_nExt_iff.1 hl
    by_contra hlΓ
    set Γ₀ := Finset.univ.image s ∪ Finset.univ.image t with hΓ₀
    set c : (ι →₀ ℤ) →₀ ℂ := Finsupp.indicator Γ₀ fun _ _ ↦ 1 with hc
    have hc1 : ∀ α ∈ Γ₀, c α = 1 := fun α hα ↦ Finsupp.indicator_of_mem hα _
    have hsupp : c.support = Γ₀ := by
      ext α
      simp [hc, Finsupp.indicator_apply]
    have hsub : (Γ₀ : Set (ι →₀ ℤ)) ⊆ Γ := by
      rw [hΓ₀, Finset.coe_union, Finset.coe_image, Finset.coe_image]
      exact union_subset (image_subset_iff.2 fun i _ ↦ hs i) (image_subset_iff.2 fun i _ ↦ ht i)
    have hspec : ∀ α ∉ Γ, coeff (trigPoly c) α = 0 := fun α hα ↦ by
      rw [coeff_trigPoly]
      exact Finsupp.notMem_support_iff.1 fun h ↦ hα (hsub (hsupp ▸ h))
    have h0 := (lemma_3_1 hp hpt hΓ).1 H (trigPoly c)
      ⟨(continuous_trigPoly c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
        fun α hα ↦ hspec α fun h ↦ hα (hΓ h)⟩ hspec l ⟨⟨hl.1.1, hcone⟩, hlΓ⟩
    rw [integral_trigPoly_weight, hsupp] at h0
    have hmem : ∀ {m : ℕ} {u : Fin m → ι →₀ ℤ}, u ∈ Fintype.piFinset (fun _ ↦ Γ₀) →
        ∀ i, c (u i) = 1 := fun hu i ↦ hc1 _ (Fintype.mem_piFinset.1 hu i)
    have hcount : ∑ u ∈ Fintype.piFinset fun _ : Fin (n + 1) ↦ Γ₀,
        ∑ v ∈ Fintype.piFinset fun _ : Fin n ↦ Γ₀,
          (if ∑ i, u i - ∑ i, v i = l then 1 else 0 : ℕ) = 0 := by
      rw [← Nat.cast_eq_zero (R := ℂ), ← h0]
      push_cast
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      simp [hmem hu, hmem hv]
    have hsm : s ∈ Fintype.piFinset fun _ : Fin (n + 1) ↦ Γ₀ :=
      Fintype.mem_piFinset.2 fun i ↦
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have htm : t ∈ Fintype.piFinset fun _ : Fin n ↦ Γ₀ :=
      Fintype.mem_piFinset.2 fun i ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h1 := Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 hcount s hsm) t htm
    simp [hst] at h1
  · intro H
    refine isContractiveHp_of_integral_eq_zero hp hpt fun c hc l hl ↦ ?_
    rw [integral_trigPoly_weight]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    rw [ite_eq_right, mul_zero]
    intro h
    refine hl.2 (H ▸ mem_nExt_iff.2 ⟨hl.1.2, s, t, fun i ↦ ?_, fun i ↦ ?_, h.symm⟩)
    · exact hc (Fintype.mem_piFinset.1 hs i)
    · exact hc (Fintype.mem_piFinset.1 ht i)

end IdempotentHardy
