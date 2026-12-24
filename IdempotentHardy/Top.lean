/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Average
public import IdempotentHardy.Extension

/-!
# Theorem 1.2 for `p = ∞`

## Implementation notes

In Lemma 2.5 the explicit neighbourhoods of the paper are replaced by a compactness argument.

NOTEBOOK: the paper takes an affinely independent set of points of `Γ` that generates `Λ(Γ)`
(2.10); such a set need not exist (`not_affineIndependent_generates`). The points `γ_j` of the
representation (1.1) of `l` are used here, and no independence is needed: the inequality
`‖g₁‖_∞ ≤ ‖F - ε z^m‖_∞` suffices.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

/-- Lemma 2.5 with a pointwise bound. -/
private theorem exists_bound_lt {d : ℕ} (hd : 0 < d) (α : Fin d →₀ ℤ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ C < 2 * (d : ℝ), ∀ z : Fin d → Circle, ‖(d : ℂ) + ∑ j, (z j : ℂ) - ε * mono α z‖ ≤ C := by
  set F : (Fin d → Circle) → ℂ := fun z ↦ (d : ℂ) + ∑ j, (z j : ℂ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hFc : Continuous F := continuous_const.add
    (continuous_finsetSum _ fun j _ ↦ continuous_subtypeVal.comp (continuous_apply j))
  have hsum : ∀ z : Fin d → Circle, ‖∑ j, (z j : ℂ)‖ ≤ d := fun z ↦
    (norm_sum_le _ _).trans (by simp)
  have hF : ∀ z, ‖F z‖ ≤ 2 * d := fun z ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    linarith [hsum z]
  have hF1 : F 1 = 2 * d := by
    simp [F, two_mul]
  have heq : ∀ z, ‖F z‖ = 2 * d → z = 1 := fun z hz ↦ by
    have h1 : Complex.normSq (F z) = (2 * d) ^ 2 := by rw [Complex.normSq_eq_norm_sq, hz]
    have h2 : Complex.normSq (∑ j, (z j : ℂ)) ≤ (d : ℝ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hsum z) 2
    have h3 : (d : ℝ) ≤ (∑ j, (z j : ℂ)).re := by
      rw [Complex.normSq_add, Complex.normSq_natCast] at h1
      simp only [Complex.mul_re, Complex.natCast_re, Complex.conj_re, Complex.natCast_im,
        zero_mul, sub_zero] at h1
      have : (d : ℝ) * d ≤ d * (∑ j, (z j : ℂ)).re := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hre : ∀ j, (z j : ℂ).re ≤ 1 := fun j ↦
      (Complex.re_le_norm _).trans (Circle.norm_coe _).le
    have h4 : ∑ j, (1 - (z j : ℂ).re) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hre j))
      rw [Finset.sum_sub_distrib, ← Complex.re_sum]
      simpa using h3
    funext j
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2 (hre j)).1 h4 j
      (Finset.mem_univ j)
    have h6 : (z j : ℂ).re = ‖(z j : ℂ)‖ := by
      rw [Circle.norm_coe]
      linarith
    have h7 := Complex.re_eq_norm.1 h6
    refine Circle.ext ?_
    rw [Pi.one_apply, Circle.coe_one]
    refine Complex.ext (by rw [Complex.one_re]; linarith) ?_
    exact (Complex.nonneg_iff.1 h7).2.symm
  set U : Set (Fin d → Circle) := {z | 1 / 2 < (F z * conj (mono α z)).re}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp
    (hFc.mul (Complex.continuous_conj.comp (continuous_mono α))))
  have h1U : (1 : Fin d → Circle) ∈ U := by
    change 1 / 2 < (F 1 * conj (mono α 1)).re
    rw [hF1, mono_apply_one, map_one, mul_one]
    norm_num
    linarith
  obtain ⟨M, hM, hMF⟩ : ∃ M < 2 * (d : ℝ), ∀ z ∈ Uᶜ, ‖F z‖ ≤ M := by
    rcases Uᶜ.eq_empty_or_nonempty with h | h
    · exact ⟨0, by positivity, by simp [h]⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn h hFc.norm.continuousOn
    exact ⟨‖F z₀‖, lt_of_le_of_ne (hF z₀) fun h ↦ hz₀ (heq z₀ h ▸ h1U), fun z hz ↦ hmax hz⟩
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min 1 (2 * d - M) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min one_pos (sub_pos.2 hM)))
  filter_upwards [hε, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε
  have hsq : 4 * (d : ℝ) ^ 2 - ε + ε ^ 2 < (2 * d) ^ 2 := by nlinarith
  refine ⟨max (M + ε) (Real.sqrt (4 * (d : ℝ) ^ 2 - ε + ε ^ 2)),
    max_lt (by linarith) ((Real.sqrt_lt' (by positivity)).2 hsq), fun z ↦ ?_⟩
  have hεm : ‖(ε : ℂ) * mono α z‖ = ε := by
    rw [norm_mul, norm_mono, mul_one, Complex.norm_of_nonneg hε0.le]
  by_cases hz : z ∈ U
  · refine le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)
    have h1 : (F z * conj ((ε : ℂ) * mono α z)).re = ε * (F z * conj (mono α z)).re := by
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
    change ‖F z - ε * mono α z‖ ^ 2 ≤ _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, h1, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hεm]
    have h2 : ‖F z‖ ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hF z) 2
    have h3 : 1 / 2 < (F z * conj (mono α z)).re := hz
    nlinarith
  · refine le_max_of_le_left ((norm_sub_le _ _).trans ?_)
    rw [hεm]
    exact add_le_add (hMF z hz) le_rfl

/-- **Lemma 2.5.** For `d ≥ 1`, `α ∈ ℤ^d` and every small `ε > 0`,
`‖d + ∑ z_j - ε z^α‖_∞ < ‖d + ∑ z_j‖_∞`. -/
theorem lemma_2_5 {d : ℕ} (hd : 0 < d) (α : Fin d →₀ ℤ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin d → Circle ↦ (d : ℂ) + ∑ j, (z j : ℂ) - ε * mono α z) ∞
        (haarT (Fin d)) <
      eLpNorm (fun z : Fin d → Circle ↦ (d : ℂ) + ∑ j, (z j : ℂ)) ∞ (haarT (Fin d)) := by
  filter_upwards [exists_bound_lt hd α] with ε ⟨C, hC, hb⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 1)
  have hFc : Continuous fun z : Fin d → Circle ↦ (d : ℂ) + ∑ j, (z j : ℂ) := continuous_const.add
    (continuous_finsetSum _ fun j _ ↦ continuous_subtypeVal.comp (continuous_apply j))
  calc eLpNorm (fun z : Fin d → Circle ↦ (d : ℂ) + ∑ j, (z j : ℂ) - ε * mono α z) ∞
        (haarT (Fin d))
      ≤ ENNReal.ofReal C := by
        have hm : Continuous fun z : Fin d → Circle ↦
            (d : ℂ) + ∑ j, (z j : ℂ) - ε * mono α z := hFc.sub (continuous_const.mul
          (continuous_mono α))
        refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable (.of_forall hb)).trans ?_
        simp
    _ < ENNReal.ofReal (2 * d) :=
        (ENNReal.ofReal_lt_ofReal_iff (hC0.trans_lt hC)).2 hC
    _ ≤ _ := by
        refine le_of_eq_of_le ?_ (enorm_le_eLpNorm_top hFc 1)
        have h : (d : ℂ) + ∑ j : Fin d, (((1 : Fin d → Circle) j : Circle) : ℂ) =
            ((2 * d : ℝ) : ℂ) := by simp [two_mul]
        rw [h, ← ofReal_norm, Complex.norm_of_nonneg (by positivity)]

/-- The contradiction in the case `p = ∞`: no `l ∉ Γ` of the cone is such that `l - γ` is an
integer combination of differences `g_j - γ` with `γ, g_j ∈ Γ`. -/
private theorem false_of_isContractiveHp_top {ι : Type*} [Countable ι] {Γ : Set (ι →₀ ℤ)}
    (hΓ : Γ ⊆ cone ι) (h : IsContractiveHp ∞ Γ) {l γ : ι →₀ ℤ} (hlc : l ∈ cone ι) (hlΓ : l ∉ Γ)
    (hγ : γ ∈ Γ) {n : ℕ} (hn0 : 0 < n) {g : Fin n → ι →₀ ℤ} (hg : ∀ j, g j ∈ Γ)
    (M : Fin n →₀ ℤ) (hM : (M.sum fun k c ↦ c • (g k - γ)) = l - γ) : False := by
  classical
  set a : Fin n → ι →₀ ℤ := fun j ↦ g j - γ
  obtain ⟨ε, C, hC, hb⟩ := (exists_bound_lt hn0 M).exists
  set c' : (ι →₀ ℤ) →₀ ℂ := Finsupp.single γ (n : ℂ) + ∑ j, Finsupp.single (g j) 1
  set c : (ι →₀ ℤ) →₀ ℂ := c' - Finsupp.single l (ε : ℂ)
  have hc'Γ : ∀ x ∉ Γ, c' x = 0 := fun x hx ↦ by
    have h1 : γ ≠ x := fun h ↦ hx (h ▸ hγ)
    have h2 : ∀ j, g j ≠ x := fun j h ↦ hx (h ▸ hg j)
    simp [c', h1, h2]
  have hfilter : c.filter (· ∈ Γ) = c' := by
    ext x
    rw [Finsupp.filter_apply]
    split_ifs with hx
    · have : l ≠ x := fun h ↦ hlΓ (h ▸ hx)
      simp [c, this]
    · exact (hc'Γ x hx).symm
  have hcone : (c.support : Set (ι →₀ ℤ)) ⊆ cone ι := fun x hx ↦ by
    by_contra hxc
    have h1 : l ≠ x := fun h ↦ hxc (h ▸ hlc)
    exact Finsupp.mem_support_iff.1 hx (by simp [c, h1, hc'Γ x fun h ↦ hxc (hΓ h)])
  have hw : ∀ (z : ι → Circle) (j : Fin n), (monoMap a z j : ℂ) = mono (a j) z := fun z j ↦ by
    have h := mono_monoMap a (Finsupp.single j 1) z
    rwa [mono_single, zpow_one, Finsupp.sum_single_index (zero_smul ℤ (a j)), one_smul] at h
  have hmono : ∀ j z, mono (g j) z = mono γ z * mono (a j) z := fun j z ↦ by
    rw [← mono_add, add_sub_cancel]
  have hc' : ∀ z, trigPoly c' z = mono γ z * ((n : ℂ) + ∑ j, (monoMap a z j : ℂ)) := fun z ↦ by
    have hs : ∀ s : Finset (Fin n), trigPoly (∑ j ∈ s, Finsupp.single (g j) (1 : ℂ)) z =
        ∑ j ∈ s, mono (g j) z := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [trigPoly]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, trigPoly_add, trigPoly_single, one_mul, ih]
    simp only [c', trigPoly_add, trigPoly_single, hs, hmono, hw, mul_add, Finset.mul_sum,
      mul_comm (n : ℂ)]
  have hc : ∀ z, trigPoly c z = mono γ z *
      ((n : ℂ) + ∑ j, (monoMap a z j : ℂ) - ε * mono M (monoMap a z)) := fun z ↦ by
    have h1 : trigPoly c z + trigPoly (Finsupp.single l (ε : ℂ)) z = trigPoly c' z := by
      rw [← trigPoly_add, sub_add_cancel]
    have h2 : mono l z = mono γ z * mono M (monoMap a z) := by
      rw [mono_monoMap, hM, ← mono_add, add_sub_cancel]
    rw [trigPoly_single, hc', h2] at h1
    linear_combination h1
  have hcontr := (isContractiveHp_iff_trigPoly le_top Γ).1 h c hcone
  rw [hfilter] at hcontr
  have hle : eLpNorm (trigPoly c) ∞ (haarT ι) ≤ ENNReal.ofReal C := by
    refine (eLpNorm_le_of_ae_bound (C := C) (continuous_trigPoly c).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)).trans (by simp)
    rw [hc, norm_mul, norm_mono, one_mul]
    exact hb _
  have hge : ENNReal.ofReal (2 * n) ≤ eLpNorm (trigPoly c') ∞ (haarT ι) := by
    refine le_of_eq_of_le ?_ (enorm_le_eLpNorm_top (continuous_trigPoly c') 1)
    have h1 : monoMap a (1 : ι → Circle) = 1 := by
      funext j
      simp [monoMap]
    have h2 : trigPoly c' (1 : ι → Circle) = ((2 * n : ℝ) : ℂ) := by
      rw [hc', h1, mono_apply_one]
      simp [two_mul]
    rw [h2, ← ofReal_norm, Complex.norm_of_nonneg (by positivity)]
  have h2n : (0 : ℝ) < 2 * n := by positivity
  exact absurd ((hge.trans hcontr).trans hle)
    (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff h2n).2 hC))

/-- A contractive projection set for `H^∞(𝕋^d)` is the restriction of a coset. -/
theorem eq_cosetSpan_inter_of_top {ι : Type*} [Countable ι] {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι)
    (h : IsContractiveHp ∞ Γ) : Γ = cosetSpan Γ ∩ cone ι := by
  classical
  refine Subset.antisymm (subset_inter subset_cosetSpan hΓ) fun l ⟨hl, hlc⟩ ↦ ?_
  by_contra hlΓ
  obtain ⟨γ, m, hrep⟩ := mem_cosetSpan_iff.1 hl
  set n := m.support.card
  set e := m.support.equivFin
  set g : Fin n → ι →₀ ℤ := fun j ↦ (e.symm j : ι →₀ ℤ)
  set M : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm fun j ↦ m (g j)
  have hg : ∀ j, g j ∈ Γ := fun j ↦ (hrep.support_subset (e.symm j).property).1
  have hsum : ∀ f : (ι →₀ ℤ) → ι →₀ ℤ, ∑ j, f (g j) = ∑ x ∈ m.support, f x := fun f ↦ by
    rw [← m.support.sum_coe_sort]
    exact e.symm.sum_comp fun x ↦ f x
  have hM : (M.sum fun k c ↦ c • (g k - γ)) = l - γ := by
    rw [Finsupp.sum_fintype _ _ fun k ↦ zero_smul ℤ (g k - γ)]
    refine (hsum fun x ↦ m x • (x - γ)).trans ?_
    conv_rhs => rw [hrep.eq, add_sub_cancel_left]
    rfl
  have hn0 : 0 < n := by
    refine Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 fun h0 ↦ hlΓ ?_)
    have : l = γ := by rw [hrep.eq, Finsupp.support_eq_empty.1 h0, Finsupp.sum_zero_index, add_zero]
    exact this ▸ hrep.base_mem
  exact false_of_isContractiveHp_top hΓ h hlc hlΓ hrep.base_mem hn0 hg M hM

end IdempotentHardy
