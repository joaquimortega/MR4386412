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

/-! ### The sets `Γ_n` -/

/-- A set with `E_n(Γ) = Γ` and `E_{n+1}(Γ) = Λ(Γ) ∩ ℕ₀^d ≠ Γ` is a contractive projection set
exactly for `p = 2, 4, …, 2(n+1)`. -/
private theorem isContractiveHp_iff_of_nExt {ι : Type*} [Countable ι] {n : ℕ}
    {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι) (h1 : nExt n Γ = Γ)
    (h2 : nExt (n + 1) Γ = cosetSpan Γ ∩ cone ι) (h3 : Γ ≠ cosetSpan Γ ∩ cone ι)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsContractiveHp p Γ ↔ ∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k := by
  constructor
  · intro hc
    by_cases heven : ∀ m : ℕ, p ≠ 2 * m
    · refine absurd ?_ h3
      by_cases ht : p = ∞
      · subst ht
        exact eq_cosetSpan_inter_of_top hΓ hc
      · exact eq_cosetSpan_inter_of_not_even hp ht heven hΓ hc
    push Not at heven
    obtain ⟨m, rfl⟩ := heven
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
      cases m with
      | zero => simp at hp
      | succ m => exact ⟨m, rfl⟩
    refine ⟨m + 1, ?_, rfl⟩
    by_contra hm
    have hm' : n + 1 ≤ m := by
      simp only [Finset.mem_Icc] at hm
      omega
    push_cast at hc
    have h4 := (theorem_1_3 m hΓ).1 hc
    refine h3 (Subset.antisymm (subset_inter subset_cosetSpan hΓ) ?_)
    rw [← h2]
    exact (nExt_mono hm' subset_rfl).trans h4.le
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    push_cast
    exact (theorem_1_3 m hΓ).2 (nExt_eq_self_of_le (by omega) h1)

/-! ### Trigonometric polynomials and multipliers -/

/-- A trigonometric polynomial is linear in its coefficients. -/
private theorem trigPoly_eq_linearCombination {ι : Type*} (c : (ι →₀ ℤ) →₀ ℂ)
    (z : ι → Circle) : trigPoly c z = Finsupp.linearCombination ℂ (fun α ↦ mono α z) c :=
  rfl

/-- The coefficients of `multiplier w c` are those of `c` multiplied by `w`. -/
theorem multiplier_apply {ι : Type*} (w : (ι →₀ ℤ) → ℂ) (c : (ι →₀ ℤ) →₀ ℂ) (α : ι →₀ ℤ) :
    multiplier w c α = w α * c α := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, mul_add, hf, hg]
  | single β a =>
    classical
    simp only [multiplier, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
      Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

/-! ### Products over blocks of variables -/

/-- The variables of `𝕋^∞` in the `j`-th block of `r` variables. -/
private def blockMap (r j : ℕ) (z : ℕ → Circle) : Fin r → Circle := fun i ↦ z (r * j + i)

/-- A frequency of `𝕋^r` placed in the `j`-th block. -/
private def blockEmb (r j : ℕ) (α : Fin r →₀ ℤ) : ℕ →₀ ℤ :=
  α.mapDomain fun i : Fin r ↦ r * j + (i : ℕ)

/-- The variables of different blocks are different. -/
private theorem blockVar_injective (r : ℕ) {m : ℕ} {J : Fin m → ℕ} (hJ : J.Injective) :
    Function.Injective fun x : Fin m × Fin r ↦ r * J x.1 + x.2 := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ h
  have h' : finProdFinEquiv (m := J i + J i' + 1) (n := r) (⟨J i, by omega⟩, a) =
      finProdFinEquiv (⟨J i', by omega⟩, a') := by
    ext
    simp only [finProdFinEquiv_apply_val]
    simp only at h
    omega
  have h'' := finProdFinEquiv.injective h'
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h''
  rw [hJ h''.1, h''.2]

/-- The entries of a frequency placed in the block `j'`, read in the block `j`. -/
private theorem blockEmb_apply {r j j' : ℕ} (α : Fin r →₀ ℤ) (i : Fin r) :
    blockEmb r j' α (r * j + i) = if j' = j then α i else 0 := by
  have hinj := blockVar_injective r (m := 2) (J := ![j, j'])
  split_ifs with h
  · subst j'
    exact Finsupp.mapDomain_apply_of_injective
      (fun a b hab ↦ Fin.ext (Nat.add_left_cancel hab)) α i
  · refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ ↦ h ?_
    have hJ : Function.Injective ![j, j'] := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [h, Ne.symm h]
    have := @hinj hJ (1, a) (0, i) (by simpa using ha)
    simp at this

/-- A monomial placed in the `j`-th block is the monomial in the variables of that block. -/
private theorem mono_blockEmb {r j : ℕ} (α : Fin r →₀ ℤ) (z : ℕ → Circle) :
    mono (blockEmb r j α) z = mono α (blockMap r j z) := by
  rw [mono, blockEmb, Finsupp.prod_mapDomain_index]
  · rfl
  · simp
  · intro i a b
    exact zpow_add₀ (Circle.coe_ne_zero _) a b

/-- The Haar measure of `𝕋^∞` makes the different blocks independent. -/
private theorem measurePreserving_blocks (r : ℕ) {m : ℕ} {J : Fin m → ℕ} (hJ : J.Injective) :
    MeasurePreserving (fun z i ↦ blockMap r (J i) z) (haarT ℕ)
      (Measure.pi fun _ : Fin m ↦ haarT (Fin r)) ∧
    Function.Surjective fun z i ↦ blockMap r (J i) z := by
  let φ : (ℕ → Circle) →* (Fin m → Fin r → Circle) :=
    { toFun := fun z i ↦ blockMap r (J i) z
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hc : Continuous φ :=
    continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_apply (r * J i + k)
  have hs : Function.Surjective φ := by
    intro w
    refine ⟨Function.extend (fun x : Fin m × Fin r ↦ r * J x.1 + x.2) (fun x ↦ w x.1 x.2) 1, ?_⟩
    ext i k : 2
    exact (blockVar_injective r hJ).extend_apply (fun x ↦ w x.1 x.2) 1 (i, k)
  have : ((haarT ℕ).map φ).IsHaarMeasure :=
    Measure.isHaarMeasure_map (haarT ℕ) φ hc hs (by simp)
  have : IsProbabilityMeasure ((haarT ℕ).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  exact ⟨⟨hc.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩, hs⟩

/-- The norm of a product of one function of each of `m` different blocks. -/
private theorem eLpNorm_prod_blocks {r m : ℕ} {J : Fin m → ℕ} (hJ : J.Injective) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {F : (Fin r → Circle) → ℂ} (hF : Continuous F) :
    eLpNorm (fun z ↦ ∏ i, F (blockMap r (J i) z)) p (haarT ℕ) =
      eLpNorm F p (haarT (Fin r)) ^ m := by
  obtain ⟨hmp, hs⟩ := measurePreserving_blocks r hJ
  have hG : Continuous fun w : Fin m → Fin r → Circle ↦ ∏ i, F (w i) :=
    continuous_finsetProd _ fun i _ ↦ hF.comp (continuous_apply i)
  have hcomp : Continuous fun z ↦ ∏ i, F (blockMap r (J i) z) :=
    hG.comp (continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_apply (r * J i + k))
  by_cases ht : p = ∞
  · subst ht
    refine le_antisymm ?_ ?_
    · rw [eLpNorm_exponent_top hcomp.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun z ↦ ?_)
      rw [eNorm_eq_nnNorm, nnNorm_prod, ENNReal.ofNNReal_finsetProd]
      refine (Finset.prod_le_prod fun i _ ↦ enorm_le_eLpNorm_top hF _).trans ?_
      simp
    · obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.norm.continuousOn
      have hle : eLpNorm F ∞ (haarT (Fin r)) ≤ ‖F w₀‖ₑ := by
        rw [eLpNorm_exponent_top hF.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun w ↦ ?_)
        exact eNorm_le_iff_norm_le.2 (hw₀ (mem_univ w))
      obtain ⟨z, hz⟩ := hs fun _ ↦ w₀
      refine (pow_le_pow_left hle m).trans (le_trans (le_of_eq ?_) (enorm_le_eLpNorm_top hcomp z))
      have hz' : ∀ i, blockMap r (J i) z = w₀ := fun i ↦ congrFun hz i
      simp [hz', eNorm_eq_nnNorm]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 ht
  have hint : ∫ z, ‖∏ i, F (blockMap r (J i) z)‖ ^ p.toReal ∂haarT ℕ =
      (∫ w, ‖F w‖ ^ p.toReal ∂haarT (Fin r)) ^ m := by
    have hcont : Continuous fun w : Fin m → Fin r → Circle ↦ ‖∏ i, F (w i)‖ ^ p.toReal :=
      hG.norm.rpow_const fun _ ↦ .inr hq.le
    rw [← integral_map (φ := fun z i ↦ blockMap r (J i) z) hmp.measurable.aemeasurable
        hcont.aestronglyMeasurable, hmp.map_eq]
    simp_rw [norm_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ norm_nonneg _]
    rw [integral_fintype_prod_eq_pow (ι := Fin m) fun w ↦ ‖F w‖ ^ p.toReal, Fintype.card_fin]
  have h0 : 0 ≤ ∫ w, ‖F w‖ ^ p.toReal ∂haarT (Fin r) :=
    integral_nonneg fun _ ↦ by positivity
  rw [(hcomp.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_eq_integral_rpow_norm hp0 ht,
    (hF.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_eq_integral_rpow_norm hp0 ht, hint,
    ← ENNReal.ofReal_pow (by positivity), Real.rpow_pow_comm h0]

/-- The polynomial `∏_i q(z_{block J i})`. -/
private def blockProd {r m : ℕ} (J : Fin m → ℕ) (q : (Fin r →₀ ℤ) →₀ ℂ) : (ℕ →₀ ℤ) →₀ ℂ :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin m ↦ q.support,
    Finsupp.single (∑ i, blockEmb r (J i) (f i)) (∏ i, q (f i))

/-- A multiplier applied to the product of copies of `q`, expanded monomial by monomial. -/
private theorem trigPoly_multiplier_blockProd {r m : ℕ} (J : Fin m → ℕ)
    (q : (Fin r →₀ ℤ) →₀ ℂ) (u : (ℕ →₀ ℤ) → ℂ) (z : ℕ → Circle) :
    trigPoly (multiplier u (blockProd J q)) z =
      ∑ f ∈ Fintype.piFinset fun _ : Fin m ↦ q.support,
        u (∑ i, blockEmb r (J i) (f i)) * ∏ i, q (f i) * mono (f i) (blockMap r (J i) z) := by
  rw [trigPoly_eq_linearCombination, blockProd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hmono : mono (∑ i, blockEmb r (J i) (f i)) z = ∏ i, mono (f i) (blockMap r (J i) z) := by
    simp_rw [← mono_blockEmb]
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simp [mono_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, mono_add, ih]
  simp only [multiplier, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
    Finsupp.smul_single, smul_eq_mul, Finsupp.linearCombination_single]
  rw [hmono, Finset.prod_mul_distrib, mul_assoc]

/-- `blockProd J q` is the product of the copies of `q` in the blocks `J i`. -/
private theorem trigPoly_blockProd {r m : ℕ} (J : Fin m → ℕ) (q : (Fin r →₀ ℤ) →₀ ℂ)
    (z : ℕ → Circle) : trigPoly (blockProd J q) z = ∏ i, trigPoly q (blockMap r (J i) z) := by
  have h1 : multiplier (fun _ ↦ 1) (blockProd J q) = blockProd J q := by
    ext α
    rw [multiplier_apply, one_mul]
  rw [← h1, trigPoly_multiplier_blockProd]
  simp only [one_mul]
  exact (Finset.prod_univ_sum (fun _ : Fin m ↦ q.support)
    fun i α ↦ q α * mono α (blockMap r (J i) z)).symm

/-- If the frequencies of `q` are in the narrow cone, so are those of `blockProd J q`. -/
private theorem support_blockProd_subset {r m : ℕ} (J : Fin m → ℕ) {q : (Fin r →₀ ℤ) →₀ ℂ}
    (hq : (q.support : Set (Fin r →₀ ℤ)) ⊆ cone (Fin r)) :
    ((blockProd J q).support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ := by
  classical
  intro β hβ
  obtain ⟨f, hf, hβf⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hβ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hβf)
  intro x
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hfi : f i ∈ cone (Fin r) := hq (Fintype.mem_piFinset.1 hf i)
  exact Finsupp.mapDomain_nonneg (f := fun k : Fin r ↦ r * J i + k) (g := f i)
    (fun a ↦ hfi a) x

/-! ### The operators `T_n` -/

/-- The block `j` is one of the blocks of `blockSet Γ m`, which are `m` consecutive blocks. -/
private theorem mem_Ico_blocks {m j : ℕ} :
    j ∈ Finset.Ico (m * (m - 1) / 2) (m * (m + 1) / 2) ↔
      ∃ i : Fin m, m * (m - 1) / 2 + i = j := by
  have h : m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
    have h1 : m * (m + 1) = m * (m - 1) + m * 2 := by
      cases m with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [h1, Nat.add_mul_div_right _ _ two_pos]
  rw [Finset.mem_Ico, h]
  constructor
  · intro hj
    exact ⟨⟨j - m * (m - 1) / 2, by omega⟩, by simp only; omega⟩
  · rintro ⟨i, rfl⟩
    omega

/-- The intervals of blocks of `blockSet Γ m` and `blockSet Γ m'` are disjoint if `m ≠ m'`. -/
private theorem blocks_disjoint {m m' j : ℕ}
    (hm : j ∈ Finset.Ico (m * (m - 1) / 2) (m * (m + 1) / 2))
    (hm' : j ∈ Finset.Ico (m' * (m' - 1) / 2) (m' * (m' + 1) / 2)) : m = m' := by
  have key : ∀ a b : ℕ, a < b → a * (a + 1) / 2 ≤ b * (b - 1) / 2 := fun a b hab ↦ by
    refine Nat.div_le_div_right ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Finset.mem_Ico] at hm hm'
  rcases lt_trichotomy m m' with h | h | h
  · have := key _ _ h
    omega
  · exact h
  · have := key _ _ h
    omega

/-- On the frequencies of `∏_{i < m} q(z_{block})`, the blocks being those of `blockSet Γ m`, only
the term `m` of the series of `blockWeight` can be nonzero. -/
private theorem blockWeight_sum_blockEmb {r m : ℕ} {Γ : Set (Fin r →₀ ℤ)} (h0 : 0 ∉ Γ)
    (hm : 1 ≤ m) (f : Fin m → Fin r →₀ ℤ) [Decidable (∀ i, f i ∈ Γ)] :
    blockWeight Γ (∑ i : Fin m, blockEmb r (m * (m - 1) / 2 + i) (f i)) =
      if ∀ i, f i ∈ Γ then ((m : ℂ) ^ 2)⁻¹ else 0 := by
  classical
  set β := ∑ i : Fin m, blockEmb r (m * (m - 1) / 2 + i) (f i) with hβ
  have happ : ∀ j (k : Fin r), block r j β k =
      ∑ i : Fin m, if m * (m - 1) / 2 + i = j then f i k else 0 := fun j k ↦ by
    simp [block, hβ, Finsupp.finsetSum_apply, blockEmb_apply]
  have hin : ∀ i : Fin m, block r (m * (m - 1) / 2 + i) β = f i := fun i ↦ by
    ext k
    rw [happ, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      exact ite_eq_right fun h ↦ hi' (Fin.ext (by omega))
    · simp
  have hmem : β ∈ blockSet Γ m ↔ ∀ i, f i ∈ Γ := by
    constructor
    · intro h i
      rw [← hin i]
      exact h _ (mem_Ico_blocks.2 ⟨i, rfl⟩)
    · intro h j hj
      obtain ⟨i, rfl⟩ := mem_Ico_blocks.1 hj
      rw [hin]
      exact h i
  have hout : ∀ m', 1 ≤ m' → m' ≠ m → β ∉ blockSet Γ m' := by
    intro m' hm'1 hne h
    have hj : m' * (m' - 1) / 2 ∈ Finset.Ico (m' * (m' - 1) / 2) (m' * (m' + 1) / 2) :=
      mem_Ico_blocks.2 ⟨⟨0, hm'1⟩, rfl⟩
    have hz : block r (m' * (m' - 1) / 2) β = 0 := by
      ext k
      rw [happ]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hi ↦ hne ?_
      exact blocks_disjoint hj (mem_Ico_blocks.2 ⟨i, hi⟩)
    exact h0 (hz ▸ h _ hj)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [blockWeight, tsum_eq_single m]
  · simp only [hmem, Nat.cast_add, Nat.cast_one]
  · intro m' hm'
    exact ite_eq_right (hout _ (by omega) (by omega))

/-- `T_n` applied to the product of copies of `q` in the blocks of `blockSet Γ m` is `m^{-2}` times
the product of the copies of `P_Γ q`. -/
private theorem trigPoly_blockWeight_blockProd {r m : ℕ} {Γ : Set (Fin r →₀ ℤ)} (h0 : 0 ∉ Γ)
    (hm : 1 ≤ m) (q : (Fin r →₀ ℤ) →₀ ℂ) [DecidablePred (· ∈ Γ)] (z : ℕ → Circle) :
    trigPoly (multiplier (blockWeight Γ) (blockProd (fun i : Fin m ↦ m * (m - 1) / 2 + i) q)) z =
      ((m : ℂ) ^ 2)⁻¹ *
        ∏ i : Fin m, trigPoly (q.filter (· ∈ Γ)) (blockMap r (m * (m - 1) / 2 + i) z) := by
  classical
  have h1 : ∀ w : Fin r → Circle, trigPoly (q.filter (· ∈ Γ)) w =
      ∑ α ∈ q.support, if α ∈ Γ then q α * mono α w else 0 := fun w ↦ by
    rw [trigPoly, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs with h <;> simp [h]
  simp_rw [h1]
  rw [trigPoly_multiplier_blockProd, Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [blockWeight_sum_blockEmb h0 hm, Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies]
  split_ifs <;> simp

/-- If `0 ∉ Γ`, then `T_n` is a finite sum of the projections on each polynomial. -/
private theorem exists_multiplier_blockWeight_eq_sum {r : ℕ} {Γ : Set (Fin r →₀ ℤ)} (h0 : 0 ∉ Γ)
    (c : (ℕ →₀ ℤ) →₀ ℂ) [∀ m, DecidablePred (· ∈ blockSet Γ m)] :
    ∃ M : ℕ, multiplier (blockWeight Γ) c =
      ∑ m ∈ Finset.range M, ((m + 1 : ℂ) ^ 2)⁻¹ • c.filter (· ∈ blockSet Γ (m + 1)) := by
  classical
  refine ⟨c.support.sup fun α ↦ α.support.sup id + 1, Finsupp.ext fun α ↦ ?_⟩
  rw [multiplier_apply, Finsupp.finsetSum_apply]
  by_cases hc : c α = 0
  · simp [hc, Finsupp.filter_apply]
  have hout : ∀ m ∉ Finset.range (c.support.sup fun α ↦ α.support.sup id + 1),
      α ∉ blockSet Γ (m + 1) := by
    intro m hm h
    have hα : α.support.sup id + 1 ≤ m := by
      rw [Finset.mem_range, not_lt] at hm
      exact (Finset.le_sup (f := fun α : ℕ →₀ ℤ ↦ α.support.sup id + 1)
        (Finsupp.mem_support_iff.2 hc)).trans hm
    have hj : (m + 1) * m / 2 ∈
        Finset.Ico ((m + 1) * (m + 1 - 1) / 2) ((m + 1) * (m + 1 + 1) / 2) :=
      mem_Ico_blocks.2 ⟨⟨0, by omega⟩, rfl⟩
    have hmj : m ≤ (m + 1) * m / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      exact Nat.mul_le_mul_right _ (by omega : 2 ≤ m + 1) |>.trans_eq' (mul_comm _ _)
    have hz : block r ((m + 1) * m / 2) α = 0 := by
      ext k
      simp only [block, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply]
      refine Finsupp.notMem_support_iff.1 fun hk ↦ ?_
      have h1 : r * ((m + 1) * m / 2) + k ≤ α.support.sup id := Finset.le_sup (f := id) hk
      have h2 : (m + 1) * m / 2 ≤ r * ((m + 1) * m / 2) := Nat.le_mul_of_pos_left _ (Fin.pos k)
      omega
    exact h0 (hz ▸ h _ hj)
  rw [blockWeight, tsum_eq_sum (s := Finset.range (c.support.sup fun α ↦ α.support.sup id + 1))
    fun m hm ↦ by simp [hout m hm], Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.filter_apply]
  split_ifs <;> simp

/-- If `E_k(Γ) = Γ`, the same holds for the frequencies of `T_{m,n}`, block by block. -/
private theorem isContractiveHp_blockSet {r k : ℕ} {Γ : Set (Fin r →₀ ℤ)} (hΓ : nExt k Γ = Γ)
    (m : ℕ) : IsContractiveHp (2 * (k + 1)) (blockSet Γ m ∩ cone ℕ) := by
  refine (theorem_1_3 k inter_subset_right).2
    (Subset.antisymm (fun l hl ↦ ?_) (subset_nExt inter_subset_right))
  obtain ⟨hlc, s, t, hs, ht, hl⟩ := mem_nExt_iff.1 hl
  refine ⟨fun j hj ↦ ?_, hlc⟩
  rw [← hΓ, mem_nExt_iff]
  refine ⟨fun i ↦ hlc (r * j + i), fun i ↦ block r j (s i), fun i ↦ block r j (t i),
    fun i ↦ (hs i).1 j hj, fun i ↦ (ht i).1 j hj, ?_⟩
  ext a
  simp [block, hl]

/-- The bound `‖T_n‖ ≤ π²/6` on the polynomials. -/
private theorem eLpNorm_blockWeight_le {r k : ℕ} {Γ : Set (Fin r →₀ ℤ)} (h0 : 0 ∉ Γ)
    (hΓ : nExt k Γ = Γ) (c : (ℕ →₀ ℤ) →₀ ℂ) (hc : (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ) :
    eLpNorm (trigPoly (multiplier (blockWeight Γ) c)) (2 * (k + 1)) (haarT ℕ) ≤
      ENNReal.ofReal (Real.pi ^ 2 / 6) * eLpNorm (trigPoly c) (2 * (k + 1)) (haarT ℕ) := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 2 * (k + 1) := le_mul_of_le_of_one_le one_le_two le_add_self
  obtain ⟨M, hM⟩ := exists_multiplier_blockWeight_eq_sum h0 c
  have hsum : trigPoly (multiplier (blockWeight Γ) c) = ∑ m ∈ Finset.range M,
      ((m + 1 : ℂ) ^ 2)⁻¹ • (trigPoly (c.filter (· ∈ blockSet Γ (m + 1))) :
        (ℕ → Circle) → ℂ) := by
    funext z
    simp only [hM, trigPoly_eq_linearCombination, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply]
  have hproj : ∀ m, eLpNorm (trigPoly (c.filter (· ∈ blockSet Γ m))) (2 * (k + 1)) (haarT ℕ) ≤
      eLpNorm (trigPoly c) (2 * (k + 1)) (haarT ℕ) := by
    intro m
    have := (isContractiveHp_iff_trigPoly hp _).1 (isContractiveHp_blockSet hΓ m) c hc
    convert this using 3
    refine Finsupp.ext fun α ↦ ?_
    by_cases h : c α = 0
    · simp [Finsupp.filter_apply, h]
    · have : α ∈ cone ℕ := hc (Finsupp.mem_support_iff.2 h)
      simp [Finsupp.filter_apply, this]
  have hzeta : ∑ m ∈ Finset.range M, (((m : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have h := sum_le_hasSum (Finset.range (M + 1)) (fun _ _ ↦ by positivity) hasSum_zeta_two
    rw [Finset.sum_range_succ'] at h
    simpa using h
  rw [hsum]
  refine (eLpNorm_sum_le hp).trans ?_
  have hterm : ∀ m ∈ Finset.range M,
      eLpNorm (((m + 1 : ℂ) ^ 2)⁻¹ • (trigPoly (c.filter (· ∈ blockSet Γ (m + 1))) :
        (ℕ → Circle) → ℂ)) (2 * (k + 1)) (haarT ℕ) ≤
      ENNReal.ofReal (((m : ℝ) + 1) ^ 2)⁻¹ * eLpNorm (trigPoly c) (2 * (k + 1)) (haarT ℕ) := by
    intro m _
    rw [eLpNorm_const_smul, ← ofReal_norm]
    have hn : ‖((m + 1 : ℂ) ^ 2)⁻¹‖ = (((m : ℝ) + 1) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow]
      norm_cast
    rw [hn]
    exact mul_le_mul_right (hproj _) _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hzeta) _

/-! ### Theorem 1.4 -/

/-- There is a set `Γ` with `0 ∉ Γ` that is a contractive projection set if and only if
`p = 2, 4, …, 2(n+1)`. It is the set `Γ_n` of the proof of Theorem 1.4: the one of Example 3.4 for
`n = 1` and the one of Example 3.6 for `n ≥ 2`. -/
theorem exists_contractive_iff {n : ℕ} (hn : 1 ≤ n) : ∃ (r : ℕ) (Γ : Set (Fin r →₀ ℤ)),
    Γ ⊆ cone (Fin r) ∧ 0 ∉ Γ ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → (IsContractiveHp p Γ ↔ ∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k) := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · obtain ⟨h34, h1, h2⟩ := example_3_4
    have hsub : setA ⊆ cone (Fin 3) := h1 ▸ nExt_subset_cone
    have h0 : (0 : Fin 3 →₀ ℤ) ∉ setA := by
      simp [setA, vec, DFunLike.ext_iff, Fin.forall_fin_succ]
    refine ⟨3, setA, hsub, h0, fun p hp ↦ isContractiveHp_iff_of_nExt hsub h1 h2 ?_ hp⟩
    intro h
    have : vec ![0, 0, 3] ∈ setA := by
      refine h.symm ▸ ?_
      rw [h34]
      exact Or.inr rfl
    simp [setA, vec, DFunLike.ext_iff, Fin.forall_fin_succ] at this
  · obtain ⟨h36, h1, h2⟩ := example_3_6 hn2
    have hsub : setC n ⊆ cone (Fin 4) := h1 ▸ nExt_subset_cone
    have h0 : (0 : Fin 4 →₀ ℤ) ∉ setC n := by
      simp [setC, vec, DFunLike.ext_iff, Fin.forall_fin_succ, eq_comm (a := (0 : ℤ)),
        show (n : ℤ) + 1 ≠ 0 by omega]
    refine ⟨4, setC n, hsub, h0, fun p hp ↦ isContractiveHp_iff_of_nExt hsub h1 h2 ?_ hp⟩
    intro h
    have : vec ![0, (n : ℤ) + 1, 1, 0] ∈ setC n := by
      refine h.symm ▸ ?_
      rw [h36]
      exact Or.inr rfl
    simp [setC, vec, DFunLike.ext_iff, Fin.forall_fin_succ,
      show (n : ℤ) + 1 ≠ 0 by omega, show (0 : ℤ) ≠ n by omega] at this

/-- The lower bound at the end of the proof of Theorem 1.4 (it contains the inequality `≥` of
(4.1)): if `Γ` is not a contractive projection set for `H^p(𝕋^r)`, there is
`δ > 0` such that the norm of `T_n` is at least `(1 + δ)^m / m²` for every `m ≥ 1`. -/
theorem exists_blockWeight_large {r : ℕ} {Γ : Set (Fin r →₀ ℤ)} (h0 : 0 ∉ Γ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : ¬ IsContractiveHp p Γ) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ c : (ℕ →₀ ℤ) →₀ ℂ, (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ ∧
        0 < eLpNorm (trigPoly c) p (haarT ℕ) ∧
        ENNReal.ofReal ((1 + δ) ^ m / m ^ 2) * eLpNorm (trigPoly c) p (haarT ℕ) ≤
          eLpNorm (trigPoly (multiplier (blockWeight Γ) c)) p (haarT ℕ) := by
  classical
  rw [isContractiveHp_iff_trigPoly hp] at h
  push Not at h
  obtain ⟨q, hq, hlt⟩ := h
  have hfin : ∀ q : (Fin r →₀ ℤ) →₀ ℂ, eLpNorm (trigPoly q) p (haarT (Fin r)) ≠ ∞ := fun q ↦
    ((continuous_trigPoly q).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  set a := eLpNorm (trigPoly q) p (haarT (Fin r))
  set b := eLpNorm (trigPoly (q.filter (· ∈ Γ))) p (haarT (Fin r)) with hb
  have ha0 : a ≠ 0 := by
    intro h
    have hq0 : trigPoly q =ᵐ[haarT (Fin r)] 0 :=
      (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').1 h
    have : q = 0 := by
      ext α
      rw [← congrFun (coeff_trigPoly (ι := Fin r) q) α, coeff_congr hq0]
      simp [coeff]
    have hb0 : b = 0 := by
      rw [hb, this, Finsupp.filter_zero,
        show (trigPoly 0 : (Fin r → Circle) → ℂ) = 0 from funext fun _ ↦ by simp [trigPoly],
        eLpNorm_zero]
    simp [hb0] at hlt
  have hA : 0 < a.toReal := ENNReal.toReal_pos ha0 (hfin q)
  have hAB : a.toReal < b.toReal := ENNReal.toReal_strict_mono (hfin _) hlt
  refine ⟨b.toReal / a.toReal - 1, by rwa [sub_pos, one_lt_div hA], fun m hm ↦ ?_⟩
  set J : Fin m → ℕ := fun i ↦ m * (m - 1) / 2 + i with hJdef
  have hJ : J.Injective := fun i i' h ↦ Fin.ext (by simpa [hJdef] using h)
  have h1 : eLpNorm (trigPoly (blockProd J q)) p (haarT ℕ) = a ^ m := by
    rw [funext (trigPoly_blockProd J q), eLpNorm_prod_blocks hJ hp (continuous_trigPoly q)]
  have h2 : eLpNorm (trigPoly (multiplier (blockWeight Γ) (blockProd J q))) p (haarT ℕ) =
      ENNReal.ofReal ((m : ℝ) ^ 2)⁻¹ * b ^ m := by
    have : trigPoly (multiplier (blockWeight Γ) (blockProd J q)) = ((m : ℂ) ^ 2)⁻¹ •
        fun z ↦ ∏ i, trigPoly (q.filter (· ∈ Γ)) (blockMap r (J i) z) :=
      funext (trigPoly_blockWeight_blockProd h0 hm q)
    rw [this, eLpNorm_const_smul, eLpNorm_prod_blocks hJ hp (continuous_trigPoly _), ← ofReal_norm,
      norm_inv, norm_pow, Complex.norm_natCast]
  refine ⟨blockProd J q, support_blockProd_subset J hq, ?_, le_of_eq ?_⟩
  · rw [h1]
    exact pos_iff_ne_zero.2 (pow_ne_zero _ ha0)
  · have ea : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal (hfin q)).symm
    have eb : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal (hfin _)).symm
    rw [h1, h2, add_sub_cancel]
    generalize a.toReal = A at ea hA ⊢
    have hB : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    generalize b.toReal = B at eb hB ⊢
    rw [ea, eb, ← ENNReal.ofReal_pow hA.le, ← ENNReal.ofReal_pow hB,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp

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
          eLpNorm (trigPoly (multiplier w c)) p (haarT ℕ)) := by
  obtain ⟨r, Γ, hΓ, h0, hiff⟩ := exists_contractive_iff hn
  refine ⟨blockWeight Γ, fun p hp ↦ ⟨fun hk f hf ↦ ?_, fun hk C ↦ ?_⟩⟩
  · have hc := (hiff p hp).2 hk
    obtain ⟨k, hk, rfl⟩ := hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩
    push_cast at hc hp hf ⊢
    obtain ⟨g, hg, hcoeff, hnorm⟩ := exists_multiplier_of_trigPoly hp (cone ℕ) (blockWeight Γ) _
      (eLpNorm_blockWeight_le h0 ((theorem_1_3 k hΓ).1 hc)) hf.memLp hf.coeff_eq_zero
    exact ⟨g, ⟨hg, fun α hα ↦ by rw [hcoeff, hf.coeff_eq_zero α hα, mul_zero]⟩, hcoeff, hnorm⟩
  · obtain ⟨δ, hδ, h⟩ := exists_blockWeight_large h0 hp (mt (hiff p hp).1 hk)
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (lt_add_of_pos_right 1 hδ)
    obtain ⟨m, hm, hm1⟩ := ((hlim.eventually_lt_const
      (show (0 : ℝ) < (max C 1)⁻¹ by positivity)).and (eventually_ge_atTop 1)).exists
    obtain ⟨c, hc, hpos, hle⟩ := h m hm1
    refine ⟨c, hc, lt_of_lt_of_le ?_ hle⟩
    have hfin : eLpNorm (trigPoly c) p (haarT ℕ) ≠ ∞ :=
      ((continuous_trigPoly c).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    have hC : C < (1 + δ) ^ m / m ^ 2 := by
      refine (le_max_left C 1).trans_lt ?_
      have := (inv_lt_inv₀ (by positivity) (by positivity)).2 hm
      rwa [inv_inv, inv_div] at this
    exact ENNReal.mul_lt_mul_left hpos.ne' hfin
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hC)

/-- The domain of `T_n`, the polynomials, is dense in `H^p(𝕋^∞)` if `p < ∞`. -/
theorem dense_trigPoly {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {f : (ℕ → Circle) → ℂ}
    (hf : MemHardy p f) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ c : (ℕ →₀ ℤ) →₀ ℂ,
      (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ ∧ eLpNorm (f - trigPoly c) p (haarT ℕ) < ε := by
  obtain ⟨c, hsupp, -, h⟩ := exists_trigPoly_tendsto (hf.memLp.integrable hp)
  obtain ⟨N, hN⟩ := (((h p hp hf.memLp).2 hpt).eventually_lt_const hε).exists
  refine ⟨c N, fun α hα ↦ ?_, hN⟩
  by_contra h0
  exact Finsupp.mem_support_iff.1 hα (hsupp _ _ (hf.coeff_eq_zero α h0))

/-- If `p = ∞` the polynomials are dense in the following weaker sense: every `f` in `H^∞(𝕋^∞)` is
the limit almost everywhere of polynomials bounded by `‖f‖_∞`. -/
theorem dense_trigPoly_top {f : (ℕ → Circle) → ℂ} (hf : MemHardy ∞ f) :
    ∃ c : ℕ → (ℕ →₀ ℤ) →₀ ℂ, (∀ N, ((c N).support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ) ∧
      (∀ N, eLpNorm (trigPoly (c N)) ∞ (haarT ℕ) ≤ eLpNorm f ∞ (haarT ℕ)) ∧
      ∀ᵐ z ∂haarT ℕ, Tendsto (fun N ↦ trigPoly (c N) z) atTop (𝓝 (f z)) := by
  obtain ⟨c, hsupp, -, h⟩ := exists_trigPoly_tendsto (hf.memLp.integrable le_top)
  have hbound := (h ∞ le_top hf.memLp).1
  have h1 := (h 1 le_rfl (hf.memLp.mono_exponent le_top)).2 ENNReal.one_ne_top
  have hmeas : TendstoInMeasure (haarT ℕ) (fun N ↦ trigPoly (c N)) atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      ?_
    simpa only [eLpNorm_sub_comm f] using h1
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨c ∘ ns, fun N α hα ↦ ?_, fun N ↦ hbound _, hns⟩
  by_contra h0
  exact Finsupp.mem_support_iff.1 hα (hsupp _ _ (hf.coeff_eq_zero α h0))

end IdempotentHardy
