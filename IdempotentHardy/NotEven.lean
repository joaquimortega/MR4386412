/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Duality

/-!
# Theorem 1.2 if `p < ∞` is not an even integer

## Implementation notes

NOTEBOOK: the paper (p. 1390–1391) uses one parameter `ε` and an affinely independent subset of `Γ`
that generates `Λ(Γ)`. Such a set need not exist. Here the frequencies `γ_j - γ₀` get independent
coefficients `ε ζ_j`, and Fubini's theorem replaces the independence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

open Finset in
private lemma choose_eq_prod {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    Ring.choose a n = (n.factorial : K)⁻¹ * ∏ j ∈ range n, (a - j) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ← descPochhammer_eval_eq_ascPochhammer,
    descPochhammer_eval_eq_prod_range]

private lemma choose_ofReal (a : ℝ) (n : ℕ) :
    Ring.choose (a : ℂ) n = ((Ring.choose a n : ℝ) : ℂ) := by
  rw [choose_eq_prod, choose_eq_prod]
  push_cast
  rfl

private lemma choose_ne_zero_of_ne_natCast {a : ℝ} (ha : ∀ n : ℕ, a ≠ n) (k : ℕ) :
    Ring.choose a k ≠ 0 := by
  rw [choose_eq_prod]
  refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero))
    (Finset.prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 (ha j))

/-- `|u|^{q-2} u = u^{q/2} conj(u^{q/2-1})`. -/
private lemma norm_rpow_mul_eq_cpow (q : ℝ) {u : ℂ} (hu : u ≠ 0) :
    ((‖u‖ ^ (q - 2) : ℝ) : ℂ) * u =
      u ^ ((q / 2 : ℝ) : ℂ) * conj (u ^ ((q / 2 - 1 : ℝ) : ℂ)) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 : ((‖u‖ ^ (q - 2) : ℝ) : ℂ) = Complex.exp (((Complex.log u).re * (q - 2) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hn, Complex.ofReal_exp, Complex.log_re]
  conv_lhs => arg 2; rw [← Complex.exp_log hu]
  rw [h1, Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hu, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_add, map_mul, Complex.conj_ofReal]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- Taylor's formula for `(1 + w)^a` at `0`. -/
private lemma isBigO_one_add_cpow_sub (a : ℝ) (M : ℕ) :
    (fun w : ℂ ↦ (1 + w) ^ (a : ℂ) -
        ∑ k ∈ Finset.range (M + 1), ((Ring.choose a k : ℝ) : ℂ) * w ^ k)
      =O[𝓝 0] fun w ↦ ‖w‖ ^ (M + 1) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (a : ℂ))).isBigO_sub_partialSum_pow
    (M + 1)
  refine h.congr_left fun w ↦ ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, binomialSeries_apply, List.ofFn_const,
    List.prod_replicate, smul_eq_mul, choose_ofReal]

/-- The expansion of `|1 + w|^{q-2} (1 + w)` at `0`. -/
private lemma exists_norm_sub_taylor_le (q : ℝ) (M : ℕ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ w : ℂ, ‖w‖ < δ →
      ‖((‖1 + w‖ ^ (q - 2) : ℝ) : ℂ) * (1 + w) -
        (∑ k ∈ Finset.range (M + 1), ((Ring.choose (q / 2) k : ℝ) : ℂ) * w ^ k) *
          conj (∑ l ∈ Finset.range (M + 1), ((Ring.choose (q / 2 - 1) l : ℝ) : ℂ) * w ^ l)‖ ≤
        C * ‖w‖ ^ (M + 1) := by
  set A : ℂ → ℂ := fun w ↦
    ∑ k ∈ Finset.range (M + 1), ((Ring.choose (q / 2) k : ℝ) : ℂ) * w ^ k with hA
  set B : ℂ → ℂ := fun w ↦
    ∑ l ∈ Finset.range (M + 1), ((Ring.choose (q / 2 - 1) l : ℝ) : ℂ) * w ^ l with hB
  set a : ℝ := q / 2
  set b : ℝ := q / 2 - 1
  have hF : (fun w : ℂ ↦ conj ((1 + w) ^ (b : ℂ))) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    have h : ContinuousAt (fun w : ℂ ↦ (1 + w) ^ (b : ℂ)) 0 :=
      (continuousAt_const.add continuousAt_id).cpow continuousAt_const (by simp)
    exact Filter.Tendsto.isBigO_one ℝ ((Complex.continuous_conj.tendsto _).comp h)
  have hAO : A =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    Filter.Tendsto.isBigO_one ℝ ((by fun_prop : Continuous A).tendsto 0)
  have h1 := (isBigO_one_add_cpow_sub a M).mul hF
  have h2 : (fun w : ℂ ↦ conj ((1 + w) ^ (b : ℂ) - B w)) =O[𝓝 0]
      fun w ↦ ‖w‖ ^ (M + 1) := by
    refine Asymptotics.IsBigO.of_norm_left ?_
    simpa only [RCLike.norm_conj] using (isBigO_one_add_cpow_sub b M).norm_left
  have h3 := hAO.mul h2
  simp only [mul_one] at h1
  simp only [one_mul] at h3
  obtain ⟨C, hC0, hC⟩ := (h1.add h3).exists_nonneg
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hC.bound
  refine ⟨C, min δ 1, hC0, lt_min hδ one_pos, min_le_right _ _, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := hw.trans_le (min_le_right _ _)
  have hu : 1 + w ≠ 0 := fun e ↦ by
    rw [add_eq_zero_iff_neg_eq] at e
    rw [← e] at hw1
    simp at hw1
  have h4 := h (y := w) (by simpa using hw.trans_le (min_le_left _ _))
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ (M + 1))] at h4
  refine le_of_eq_of_le (congrArg _ ?_) h4
  rw [norm_rpow_mul_eq_cpow q hu, map_sub]
  change _ - A w * conj (B w) = _
  ring

private lemma continuous_sum_coe {d : ℕ} :
    Continuous fun z : Fin d → Circle ↦ ∑ j, (z j : ℂ) :=
  continuous_finsetSum _ fun j _ ↦ continuous_subtypeVal.comp (continuous_apply j)

/-- `∫ S^k conj(S)^l conj(z^m)`, for `S = ∑ z_j`, by the multinomial theorem. -/
private lemma integral_sum_pow {d : ℕ} (m : Fin d →₀ ℤ) (k l : ℕ) :
    ∫ z : Fin d → Circle, (∑ j, (z j : ℂ)) ^ k * conj ((∑ j, (z j : ℂ)) ^ l) * conj (mono m z)
        ∂haarT (Fin d) =
      ∑ α ∈ Finset.piAntidiag Finset.univ k, ∑ β ∈ Finset.piAntidiag Finset.univ l,
        if ∀ j, (α j : ℤ) - β j = m j then
          (Nat.multinomial Finset.univ α : ℂ) * Nat.multinomial Finset.univ β else 0 := by
  classical
  set e : (Fin d → ℕ) → (Fin d →₀ ℤ) := fun α ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (α j : ℤ)
    with he
  have hmono : ∀ (α : Fin d → ℕ) (z : Fin d → Circle), ∏ j, (z j : ℂ) ^ α j = mono (e α) z := by
    intro α z
    rw [mono, Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _]
    simp [he]
  have hpow : ∀ (n : ℕ) (z : Fin d → Circle), (∑ j, (z j : ℂ)) ^ n =
      ∑ α ∈ Finset.piAntidiag Finset.univ n,
        (Nat.multinomial Finset.univ α : ℂ) * mono (e α) z := by
    intro n z
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hmono]
  have hexp : ∀ z : Fin d → Circle,
      (∑ j, (z j : ℂ)) ^ k * conj ((∑ j, (z j : ℂ)) ^ l) * conj (mono m z) =
      ∑ α ∈ Finset.piAntidiag Finset.univ k, ∑ β ∈ Finset.piAntidiag Finset.univ l,
        (Nat.multinomial Finset.univ α : ℂ) * Nat.multinomial Finset.univ β *
          mono (e α - e β - m) z := fun z ↦ by
    rw [hpow, hpow, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mono_sub, mono_sub, map_mul, map_natCast]
    ring
  have hint : ∀ (a : ℂ) (α : Fin d →₀ ℤ),
      Integrable (fun z ↦ a * mono α z) (haarT (Fin d)) := fun a α ↦
    ((continuous_mono α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul a
  simp only [hexp]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ fun β _ ↦ hint _ _]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h0 : e α - e β - m = 0 ↔ ∀ j, (α j : ℤ) - β j = m j := by
    rw [sub_eq_zero, Finsupp.ext_iff]
    simp [he]
  rw [integral_const_mul, integral_mono]
  simp only [h0, mul_ite, mul_one, mul_zero]

/-- Only words with at least `m_+` and `m_-` letters contribute to `∫ S^k conj(S)^l conj(z^m)`. -/
private lemma le_of_mem_piAntidiag {d : ℕ} {m : Fin d →₀ ℤ} {k l : ℕ} {α β : Fin d → ℕ}
    (hα : α ∈ Finset.piAntidiag Finset.univ k) (hβ : β ∈ Finset.piAntidiag Finset.univ l)
    (h : ∀ j, (α j : ℤ) - β j = m j) :
    ∑ j, (m j).toNat ≤ k ∧ ∑ j, (-m j).toNat ≤ l := by
  rw [Finset.mem_piAntidiag] at hα hβ
  rw [← hα.1, ← hβ.1]
  constructor <;> refine Finset.sum_le_sum fun j _ ↦ ?_ <;> have := h j <;> omega

private lemma integral_sum_pow_eq_zero {d : ℕ} (m : Fin d →₀ ℤ) {k l : ℕ}
    (h : k < ∑ j, (m j).toNat ∨ l < ∑ j, (-m j).toNat) :
    ∫ z : Fin d → Circle, (∑ j, (z j : ℂ)) ^ k * conj ((∑ j, (z j : ℂ)) ^ l) * conj (mono m z)
        ∂haarT (Fin d) = 0 := by
  rw [integral_sum_pow]
  refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ ite_eq_right fun hm ↦ ?_
  have := le_of_mem_piAntidiag hα hβ hm
  omega

private lemma integral_sum_pow_min {d : ℕ} (m : Fin d →₀ ℤ) :
    let mp := ∑ j, (m j).toNat
    let mm := ∑ j, (-m j).toNat
    ∫ z : Fin d → Circle, (∑ j, (z j : ℂ)) ^ mp * conj ((∑ j, (z j : ℂ)) ^ mm) * conj (mono m z)
        ∂haarT (Fin d) =
      (((mp.factorial * mm.factorial : ℕ) / ∏ j, ((m j).natAbs.factorial : ℝ) : ℝ) : ℂ) := by
  intro mp mm
  set a : Fin d → ℕ := fun j ↦ (m j).toNat with ha
  set b : Fin d → ℕ := fun j ↦ (-m j).toNat with hb
  have hab : ∀ j, (a j : ℤ) - b j = m j := fun j ↦ by simp only [ha, hb]; omega
  have hamem : a ∈ Finset.piAntidiag Finset.univ mp := by
    simp [Finset.mem_piAntidiag, mp, ha]
  have hbmem : b ∈ Finset.piAntidiag Finset.univ mm := by
    simp [Finset.mem_piAntidiag, mm, hb]
  have huniq : ∀ α ∈ Finset.piAntidiag Finset.univ mp, ∀ β ∈ Finset.piAntidiag Finset.univ mm,
      (∀ j, (α j : ℤ) - β j = m j) → α = a ∧ β = b := by
    intro α hα β _ h
    have hle : ∀ j ∈ Finset.univ, a j ≤ α j := fun j _ ↦ by
      have := h j
      simp only [ha]
      omega
    have hsum : ∑ j, a j = ∑ j, α j := (Finset.mem_piAntidiag.1 hα).1.symm
    have hαa : α = a := funext fun j ↦
      ((Finset.sum_eq_sum_iff_of_le hle).1 hsum j (Finset.mem_univ j)).symm
    refine ⟨hαa, funext fun j ↦ ?_⟩
    have h1 := h j
    have h2 := hab j
    rw [hαa] at h1
    omega
  rw [integral_sum_pow, Finset.sum_eq_single_of_mem a hamem,
    Finset.sum_eq_single_of_mem b hbmem, ite_eq_left hab]
  rotate_left
  · exact fun β hβ hne ↦ ite_eq_right fun h ↦ hne (huniq a hamem β hβ h).2
  · exact fun α hα hne ↦ Finset.sum_eq_zero fun β hβ ↦
      ite_eq_right fun h ↦ hne (huniq α hα β hβ h).1
  have hsa : ∑ j, a j = mp := rfl
  have hsb : ∑ j, b j = mm := rfl
  have hprod : ∏ j, ((m j).natAbs.factorial : ℝ) =
      (∏ j, ((a j).factorial : ℝ)) * ∏ j, ((b j).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases le_total 0 (m j) with h | h
    · have h1 : b j = 0 := by simp only [hb]; omega
      have h2 : a j = (m j).natAbs := by simp only [ha]; omega
      simp [h1, h2]
    · have h1 : a j = 0 := by simp only [ha]; omega
      have h2 : b j = (m j).natAbs := by simp only [hb]; omega
      simp [h1, h2]
  have key : ∀ c : Fin d → ℕ, (Nat.multinomial Finset.univ c : ℝ) =
      (∑ j, c j).factorial / ∏ j, ((c j).factorial : ℝ) := fun c ↦ by
    rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun j _ ↦
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_comm]
    exact_mod_cast Nat.multinomial_spec Finset.univ c
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (Nat.multinomial _ b),
    ← Complex.ofReal_mul, key, key, hsa, hsb, hprod, div_mul_div_comm, Nat.cast_mul]

/-- The integrand of `F(ε)`: `|1 + ε S|^{q-2} (1 + ε S) conj(z^m)` with `S = ∑ z_j`. -/
private def weightFun {d : ℕ} (q ε : ℝ) (m : Fin d →₀ ℤ) (z : Fin d → Circle) : ℂ :=
  ((‖1 + (ε : ℂ) * ∑ j, (z j : ℂ)‖ ^ (q - 2) : ℝ) : ℂ) * (1 + (ε : ℂ) * ∑ j, (z j : ℂ)) *
    conj (mono m z)

/-- The Taylor approximation of order `M` of `weightFun`. -/
private def taylorFun {d : ℕ} (q ε : ℝ) (M : ℕ) (m : Fin d →₀ ℤ) (z : Fin d → Circle) : ℂ :=
  (∑ k ∈ Finset.range (M + 1),
      ((Ring.choose (q / 2) k : ℝ) : ℂ) * ((ε : ℂ) * ∑ j, (z j : ℂ)) ^ k) *
    conj (∑ l ∈ Finset.range (M + 1),
      ((Ring.choose (q / 2 - 1) l : ℝ) : ℂ) * ((ε : ℂ) * ∑ j, (z j : ℂ)) ^ l) * conj (mono m z)

private lemma continuous_taylorFun {d : ℕ} (q ε : ℝ) (M : ℕ) (m : Fin d →₀ ℤ) :
    Continuous (taylorFun q ε M m) := by
  have : Continuous fun z : Fin d → Circle ↦ ∑ j, (z j : ℂ) := continuous_sum_coe
  have hm : Continuous fun z ↦ conj (mono m z) :=
    Complex.continuous_conj.comp (continuous_mono m)
  unfold taylorFun
  fun_prop

private lemma one_add_mul_sum_ne_zero {d : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε * d < 1)
    (z : Fin d → Circle) : 1 + (ε : ℂ) * ∑ j, (z j : ℂ) ≠ 0 := fun e ↦ by
  have h1 : ‖(ε : ℂ) * ∑ j, (z j : ℂ)‖ ≤ ε * d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hε0
    simp
  rw [add_eq_zero_iff_neg_eq] at e
  rw [← e, norm_neg, norm_one] at h1
  linarith

private lemma continuous_weightFun {d : ℕ} (q : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε * d < 1)
    (m : Fin d →₀ ℤ) : Continuous (weightFun q ε m) := by
  have : Continuous fun z : Fin d → Circle ↦ ∑ j, (z j : ℂ) := continuous_sum_coe
  have h2 : Continuous fun z : Fin d → Circle ↦ ‖1 + (ε : ℂ) * ∑ j, (z j : ℂ)‖ ^ (q - 2) :=
    (by fun_prop : Continuous fun z : Fin d → Circle ↦
      ‖1 + (ε : ℂ) * ∑ j, (z j : ℂ)‖).rpow_const
      fun z ↦ Or.inl (norm_ne_zero_iff.2 (one_add_mul_sum_ne_zero hε0 hε z))
  have hm : Continuous fun z ↦ conj (mono m z) :=
    Complex.continuous_conj.comp (continuous_mono m)
  unfold weightFun
  fun_prop

/-- The integral of `taylorFun`, expanded. -/
private lemma integral_taylorFun {d : ℕ} (q ε : ℝ) (M : ℕ) (m : Fin d →₀ ℤ) :
    ∫ z, taylorFun q ε M m z ∂haarT (Fin d) =
      ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        ((Ring.choose (q / 2) k : ℝ) : ℂ) * ((Ring.choose (q / 2 - 1) l : ℝ) : ℂ) *
          (ε : ℂ) ^ (k + l) * ∫ z : Fin d → Circle, (∑ j, (z j : ℂ)) ^ k *
            conj ((∑ j, (z j : ℂ)) ^ l) * conj (mono m z) ∂haarT (Fin d) := by
  set S : (Fin d → Circle) → ℂ := fun z ↦ ∑ j, (z j : ℂ) with hS
  set c : ℕ → ℂ := fun k ↦ ((Ring.choose (q / 2) k : ℝ) : ℂ) with hc
  set c' : ℕ → ℂ := fun l ↦ ((Ring.choose (q / 2 - 1) l : ℝ) : ℂ) with hc'
  have hScont : Continuous S := continuous_sum_coe
  have hmcont : Continuous fun z ↦ conj (mono m z) :=
    Complex.continuous_conj.comp (continuous_mono m)
  have hexp : ∀ z, taylorFun q ε M m z = ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
      c k * c' l * (ε : ℂ) ^ (k + l) * (S z ^ k * conj (S z ^ l) * conj (mono m z)) := by
    intro z
    simp only [taylorFun, hS, hc, hc', map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_mul, map_pow, Complex.conj_ofReal, mul_pow, pow_add]
    ring
  have hterm : ∀ k l : ℕ, Integrable (fun z ↦ c k * c' l * (ε : ℂ) ^ (k + l) *
      (S z ^ k * conj (S z ^ l) * conj (mono m z))) (haarT (Fin d)) := fun k l ↦
    ((show Continuous fun z ↦ S z ^ k * conj (S z ^ l) * conj (mono m z) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm k l]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hterm k l]
  exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _

/-- The limit of the main term of `F(ε) / ε^M`, `M = m_+ + m_-`. -/
private lemma tendsto_integral_taylorFun {d : ℕ} (q : ℝ) (m : Fin d →₀ ℤ) :
    let mp := ∑ j, (m j).toNat
    let mm := ∑ j, (-m j).toNat
    Tendsto (fun ε : ℝ ↦
        (∫ z, taylorFun q ε (mp + mm) m z ∂haarT (Fin d)) / (ε : ℂ) ^ (mp + mm)) (𝓝[>] 0)
      (𝓝 ((Ring.choose (q / 2) mp * Ring.choose (q / 2 - 1) mm *
        ((mp.factorial * mm.factorial : ℕ) / ∏ j, ((m j).natAbs.factorial : ℝ)) : ℝ) : ℂ)) := by
  intro mp mm
  set M := mp + mm with hM
  set S : (Fin d → Circle) → ℂ := fun z ↦ ∑ j, (z j : ℂ)
  set c : ℕ → ℂ := fun k ↦ ((Ring.choose (q / 2) k : ℝ) : ℂ) with hc
  set c' : ℕ → ℂ := fun l ↦ ((Ring.choose (q / 2 - 1) l : ℝ) : ℂ) with hc'
  set I : ℕ → ℕ → ℂ := fun k l ↦
    ∫ z, S z ^ k * conj (S z ^ l) * conj (mono m z) ∂haarT (Fin d)
  have hPint : ∀ ε : ℝ, ∫ z, taylorFun q ε M m z ∂haarT (Fin d) =
      ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        c k * c' l * (ε : ℂ) ^ (k + l) * I k l := fun ε ↦ integral_taylorFun q ε M m
  have hterm : ∀ k l : ℕ, Tendsto (fun ε : ℝ ↦ c k * c' l * (ε : ℂ) ^ (k + l) * I k l /
      (ε : ℂ) ^ M) (𝓝[>] 0) (𝓝 (if k = mp ∧ l = mm then c mp * c' mm * I mp mm else 0)) := by
    intro k l
    by_cases h0 : k < mp ∨ l < mm
    · have hI0 : I k l = 0 := integral_sum_pow_eq_zero m h0
      rw [ite_eq_right (by omega)]
      simp [hI0]
    have hkl : M ≤ k + l := by omega
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, c k * c' l * (ε : ℂ) ^ (k + l - M) * I k l =
        c k * c' l * (ε : ℂ) ^ (k + l) * I k l / (ε : ℂ) ^ M := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hε)
      rw [pow_sub₀ _ hε0 hkl]
      ring
    refine Tendsto.congr' he (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun ε : ℝ ↦ c k * c' l * (ε : ℂ) ^ (k + l - M) * I k l := by fun_prop
    convert this.tendsto 0 using 2
    split_ifs with h
    · simp [h.1, h.2, hM]
    · have : k + l - M ≠ 0 := by omega
      simp [this]
  have hmain : Tendsto
      (fun ε : ℝ ↦ (∫ z, taylorFun q ε M m z ∂haarT (Fin d)) / (ε : ℂ) ^ M) (𝓝[>] 0)
      (𝓝 (c mp * c' mm * I mp mm)) := by
    have h := tendsto_finsetSum (Finset.range (M + 1)) fun k _ ↦
      tendsto_finsetSum (Finset.range (M + 1)) fun l _ ↦ hterm k l
    have e : ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        (if k = mp ∧ l = mm then c mp * c' mm * I mp mm else 0) = c mp * c' mm * I mp mm := by
      have h1 : mp < M + 1 := by omega
      have h2 : mm < M + 1 := by omega
      simp [ite_and, h1, h2]
    rw [e] at h
    refine h.congr fun ε ↦ ?_
    simp only [hPint, Finset.sum_div]
  have hval : c mp * c' mm * I mp mm =
      ((Ring.choose (q / 2) mp * Ring.choose (q / 2 - 1) mm *
        ((mp.factorial * mm.factorial : ℕ) / ∏ j, ((m j).natAbs.factorial : ℝ)) : ℝ) : ℂ) := by
    have h : I mp mm = (((mp.factorial * mm.factorial : ℕ) /
        ∏ j, ((m j).natAbs.factorial : ℝ) : ℝ) : ℂ) := integral_sum_pow_min m
    rw [h]
    simp only [hc, hc', Complex.ofReal_mul]
  rw [← hval]
  exact hmain
/-- The Taylor remainder does not contribute to the limit of `F(ε) / ε^M`. -/
private lemma tendsto_integral_weightFun_sub {d : ℕ} (q : ℝ) (M : ℕ) (m : Fin d →₀ ℤ) :
    Tendsto (fun ε : ℝ ↦ (∫ z, weightFun q ε m z ∂haarT (Fin d)) / (ε : ℂ) ^ M -
      (∫ z, taylorFun q ε M m z ∂haarT (Fin d)) / (ε : ℂ) ^ M) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, δ, hC, hδ, -, hT⟩ := exists_norm_sub_taylor_le q M
  have hint : ∀ F : (Fin d → Circle) → ℂ, Continuous F → Integrable F (haarT (Fin d)) :=
    fun F hF ↦ hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set S : (Fin d → Circle) → ℂ := fun z ↦ ∑ j, (z j : ℂ)
  have hlim : Tendsto (fun ε : ℝ ↦ C * (d : ℝ) ^ (M + 1) * ε) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (continuous_const_mul (C * (d : ℝ) ^ (M + 1))).tendsto 0
  refine squeeze_zero_norm' ?_ hlim
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (d + 1) < min δ (1 / 2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_ |>.eventually_lt_const
      (lt_min hδ one_half_pos)
    simpa using (continuous_mul_const ((d : ℝ) + 1)).tendsto 0
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  have hw : ∀ z, ‖(ε : ℂ) * S z‖ ≤ ε * d := fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hε0.le
    simp
  have hwδ : ∀ z, ‖(ε : ℂ) * S z‖ < min δ (1 / 2) := fun z ↦
    (hw z).trans_lt (lt_of_le_of_lt (by nlinarith) hε)
  have hεd : ε * d < 1 := by
    have := hε.trans_le (min_le_right _ _)
    nlinarith
  have hGcont := continuous_weightFun q hε0.le hεd m
  have hPcont := continuous_taylorFun q ε M m
  have hb : ∀ z, ‖weightFun q ε m z - taylorFun q ε M m z‖ ≤ C * (ε * d) ^ (M + 1) := fun z ↦ by
    simp only [weightFun, taylorFun]
    rw [← sub_mul, norm_mul, RCLike.norm_conj, norm_mono, mul_one]
    refine (hT _ ((hwδ z).trans_le (min_le_left _ _))).trans ?_
    gcongr
    exact hw z
  have h3 := norm_integral_le_of_norm_le_const (μ := haarT (Fin d)) (.of_forall hb)
  rw [probReal_univ, mul_one, integral_sub (hint _ hGcont) (hint _ hPcont)] at h3
  rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le,
    div_le_iff₀ (pow_pos hε0 _)]
  refine h3.trans_eq ?_
  rw [mul_pow, pow_succ ε]
  ring

/-- The first coefficient of the power series `F(ε)` of the paper, for independent variables. Here
`m_+ = ∑ m_j^+` and `m_- = ∑ m_j^-`, and the limit of `F(ε) / ε^(m_+ + m_-)` is
`binom(q/2, m_+) binom(q/2 - 1, m_-) (m_+)! (m_-)! / ∏ |m_j|!`. -/
theorem tendsto_integral_div_pow {d : ℕ} (q : ℝ) (m : Fin d →₀ ℤ) :
    let mp := ∑ j, (m j).toNat
    let mm := ∑ j, (-m j).toNat
    Tendsto (fun ε : ℝ ↦ (∫ z : Fin d → Circle,
        ((‖1 + (ε : ℂ) * ∑ j, (z j : ℂ)‖ ^ (q - 2) : ℝ) : ℂ) * (1 + (ε : ℂ) * ∑ j, (z j : ℂ)) *
          conj (mono m z) ∂haarT (Fin d)) / (ε : ℂ) ^ (mp + mm)) (𝓝[>] 0)
      (𝓝 ((Ring.choose (q / 2) mp * Ring.choose (q / 2 - 1) mm *
        ((mp.factorial * mm.factorial : ℕ) / ∏ j, ((m j).natAbs.factorial : ℝ)) : ℝ) : ℂ)) := by
  intro mp mm
  have h := (tendsto_integral_weightFun_sub q (mp + mm) m).add (tendsto_integral_taylorFun q m)
  rw [zero_add] at h
  exact h.congr fun ε ↦ sub_add_cancel _ _

/-- Lemma 3.1 applied to `f_ζ = z^{γ₀} (1 + ε ∑ ζ_j z^{γ_j - γ₀})`. -/
private lemma integral_weightFun_monoMap_eq_zero {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι) (h : IsContractiveHp p Γ)
    {l : ι →₀ ℤ} (hl : l ∈ cosetSpan Γ ∩ cone ι) (hlΓ : l ∉ Γ) {n : ℕ} {γ₀ : ι →₀ ℤ}
    (hγ₀ : γ₀ ∈ Γ) {γ : Fin n → ι →₀ ℤ} (hγΓ : ∀ j, γ j ∈ Γ) {m' : Fin n →₀ ℤ}
    (hsum : (m'.sum fun k c ↦ c • (γ k - γ₀)) = l - γ₀) (ε : ℝ) (ζ : Fin n → Circle) :
    ∫ z, weightFun p.toReal ε m' (ζ * monoMap (fun j ↦ γ j - γ₀) z) ∂haarT ι = 0 := by
  set a : Fin n → ι →₀ ℤ := fun j ↦ γ j - γ₀ with ha
  set q := p.toReal with hq
  set c : (ι →₀ ℤ) →₀ ℂ := Finsupp.single γ₀ 1 +
    ∑ j, Finsupp.single (γ j) ((ε : ℂ) * ζ j) with hc
  have hχ : ∀ (j : Fin n) (z : ι → Circle), ((monoMap a z j : Circle) : ℂ) = mono (a j) z := by
    intro j z
    have h1 := mono_monoMap a (Finsupp.single j 1) z
    have h2 : ((Finsupp.single j (1 : ℤ)).sum fun k n ↦ n • a k) = a j := by
      rw [Finsupp.sum_single_index] <;> simp
    rw [h2, mono_single, zpow_one] at h1
    exact h1
  have hf : ∀ z, trigPoly c z =
      mono γ₀ z * (1 + (ε : ℂ) * ∑ j, ((ζ * monoMap a z) j : ℂ)) := by
    intro z
    have hadd : trigPoly c z = mono γ₀ z + ∑ j, (ε : ℂ) * ζ j * mono (γ j) z := by
      have h1 : ∀ s : Finset (Fin n), trigPoly (∑ j ∈ s, Finsupp.single (γ j)
          ((ε : ℂ) * ζ j)) z = ∑ j ∈ s, (ε : ℂ) * ζ j * mono (γ j) z := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp [trigPoly]
        | cons j s hj ih =>
          rw [Finset.sum_cons, Finset.sum_cons, trigPoly_add, trigPoly_single, ih]
      rw [hc, trigPoly_add, trigPoly_single, one_mul, h1]
    rw [hadd, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.mul_apply, Circle.coe_mul, hχ, show γ j = γ₀ + a j by simp [ha], mono_add]
    ring
  have hsupp : (c.support : Set (ι →₀ ℤ)) ⊆ Γ := by
    classical
    intro α hα
    rcases Finset.mem_union.1 (Finsupp.support_add hα) with h1 | h1
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      exact hγ₀
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h1)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
      exact hγΓ j
  have hspec : ∀ α ∉ Γ, coeff (trigPoly c) α = 0 := fun α hα ↦ by
    rw [coeff_trigPoly]
    exact Finsupp.notMem_support_iff.1 fun h ↦ hα (hsupp h)
  have h0 := (lemma_3_1 hp hpt hΓ).1 h (trigPoly c)
    ⟨(continuous_trigPoly c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      fun α hα ↦ hspec α fun h ↦ hα (hΓ h)⟩ hspec l ⟨hl, hlΓ⟩
  have he : ∀ z, ((‖trigPoly c z‖ ^ (q - 2) : ℝ) : ℂ) * trigPoly c z * conj (mono l z) =
      mono m' ζ * weightFun q ε m' (ζ * monoMap a z) := by
    intro z
    have h1 : mono γ₀ z * conj (mono l z) = conj (mono m' (monoMap a z)) := by
      rw [mono_monoMap, hsum, mono_sub, map_mul, Complex.conj_conj, mul_comm]
    have h2 : mono m' ζ * conj (mono m' ζ) = 1 := by
      rw [Complex.mul_conj', norm_mono]
      simp
    rw [hf, norm_mul, norm_mono, one_mul]
    simp only [weightFun]
    rw [mono_apply_mul m' ζ, map_mul]
    set u := 1 + (ε : ℂ) * ∑ j, ((ζ * monoMap a z) j : ℂ)
    linear_combination (((‖u‖ ^ (q - 2) : ℝ) : ℂ) * u) * h1 -
      (((‖u‖ ^ (q - 2) : ℝ) : ℂ) * u * conj (mono m' (monoMap a z))) * h2
  rw [← hq] at h0
  simp only [he] at h0
  rw [integral_const_mul] at h0
  refine (mul_eq_zero.1 h0).resolve_left fun e ↦ ?_
  simpa [e] using norm_mono m' ζ

/-- `F(ε) = 0` for the exponent `m'` of a point of `(Λ(Γ) ∩ ℕ₀^d) \ Γ`, by Fubini. -/
private lemma integral_weightFun_eq_zero {ι : Type*} [Countable ι] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι) (h : IsContractiveHp p Γ)
    {l : ι →₀ ℤ} (hl : l ∈ cosetSpan Γ ∩ cone ι) (hlΓ : l ∉ Γ) {n : ℕ} {γ₀ : ι →₀ ℤ}
    (hγ₀ : γ₀ ∈ Γ) {γ : Fin n → ι →₀ ℤ} (hγΓ : ∀ j, γ j ∈ Γ) {m' : Fin n →₀ ℤ}
    (hsum : (m'.sum fun k c ↦ c • (γ k - γ₀)) = l - γ₀) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε * n < 1) : ∫ η, weightFun p.toReal ε m' η ∂haarT (Fin n) = 0 := by
  set a : Fin n → ι →₀ ℤ := fun j ↦ γ j - γ₀
  set G : (Fin n → Circle) → ℂ := weightFun p.toReal ε m'
  have hGcont : Continuous G := continuous_weightFun _ hε0 hε m'
  have hinner : ∀ ζ : Fin n → Circle, ∫ z, G (ζ * monoMap a z) ∂haarT ι = 0 :=
    integral_weightFun_monoMap_eq_zero hp hpt hΓ h hl hlΓ hγ₀ hγΓ hsum ε
  have hcont : Continuous fun x : (Fin n → Circle) × (ι → Circle) ↦ G (x.1 * monoMap a x.2) :=
    hGcont.comp (continuous_fst.mul ((continuous_monoMap a).comp continuous_snd))
  have hswap := integral_integral_swap (μ := haarT (Fin n)) (ν := haarT ι)
    (f := fun ζ z ↦ G (ζ * monoMap a z))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [hinner, integral_zero] at hswap
  simp only [integral_mul_right_eq_self (μ := haarT (Fin n)) G, integral_const,
    probReal_univ, one_smul] at hswap
  exact hswap.symm

/-- For `1 ≤ p < ∞` not an even integer, a contractive projection set for `H^p(𝕋^d)` is the
restriction of a coset. -/
theorem eq_cosetSpan_inter_of_not_even {ι : Type*} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) (heven : ∀ n : ℕ, p ≠ 2 * n) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι)
    (h : IsContractiveHp p Γ) : Γ = cosetSpan Γ ∩ cone ι := by
  refine Subset.antisymm (subset_inter subset_cosetSpan hΓ) fun l hl ↦ ?_
  by_contra hlΓ
  obtain ⟨γ₀, m, hrep⟩ := mem_cosetSpan_iff.1 hl.1
  set q := p.toReal with hq
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hpt
  have hq1 : ∀ n : ℕ, q / 2 ≠ n := fun n e ↦ heven n <| by
    rw [← hpq, show q = ((2 * n : ℕ) : ℝ) by push_cast; linarith, ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hq2 : ∀ n : ℕ, q / 2 - 1 ≠ n := fun n e ↦ hq1 (n + 1) (by push_cast; linarith)
  set n := m.support.card
  set γ : Fin n → ι →₀ ℤ := fun j ↦ (m.support.equivFin.symm j).val
  set m' : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm fun j ↦ m (γ j)
  have hγΓ : ∀ j, γ j ∈ Γ := fun j ↦
    (hrep.support_subset (m.support.equivFin.symm j).property).left
  have hsum : (m'.sum fun k c ↦ c • (γ k - γ₀)) = l - γ₀ := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
    have h1 : l - γ₀ = ∑ α ∈ m.support, m α • (α - γ₀) := by
      rw [hrep.eq, add_sub_cancel_left, Finsupp.sum]
    rw [h1, ← Finset.sum_coe_sort m.support]
    exact Equiv.sum_comp m.support.equivFin.symm fun x : m.support ↦ m x.val • (x.val - γ₀)
  have hlim := tendsto_integral_div_pow q m'
  have h0 := tendsto_nhds_unique hlim <| tendsto_const_nhds.congr' <| by
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (n + 1) < 1 := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_ |>.eventually_lt_const one_pos
      simpa using (continuous_mul_const ((n : ℝ) + 1)).tendsto 0
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
    have h1 := integral_weightFun_eq_zero hp hpt hΓ h hl hlΓ hrep.base_mem hγΓ hsum hε0.le
      (show ε * n < 1 by nlinarith)
    simp only [weightFun, ← hq] at h1
    rw [h1, zero_div]
  refine Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero (choose_ne_zero_of_ne_natCast hq1 _)
    (choose_ne_zero_of_ne_natCast hq2 _)) (div_ne_zero ?_ ?_)) h0
  · exact Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  · exact Finset.prod_ne_zero_iff.2 fun j _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

end IdempotentHardy
