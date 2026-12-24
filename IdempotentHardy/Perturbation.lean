/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Torus

/-!
# Lemmas 2.3 and 2.4: small perturbations of `1 + ε z` and `1 + ε (z₁ + z₂)`

## Implementation notes

* Both Taylor estimates come from the binomial series of `(1 + w) ^ s`, uniformly for `‖w‖ ≤ 1/2`.
* In the expansion of Lemma 2.4 the terms `ε^m P_m` of different degrees are shown to be orthogonal
  by rotating both variables by the same unimodular number, under which `P_m` is homogeneous of
  degree `m`, and using the invariance of the Haar measure.
-/

open MeasureTheory Set Filter Topology
open Asymptotics
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

variable {p : ℝ≥0∞}

/-- The Taylor estimate of `(1 + w) ^ s`, uniformly for `‖w‖ ≤ 1/2`. -/
private theorem exists_norm_one_add_cpow_sub_le (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 / 2 →
      ‖(1 + w) ^ s - ∑ j ∈ Finset.range n, Ring.choose s j * w ^ j‖ ≤ C * ‖w‖ ^ n := by
  obtain ⟨a, ha, C, hC, h⟩ :=
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := s)).uniform_geometric_approx'
      (r' := 3 / 4) (by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
        norm_num)
  refine ⟨C * (4 / 3) ^ n, fun w hw ↦ ?_⟩
  have hw' : w ∈ Metric.ball (0 : ℂ) ((3 / 4 : NNReal) : ℝ) := by
    rw [mem_ball_zero_iff]
    push_cast
    linarith
  have h1 := h w hw' n
  have hsum : (binomialSeries ℂ s).partialSum n w =
      ∑ j ∈ Finset.range n, Ring.choose s j * w ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm]
  rw [zero_add, hsum] at h1
  refine h1.trans ?_
  rw [mul_assoc, ← mul_pow]
  have ha0 := ha.1
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC.le
  push_cast
  calc a * (‖w‖ / (3 / 4)) ≤ 1 * (‖w‖ / (3 / 4)) := by
        exact mul_le_mul_of_nonneg_right ha.2.le (by positivity)
    _ = 4 / 3 * ‖w‖ := by ring

/-- The second binomial coefficient. -/
private theorem choose_two_complex (s : ℂ) : Ring.choose s 2 = s * (s - 1) / 2 := by
  rw [Ring.choose_eq_smul]
  simp [descPochhammer_succ_right, mul_sub, ← pow_two, Polynomial.smeval_sub,
    Polynomial.smeval_X_pow, Polynomial.smeval_X]
  ring

/-- The second order Taylor estimate of `(1 + u) ^ s`, uniformly for `|u| ≤ 1/2`. -/
private theorem exists_abs_one_add_rpow_sub_le (s : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(1 + u) ^ s - (1 + s * u + s * (s - 1) / 2 * u ^ 2)| ≤ C * |u| ^ 3 := by
  obtain ⟨C, h⟩ := exists_norm_one_add_cpow_sub_le (s : ℂ) 3
  refine ⟨C, fun u hu ↦ ?_⟩
  have h1 := h u (by simpa using hu)
  have h2 : Ring.choose (s : ℂ) 2 = s * (s - 1) / 2 := choose_two_complex _
  have h0 : (0 : ℝ) ≤ 1 + u := by linarith [(abs_le.1 hu).1]
  have h3 : (1 + (u : ℂ)) ^ (s : ℂ) - ∑ j ∈ Finset.range 3, Ring.choose (s : ℂ) j * (u : ℂ) ^ j =
      (((1 + u) ^ s - (1 + s * u + s * (s - 1) / 2 * u ^ 2) : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
      Ring.choose_one_right, h2]
    push_cast [Complex.ofReal_cpow h0]
    ring
  rwa [h3, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1

/-- Parseval's formula for a finite family of distinct monomials. -/
private theorem integral_norm_sq_sum_mono {ι κ : Type*} [Countable ι] [Fintype κ]
    (γ : κ → ι →₀ ℤ) (hγ : Function.Injective γ) (a : κ → ℂ) :
    ∫ z, ‖∑ k, a k * mono (γ k) z‖ ^ 2 ∂haarT ι = ∑ k, ‖a k‖ ^ 2 := by
  classical
  set c : (ι →₀ ℤ) →₀ ℂ := (Finsupp.equivFunOnFinite.symm a).embDomain ⟨γ, hγ⟩ with hc
  have h1 : ∀ z, trigPoly c z = ∑ k, a k * mono (γ k) z := by
    intro z
    rw [trigPoly, hc, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp
  have h2 : ∑ α ∈ c.support, ‖c α‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
    rw [hc, Finsupp.support_embDomain, Finset.sum_map]
    simp only [Finsupp.embDomain_apply_self, Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      simp [show a k = 0 by simpa using hk]
  simp_rw [← h1]
  rw [integral_norm_sq_trigPoly, h2]

/-- A uniform estimate of the integrand, for small `ε`, gives an expansion of the integral. -/
private theorem isBigO_integral_sub {d : ℕ} {F M : ℝ → (Fin d → Circle) → ℝ} {P : ℝ → ℝ}
    {C : ℝ} {n : ℕ} (h : ∀ᶠ ε in 𝓝 0, Continuous (F ε) ∧ Continuous (M ε) ∧
      (∀ z, ‖F ε z - M ε z‖ ≤ C * ‖ε ^ n‖) ∧ ∫ z, M ε z ∂haarT (Fin d) = P ε) :
    (fun ε ↦ ∫ z, F ε z ∂haarT (Fin d) - P ε) =O[𝓝 0] fun ε ↦ ε ^ n := by
  refine IsBigO.of_bound C (h.mono fun ε ⟨hF, hM, hle, hP⟩ ↦ ?_)
  rw [← hP, ← integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hM.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const (μ := haarT (Fin d)) (.of_forall hle)

/-- A function with a negative leading term is negative on a right neighbourhood of `0`. -/
private theorem eventually_neg_of_isBigO {f : ℝ → ℝ} {a : ℝ} {m n : ℕ} (ha : a < 0)
    (hnm : n < m) (h : (fun ε ↦ f ε - a * ε ^ n) =O[𝓝 0] fun ε ↦ ε ^ m) :
    ∀ᶠ ε in 𝓝[>] 0, f ε < 0 := by
  have ho := (h.trans_isLittleO (isLittleO_pow_pow hnm)).def (c := -a / 2) (by linarith)
  filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
  have hn : 0 < ε ^ n := pow_pos hpos n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn] at hε
  have := (abs_le.1 hε).2
  nlinarith [mul_neg_of_neg_of_pos ha hn]

/-- For `p < ∞` the `L^p` norm of a continuous function is monotone in the integral. -/
private theorem eLpNorm_lt_of_integral_lt {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {f g : (Fin d → Circle) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∫ z, ‖f z‖ ^ p.toReal ∂haarT (Fin d) < ∫ z, ‖g z‖ ^ p.toReal ∂haarT (Fin d)) :
    eLpNorm f p (haarT (Fin d)) < eLpNorm g p (haarT (Fin d)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hI : 0 ≤ ∫ z, ‖f z‖ ^ p.toReal ∂haarT (Fin d) :=
    integral_nonneg fun z ↦ by positivity
  rw [(hf.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_eq_integral_rpow_norm hp0 hpt,
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_eq_integral_rpow_norm hp0 hpt,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (hI.trans_lt h) _)]
  exact Real.rpow_lt_rpow hI h (inv_pos.2 hq)

/-- The nonzero powers of a variable have mean zero. -/
private theorem integral_coord_pow {d n : ℕ} (i : Fin d) (hn : n ≠ 0) :
    ∫ z, (z i : ℂ) ^ n ∂haarT (Fin d) = 0 := by
  classical
  have h := integral_mono (Finsupp.single i (n : ℤ))
  simpa [mono_single, Finsupp.single_eq_zero, hn] using h

/-- The real part of a nonzero power of a variable has mean zero. -/
private theorem integral_re_coord_pow {d n : ℕ} (i : Fin d) (hn : n ≠ 0) :
    ∫ z, ((z i : ℂ) ^ n).re ∂haarT (Fin d) = 0 := by
  have hc : Continuous fun z : Fin d → Circle ↦ (z i : ℂ) ^ n := by fun_prop
  have h := integral_re (𝕜 := ℂ) (μ := haarT (Fin d))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [integral_coord_pow i hn] at h
  simpa using h

/-- `|c ε z̄ + 1 + ε z|²` in terms of `Re z` and `Re z²`. -/
private theorem norm_sq_line (c ε : ℝ) (z : Circle) :
    ‖(c : ℂ) * ε * conj (z : ℂ) + 1 + ε * (z : ℂ)‖ ^ 2 =
      1 + (2 * ε * (1 + c) * (z : ℂ).re + ε ^ 2 * (1 + c ^ 2 + 2 * c * ((z : ℂ) ^ 2).re)) := by
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two (z : ℂ)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  linear_combination (ε ^ 2 * (1 + c ^ 2)) * h

/-- The main term of the expansion of Lemma 2.3 has the expected integral. -/
private theorem integral_line_main (A B C : ℝ) :
    ∫ z : Fin 1 → Circle, A + B * (z 0 : ℂ).re + C * ((z 0 : ℂ) ^ 2).re ∂haarT (Fin 1) = A := by
  have h1 := integral_re_coord_pow (d := 1) (n := 1) 0 one_ne_zero
  have h2 := integral_re_coord_pow (d := 1) (n := 2) 0 two_ne_zero
  simp only [pow_one] at h1
  have i : ∀ f : (Fin 1 → Circle) → ℝ, Continuous f → Integrable f (haarT (Fin 1)) :=
    fun f hf ↦ hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),
    integral_add (i _ (by fun_prop)) (i _ (by fun_prop)), integral_const_mul,
    integral_const_mul, h1, h2]
  simp

/-- For small `ε`, both `|ε| ≤ 1` and `K |ε| ≤ 1/2`. -/
private theorem eventually_abs_le (K : ℝ) : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 ∧ K * |ε| ≤ 1 / 2 := by
  have h1 : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ))
  have h2 : Tendsto (fun ε : ℝ ↦ K * |ε|) (𝓝 0) (𝓝 0) := by
    simpa using h1.const_mul K
  exact (h1.eventually_le_const one_pos).and (h2.eventually_le_const (by norm_num))

/-- The pointwise estimate in the proof of Lemma 2.3, with `s = q / 2`, `x = Re z` and
`y = Re z²`. -/
private theorem exists_line_bound (s c : ℝ) : ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝 0, ∀ x y : ℝ,
    |x| ≤ 1 → |y| ≤ 1 → y = 2 * x ^ 2 - 1 →
    0 < 1 + (2 * ε * (1 + c) * x + ε ^ 2 * (1 + c ^ 2 + 2 * c * y)) ∧
    |(1 + (2 * ε * (1 + c) * x + ε ^ 2 * (1 + c ^ 2 + 2 * c * y))) ^ s -
      ((1 + s * ε ^ 2 * (1 + c ^ 2) + s * (s - 1) * ε ^ 2 * (1 + c) ^ 2) +
        (2 * s * ε * (1 + c)) * x +
        (2 * s * ε ^ 2 * c + s * (s - 1) * ε ^ 2 * (1 + c) ^ 2) * y)| ≤ C * |ε| ^ 3 := by
  obtain ⟨C, hC⟩ := exists_abs_one_add_rpow_sub_le s
  set K : ℝ := 2 * |1 + c| + (1 + c ^ 2 + 2 * |c|) with hK
  set L : ℝ := |s * (s - 1) / 2| *
    (4 * |1 + c| * (1 + c ^ 2 + 2 * |c|) + (1 + c ^ 2 + 2 * |c|) ^ 2) with hL
  refine ⟨|C| * K ^ 3 + L, ?_⟩
  filter_upwards [eventually_abs_le K] with ε ⟨hε1, hε2⟩ x y hx hy hxy
  set v := 1 + c ^ 2 + 2 * c * y with hvdef
  set u := 2 * ε * (1 + c) * x + ε ^ 2 * v with hu
  have hv : |v| ≤ 1 + c ^ 2 + 2 * |c| := by
    refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (by positivity)).le ?_)
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_of_le_one_right (by positivity) hy
  have huK : |u| ≤ K * |ε| := by
    have hsq : |ε| ^ 2 ≤ |ε| := by nlinarith [abs_nonneg ε]
    calc |u| ≤ |2 * ε * (1 + c) * x| + |ε ^ 2 * v| := abs_add_le _ _
      _ ≤ 2 * |ε| * |1 + c| * 1 + |ε| * (1 + c ^ 2 + 2 * |c|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_pow]
        gcongr
      _ = K * |ε| := by rw [hK]; ring
  refine ⟨by linarith [(abs_le.1 (huK.trans hε2)).1], ?_⟩
  have e : (1 + u) ^ s - ((1 + s * ε ^ 2 * (1 + c ^ 2) + s * (s - 1) * ε ^ 2 * (1 + c) ^ 2) +
      (2 * s * ε * (1 + c)) * x + (2 * s * ε ^ 2 * c + s * (s - 1) * ε ^ 2 * (1 + c) ^ 2) * y) =
      ((1 + u) ^ s - (1 + s * u + s * (s - 1) / 2 * u ^ 2)) +
        s * (s - 1) / 2 * (ε ^ 3 * (4 * (1 + c) * x * v + ε * v ^ 2)) := by
    rw [hu, hvdef, hxy]
    ring
  have h1 : |(1 + u) ^ s - (1 + s * u + s * (s - 1) / 2 * u ^ 2)| ≤ |C| * K ^ 3 * |ε| ^ 3 := by
    refine (hC _ (huK.trans hε2)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (abs_nonneg _) huK 3)
      (by positivity) (abs_nonneg _)
  have h2 : |s * (s - 1) / 2 * (ε ^ 3 * (4 * (1 + c) * x * v + ε * v ^ 2))| ≤ L * |ε| ^ 3 := by
    have h3 : |4 * (1 + c) * x * v + ε * v ^ 2| ≤
        4 * |1 + c| * (1 + c ^ 2 + 2 * |c|) + (1 + c ^ 2 + 2 * |c|) ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_mul (mul_le_of_le_one_right (by positivity) hx) hv
          (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_left (by positivity) hε1).trans
          (pow_le_pow_left₀ (abs_nonneg _) hv 2)
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (abs_nonneg (s * (s - 1) / 2)) (pow_nonneg (abs_nonneg ε) 3))
    rw [abs_mul (s * (s - 1) / 2), abs_mul (ε ^ 3), abs_pow, hL]
    linarith
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The expansion in the proof of Lemma 2.3. -/
theorem integral_norm_rpow_line {q : ℝ} (hq : q ≠ 0) (c : ℝ) :
    (fun ε : ℝ ↦ ∫ z : Fin 1 → Circle, ‖(c : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)‖ ^ q
        ∂haarT (Fin 1) - (1 + (q ^ 2 / 4 * (c + 1 - 2 / q) ^ 2 + q - 1) * ε ^ 2))
      =O[𝓝 0] fun ε ↦ ε ^ 3 := by
  obtain ⟨C, hC⟩ := exists_line_bound (q / 2) c
  set s := q / 2 with hs
  refine isBigO_integral_sub (C := C)
    (M := fun ε z ↦ (1 + s * ε ^ 2 * (1 + c ^ 2) + s * (s - 1) * ε ^ 2 * (1 + c) ^ 2) +
      (2 * s * ε * (1 + c)) * (z 0 : ℂ).re +
      (2 * s * ε ^ 2 * c + s * (s - 1) * ε ^ 2 * (1 + c) ^ 2) * ((z 0 : ℂ) ^ 2).re) ?_
  filter_upwards [hC] with ε hε
  have hz : ∀ z : Fin 1 → Circle, |(z 0 : ℂ).re| ≤ 1 ∧ |((z 0 : ℂ) ^ 2).re| ≤ 1 ∧
      ((z 0 : ℂ) ^ 2).re = 2 * (z 0 : ℂ).re ^ 2 - 1 := by
    intro z
    refine ⟨(Complex.abs_re_le_norm _).trans (by simp),
      (Complex.abs_re_le_norm _).trans (by simp), ?_⟩
    have h : (z 0 : ℂ).re * (z 0 : ℂ).re + (z 0 : ℂ).im * (z 0 : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [pow_two, Complex.mul_re]
    linear_combination -h
  have hb := fun z ↦ hε _ _ (hz z).1 (hz z).2.1 (hz z).2.2
  have hF : ∀ z : Fin 1 → Circle,
      ‖(c : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)‖ ^ q =
        (1 + (2 * ε * (1 + c) * (z 0 : ℂ).re +
          ε ^ 2 * (1 + c ^ 2 + 2 * c * ((z 0 : ℂ) ^ 2).re))) ^ s := by
    intro z
    rw [← norm_sq_line, ← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    rw [hs]
    push_cast
    ring
  refine ⟨?_, by fun_prop, fun z ↦ ?_, ?_⟩
  · simp_rw [hF]
    exact Continuous.rpow_const (by fun_prop) fun z ↦ .inl (hb z).1.ne'
  · rw [hF, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact (hb z).2
  · rw [integral_line_main, hs]
    field_simp
    ring

/-- The part of degree `m` in `ε` of `∑_{j ≤ 5} b_j (ε L + c ε² M)^j`. -/
private def planeTerm (b : ℕ → ℂ) (c L M : ℂ) : Fin 6 → ℂ :=
  ![b 0, b 1 * L, b 1 * c * M + b 2 * L ^ 2, b 2 * (2 * c * L * M) + b 3 * L ^ 3,
    b 2 * (c ^ 2 * M ^ 2) + b 3 * (3 * c * L ^ 2 * M) + b 4 * L ^ 4,
    b 3 * (3 * c ^ 2 * L * M ^ 2) + b 4 * (4 * c * L ^ 3 * M) + b 5 * L ^ 5]

/-- The terms of degree at least `6`, divided by `ε⁶`. -/
private def planeRem (b : ℕ → ℂ) (c L M e : ℂ) : ℂ :=
  b 3 * (c ^ 3 * M ^ 3) +
  b 4 * (6 * c ^ 2 * L ^ 2 * M ^ 2 + 4 * c ^ 3 * e * L * M ^ 3 + c ^ 4 * e ^ 2 * M ^ 4) +
  b 5 * (5 * c * L ^ 4 * M + 10 * c ^ 2 * e * L ^ 3 * M ^ 2 + 10 * c ^ 3 * e ^ 2 * L ^ 2 * M ^ 3 +
    5 * c ^ 4 * e ^ 3 * L * M ^ 4 + c ^ 5 * e ^ 4 * M ^ 5)

/-- The Taylor polynomial of order `5`, ordered by the powers of `e`. -/
private theorem sum_range_six_eq (b : ℕ → ℂ) (c L M e : ℂ) :
    ∑ j ∈ Finset.range 6, b j * (e * L + c * e ^ 2 * M) ^ j =
      (∑ m : Fin 6, e ^ (m : ℕ) * planeTerm b c L M m) + e ^ 6 * planeRem b c L M e := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_six, planeTerm, planeRem]
  simp
  ring

/-- The part of degree `m` is homogeneous of degree `m` under rotations. -/
private theorem planeTerm_homogeneous (b : ℕ → ℂ) (c L M ζ : ℂ) (m : Fin 6) :
    planeTerm b c (ζ * L) (ζ ^ 2 * M) m = ζ ^ (m : ℕ) * planeTerm b c L M m := by
  fin_cases m <;> simp [planeTerm] <;> ring

/-- Homogeneous functions of different degrees are orthogonal. -/
private theorem integral_mul_conj_eq_zero {d m n : ℕ} (hm : m < 6) (hn : n < 6) (hmn : m ≠ n)
    {F G : (Fin d → Circle) → ℂ}
    (hF : ∀ (ζ : Circle) z, F ((fun _ ↦ ζ) * z) = (ζ : ℂ) ^ m * F z)
    (hG : ∀ (ζ : Circle) z, G ((fun _ ↦ ζ) * z) = (ζ : ℂ) ^ n * G z) :
    ∫ z, F z * conj (G z) ∂haarT (Fin d) = 0 := by
  set ζ := Circle.exp 1 with hζ
  set I := ∫ z, F z * conj (G z) ∂haarT (Fin d) with hI
  have h : (ζ : ℂ) ^ m * conj ((ζ : ℂ) ^ n) * I = I := by
    conv_rhs => rw [hI, ← integral_mul_left_eq_self _ (fun _ : Fin d ↦ ζ)]
    rw [hI, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hF, hG, map_mul]
    ring
  have hne : (ζ : ℂ) ^ m * conj ((ζ : ℂ) ^ n) ≠ 1 := by
    intro h1
    have h2 : ζ ^ m * (ζ ^ n)⁻¹ = 1 := by
      ext
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow, Circle.coe_pow,
        Circle.coe_one]
      exact h1
    have h3 : Circle.exp ((m : ℝ) - n) = 1 := by
      rw [Circle.exp_sub, div_eq_mul_inv, ← h2, hζ, ← Circle.exp_nsmul, ← Circle.exp_nsmul]
      simp
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h3
    have h4 : |(m : ℝ) - n| ≤ 5 := by
      have hm' : (m : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hm
      have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hn
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m),
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact hmn (by exact_mod_cast hk)
    · have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h4
      nlinarith [Real.pi_gt_three]
  by_contra h0
  exact hne (mul_right_cancel₀ h0 (h.trans (one_mul I).symm))

/-- Pythagoras' theorem in `L²` for a finite orthogonal family of continuous functions. -/
private theorem integral_norm_sq_sum {d : ℕ} {κ : Type*} [Fintype κ]
    (F : κ → (Fin d → Circle) → ℂ) (hF : ∀ i, Continuous (F i))
    (h : ∀ i j, i ≠ j → ∫ z, F i z * conj (F j z) ∂haarT (Fin d) = 0) :
    ∫ z, ‖∑ i, F i z‖ ^ 2 ∂haarT (Fin d) = ∑ i, ∫ z, ‖F i z‖ ^ 2 ∂haarT (Fin d) := by
  have hint : ∀ i j, Integrable (fun z ↦ F i z * conj (F j z)) (haarT (Fin d)) := fun i j ↦
    ((hF i).mul (Complex.continuous_conj.comp (hF j))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← integral_complex_ofReal]
  simp_rw [← integral_complex_ofReal, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_eq_single i (fun j _ hj ↦ h i j hj.symm) (by simp)

/-- The `L²` norm of the term of degree `1`. -/
private theorem integral_norm_sq_linear (a : ℂ) :
    ∫ z : Fin 2 → Circle, ‖a * ((z 0 : ℂ) + z 1)‖ ^ 2 ∂haarT (Fin 2) = 2 * ‖a‖ ^ 2 := by
  have hγ : Function.Injective
      (![Finsupp.single 0 1, Finsupp.single 1 1] : Fin 2 → Fin 2 →₀ ℤ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]
  have h := integral_norm_sq_sum_mono _ hγ ![a, a]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mono_single, zpow_one] at h
  simp_rw [mul_add]
  rw [h, two_mul]

/-- The `L²` norm of the term of degree `2`. -/
private theorem integral_norm_sq_quadratic (α β : ℂ) :
    ∫ z : Fin 2 → Circle, ‖α * (z 0 * z 1) + β * (z 0 : ℂ) ^ 2 + β * (z 1 : ℂ) ^ 2‖ ^ 2
      ∂haarT (Fin 2) = ‖α‖ ^ 2 + 2 * ‖β‖ ^ 2 := by
  have hγ : Function.Injective (![Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 0 2,
      Finsupp.single 1 2] : Fin 3 → Fin 2 →₀ ℤ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]
  have h := integral_norm_sq_sum_mono _ hγ ![α, β, β]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mono_add, mono_single, zpow_ofNat, pow_one] at h
  rw [h]
  ring

/-- `|ε (z₁ + z₂) + c ε² z₁ z₂| ≤ (2 + |c|) |ε|` for `|ε| ≤ 1`. -/
private theorem norm_plane_le (c : ℝ) {ε : ℝ} (hε : |ε| ≤ 1) (z : Fin 2 → Circle) :
    ‖(ε : ℂ) * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ≤ (2 + |c|) * |ε| := by
  have hL : ‖(z 0 : ℂ) + z 1‖ ≤ 2 := (norm_add_le _ _).trans (by norm_num [Circle.norm_coe])
  have hsq : |ε| ^ 2 ≤ |ε| := by nlinarith [abs_nonneg ε]
  calc _ ≤ ‖(ε : ℂ) * ((z 0 : ℂ) + z 1)‖ + ‖(c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ := norm_add_le _ _
    _ = |ε| * ‖(z 0 : ℂ) + z 1‖ + |c| * |ε| ^ 2 := by
      simp [Circle.norm_coe]
    _ ≤ |ε| * 2 + |c| * |ε| := by gcongr
    _ = (2 + |c|) * |ε| := by ring

/-- Uniformly for small `ε`, the Taylor polynomial of `(1 + w)^s` in which the terms of degree
`≥ 6` in `ε` are dropped is bounded and differs from `(1 + w)^s` by `O(ε⁶)`, where
`w = ε (z₁ + z₂) + c ε² z₁ z₂`. -/
private theorem exists_norm_cpow_sub_planeTerm_le (s : ℂ) (c : ℝ) : ∃ E B : ℝ, 0 ≤ E ∧ 0 ≤ B ∧
    ∀ ε : ℝ, |ε| ≤ 1 → (2 + |c|) * |ε| ≤ 1 / 2 → ∀ z : Fin 2 → Circle,
      ‖(1 + (ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1))) ^ s -
          ∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) *
            planeTerm (Ring.choose s) c ((z 0 : ℂ) + z 1) (z 0 * z 1) m‖ ≤ E * |ε| ^ 6 ∧
      ‖∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) *
        planeTerm (Ring.choose s) c ((z 0 : ℂ) + z 1) (z 0 * z 1) m‖ ≤ B := by
  set b : ℕ → ℂ := Ring.choose s
  obtain ⟨C, hC⟩ := exists_norm_one_add_cpow_sub_le s 6
  have hcont : Continuous fun x : ℝ × (Fin 2 → Circle) ↦
      planeRem b c ((x.2 0 : ℂ) + x.2 1) (x.2 0 * x.2 1) x.1 := by
    unfold planeRem
    fun_prop
  have hcont' : Continuous fun x : ℝ × (Fin 2 → Circle) ↦
      ∑ m : Fin 6, (x.1 : ℂ) ^ (m : ℕ) *
        planeTerm b c ((x.2 0 : ℂ) + x.2 1) (x.2 0 * x.2 1) m := by
    simp only [Fin.sum_univ_six, planeTerm, Matrix.cons_val]
    fun_prop
  have hcpt := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Fin 2 → Circle))
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont'.continuousOn
  refine ⟨|C| * (2 + |c|) ^ 6 + |D|, |B|, by positivity, abs_nonneg _, fun ε hε1 hε2 z ↦ ?_⟩
  have hmem : (ε, z) ∈ Icc (-1 : ℝ) 1 ×ˢ (univ : Set (Fin 2 → Circle)) :=
    ⟨abs_le.1 hε1, mem_univ _⟩
  refine ⟨?_, (hB _ hmem).trans (le_abs_self B)⟩
  set L : ℂ := (z 0 : ℂ) + z 1
  set M : ℂ := (z 0 : ℂ) * z 1
  set w : ℂ := ε * L + c * ε ^ 2 * M with hw
  have hwK : ‖w‖ ≤ (2 + |c|) * |ε| := norm_plane_le c hε1 z
  have hT : ∑ j ∈ Finset.range 6, b j * w ^ j =
      (∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) * planeTerm b c L M m) +
        (ε : ℂ) ^ 6 * planeRem b c L M ε := by
    rw [hw, sum_range_six_eq]
  have h1 : ‖(1 + w) ^ s - ∑ j ∈ Finset.range 6, b j * w ^ j‖ ≤
      |C| * (2 + |c|) ^ 6 * |ε| ^ 6 := by
    refine (hC w (hwK.trans hε2)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) hwK 6)
      (by positivity) (abs_nonneg _)
  have h2 : ‖(ε : ℂ) ^ 6 * planeRem b c L M ε‖ ≤ |D| * |ε| ^ 6 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hD _ hmem).trans (le_abs_self D))
      (pow_nonneg (abs_nonneg ε) 6)
  have e : (1 + w) ^ s - ∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) * planeTerm b c L M m =
      ((1 + w) ^ s - ∑ j ∈ Finset.range 6, b j * w ^ j) +
        (ε : ℂ) ^ 6 * planeRem b c L M ε := by
    rw [hT]
    ring
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The uniform estimate in the proof of Lemma 2.4: up to `O(ε⁶)`, `|1 + w|^q` is the square of
the Taylor polynomial of `(1 + w)^{q/2}` in which the terms of degree `≥ 6` in `ε` are dropped. -/
private theorem exists_plane_bound (q c : ℝ) : ∃ E : ℝ, ∀ᶠ ε : ℝ in 𝓝 0,
    ∀ z : Fin 2 → Circle,
      0 < ‖1 + ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ∧
      |‖1 + ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ^ q -
        ‖∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) * planeTerm (Ring.choose ((q / 2 : ℝ) : ℂ)) c
          ((z 0 : ℂ) + z 1) (z 0 * z 1) m‖ ^ 2| ≤ E * |ε| ^ 6 := by
  obtain ⟨E, B, hE, hB, h⟩ := exists_norm_cpow_sub_planeTerm_le ((q / 2 : ℝ) : ℂ) c
  refine ⟨E * (2 * B + E), ?_⟩
  filter_upwards [eventually_abs_le (2 + |c|)] with ε ⟨hε1, hε2⟩ z
  obtain ⟨hXA, hAB⟩ := h ε hε1 hε2 z
  have hw : ‖(ε : ℂ) * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ≤ 1 / 2 :=
    (norm_plane_le c hε1 z).trans hε2
  simp only [add_assoc (1 : ℂ)]
  set w : ℂ := ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)
  have hpos : 0 < ‖1 + w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-w)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  refine ⟨hpos, ?_⟩
  set X : ℂ := (1 + w) ^ ((q / 2 : ℝ) : ℂ) with hX
  set A : ℂ := ∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) *
    planeTerm (Ring.choose ((q / 2 : ℝ) : ℂ)) c ((z 0 : ℂ) + z 1) (z 0 * z 1) m
  have hXq : ‖1 + w‖ ^ q = ‖X‖ ^ 2 := by
    rw [hX, Complex.norm_cpow_real, ← Real.rpow_mul_natCast (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hXA' : ‖X - A‖ ≤ E :=
    hXA.trans (mul_le_of_le_one_right hE (pow_le_one₀ (abs_nonneg _) hε1))
  have hXB : ‖X‖ + ‖A‖ ≤ 2 * B + E := by
    linarith [norm_sub_norm_le X A]
  rw [hXq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg X) (norm_nonneg A))]
  calc (‖X‖ + ‖A‖) * |‖X‖ - ‖A‖| ≤ (2 * B + E) * (E * |ε| ^ 6) :=
        mul_le_mul hXB ((abs_norm_sub_norm_le X A).trans hXA) (abs_nonneg _) (by positivity)
    _ = E * (2 * B + E) * |ε| ^ 6 := by ring

/-- The integral of the square of the main term in the proof of Lemma 2.4. -/
private theorem exists_integral_plane_main (q c : ℝ) : ∃ N : Fin 3 → ℝ, ∀ ε : ℝ,
    ∫ z : Fin 2 → Circle, ‖∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) *
        planeTerm (Ring.choose ((q / 2 : ℝ) : ℂ)) c ((z 0 : ℂ) + z 1) (z 0 * z 1) m‖ ^ 2
        ∂haarT (Fin 2) =
      1 + q ^ 2 / 2 * ε ^ 2 + q ^ 2 / 4 * ((c + q / 2 - 1) ^ 2 + (q - 2) ^ 2 / 8) * ε ^ 4 +
        ε ^ 6 * (N 0 + N 1 * ε ^ 2 + N 2 * ε ^ 4) := by
  set b : ℕ → ℂ := Ring.choose ((q / 2 : ℝ) : ℂ) with hb
  set P : Fin 6 → (Fin 2 → Circle) → ℂ :=
    fun m z ↦ planeTerm b c ((z 0 : ℂ) + z 1) (z 0 * z 1) m with hP
  have hPc : ∀ m, Continuous (P m) := by
    intro m
    fin_cases m <;> simp only [hP, planeTerm, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  have hPh : ∀ (m : Fin 6) (ζ : Circle) z, P m ((fun _ ↦ ζ) * z) = (ζ : ℂ) ^ (m : ℕ) * P m z := by
    intro m ζ z
    simp only [hP, ← planeTerm_homogeneous, Pi.mul_apply, Circle.coe_mul]
    congr 1 <;> ring
  set N : Fin 6 → ℝ := fun m ↦ ∫ z, ‖P m z‖ ^ 2 ∂haarT (Fin 2) with hN
  refine ⟨![N 3, N 4, N 5], fun ε ↦ ?_⟩
  have hsum : ∫ z, ‖∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) * P m z‖ ^ 2 ∂haarT (Fin 2) =
      ∑ m : Fin 6, (ε ^ (m : ℕ)) ^ 2 * N m := by
    rw [integral_norm_sq_sum (fun (m : Fin 6) z ↦ (ε : ℂ) ^ (m : ℕ) * P m z)
      (fun (m : Fin 6) ↦ continuous_const.mul (hPc m))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [hN, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rw [integral_const_mul, ← pow_mul |ε|, mul_comm (m : ℕ), pow_mul |ε|, sq_abs, ← pow_mul,
        ← pow_mul, mul_comm 2]
    · intro i j hij
      have h := integral_mul_conj_eq_zero i.isLt j.isLt (Fin.val_injective.ne hij) (hPh i) (hPh j)
      simp only [map_mul, mul_mul_mul_comm _ (P i _), integral_const_mul, h, mul_zero]
  have hb1 : b 1 = ((q / 2 : ℝ) : ℂ) := Ring.choose_one_right _
  have hb2 : b 2 = ((q / 2 * (q / 2 - 1) / 2 : ℝ) : ℂ) := by
    rw [hb, choose_two_complex]
    push_cast
    ring
  have h0 : N 0 = 1 := by
    simp [hN, hP, planeTerm, hb]
  have h1 : N 1 = q ^ 2 / 2 := by
    have h : N 1 = 2 * ‖b 1‖ ^ 2 := integral_norm_sq_linear (b 1)
    rw [h, hb1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : N 2 = q ^ 2 / 4 * ((c + q / 2 - 1) ^ 2 + (q - 2) ^ 2 / 8) := by
    have h : N 2 = ‖b 1 * c + 2 * b 2‖ ^ 2 + 2 * ‖b 2‖ ^ 2 := by
      rw [← integral_norm_sq_quadratic]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [hP, planeTerm, Matrix.cons_val]
      congr 2
      ring
    have e : b 1 * c + 2 * b 2 = ((q / 2 * (c + q / 2 - 1) : ℝ) : ℂ) := by
      rw [hb1, hb2]
      push_cast
      ring
    rw [h, e, hb2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    ring
  rw [hsum]
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2,
    Matrix.cons_val]
  simp only [show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl]
  ring

/-- Lemma 2.3 for `p = ∞`, where `c_∞ = -1`. -/
private theorem lemma_2_3_top : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin 1 → Circle ↦
        ((2 / (∞ : ℝ≥0∞).toReal - 1 : ℝ) : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)) ∞
        (haarT (Fin 1)) <
      eLpNorm (fun z : Fin 1 → Circle ↦ 1 + ε * (z 0 : ℂ)) ∞ (haarT (Fin 1)) := by
  have h23 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 2 / 3 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [h23, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
  have hc : ((2 / (∞ : ℝ≥0∞).toReal - 1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by simp
  rw [hc]
  have hle : eLpNorm (fun z : Fin 1 → Circle ↦
      ((-1 : ℝ) : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)) ∞ (haarT (Fin 1)) ≤
      ENNReal.ofReal (√(1 + 4 * ε ^ 2)) := by
    rw [eLpNorm_exponent_top (Continuous.aestronglyMeasurable (by fun_prop))]
    refine (eLpNormEssSup_le_of_ae_bound (C := √(1 + 4 * ε ^ 2))
      (.of_forall fun z ↦ Real.le_sqrt_of_sq_le ?_))
    rw [norm_sq_line]
    have hy : ((z 0 : ℂ) ^ 2).re ≥ -1 :=
      (abs_le.1 ((Complex.abs_re_le_norm _).trans (by simp : ‖(z 0 : ℂ) ^ 2‖ ≤ 1))).1
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg ε)]
  have hcont : Continuous fun z : Fin 1 → Circle ↦ 1 + ε * (z 0 : ℂ) := by fun_prop
  have hge := enorm_le_eLpNorm_top hcont 1
  have h1 : ‖1 + (ε : ℂ) * (((1 : Fin 1 → Circle) 0 : Circle) : ℂ)‖ₑ = ENNReal.ofReal (1 + ε) := by
    rw [← ofReal_norm, Pi.one_apply, Circle.coe_one, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
  rw [h1] at hge
  refine hle.trans_lt (lt_of_lt_of_le ?_ hge)
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), Real.sqrt_lt' (by positivity)]
  nlinarith

/-- **Lemma 2.3.** With `c_p = 2/p - 1`, for every small `ε > 0`,
`‖c_p ε z̄ + 1 + ε z‖_p < ‖1 + ε z‖_p`. For `p = ∞` the value of `2 / p.toReal` is `0`. -/
theorem lemma_2_3 (hp : 1 ≤ p) (hp2 : p ≠ 2) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin 1 → Circle ↦
        ((2 / p.toReal - 1 : ℝ) : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)) p (haarT (Fin 1)) <
      eLpNorm (fun z : Fin 1 → Circle ↦ 1 + ε * (z 0 : ℂ)) p (haarT (Fin 1)) := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · exact lemma_2_3_top
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq2 : p.toReal ≠ 2 := fun h ↦ hp2 (by
    rw [← ENNReal.ofReal_toReal hpt, h, ENNReal.ofReal_ofNat])
  set q := p.toReal
  have hq0 : q ≠ 0 := by positivity
  set c : ℝ := 2 / q - 1 with hc
  have h1 := integral_norm_rpow_line hq0 c
  have h0 := integral_norm_rpow_line hq0 0
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at h0
  have hneg : -((q - 2) ^ 2 / 4) < 0 :=
    neg_neg_of_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hq2)) (by norm_num))
  have key := eventually_neg_of_isBigO (m := 3) (n := 2)
    (f := fun ε : ℝ ↦ (∫ z : Fin 1 → Circle,
        ‖(c : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)‖ ^ q ∂haarT (Fin 1)) -
      ∫ z : Fin 1 → Circle, ‖1 + ε * (z 0 : ℂ)‖ ^ q ∂haarT (Fin 1)) hneg (by norm_num)
    ((h1.sub h0).congr_left fun ε ↦ by
      rw [hc]
      field_simp
      ring)
  filter_upwards [key] with ε hε
  exact eLpNorm_lt_of_integral_lt hp hpt (by fun_prop) (by fun_prop) (sub_neg.1 hε)

/-- The expansion in the proof of Lemma 2.4. -/
theorem integral_norm_rpow_plane (q c : ℝ) :
    (fun ε : ℝ ↦ ∫ z : Fin 2 → Circle,
        ‖1 + ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ^ q ∂haarT (Fin 2) -
          (1 + q ^ 2 / 2 * ε ^ 2 +
            q ^ 2 / 4 * ((c + q / 2 - 1) ^ 2 + (q - 2) ^ 2 / 8) * ε ^ 4))
      =O[𝓝 0] fun ε ↦ ε ^ 6 := by
  obtain ⟨E, hE⟩ := exists_plane_bound q c
  obtain ⟨N, hN⟩ := exists_integral_plane_main q c
  set A : ℝ → (Fin 2 → Circle) → ℝ := fun ε z ↦ ‖∑ m : Fin 6, (ε : ℂ) ^ (m : ℕ) *
    planeTerm (Ring.choose ((q / 2 : ℝ) : ℂ)) c ((z 0 : ℂ) + z 1) (z 0 * z 1) m‖ ^ 2 with hA
  have h1 : (fun ε : ℝ ↦ ∫ z : Fin 2 → Circle,
      ‖1 + ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ^ q ∂haarT (Fin 2) -
        ∫ z, A ε z ∂haarT (Fin 2)) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    refine isBigO_integral_sub (C := E) (M := A) (hE.mono fun ε hε ↦ ?_)
    refine ⟨Continuous.rpow_const (by fun_prop) fun z ↦ .inl (hε z).1.ne', ?_, fun z ↦ ?_, rfl⟩
    · simp only [hA, Fin.sum_univ_six, planeTerm, Matrix.cons_val]
      fun_prop
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      exact (hε z).2
  have h2 : (fun ε : ℝ ↦ ε ^ 6 * (N 0 + N 1 * ε ^ 2 + N 2 * ε ^ 4))
      =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    have h : (fun ε : ℝ ↦ N 0 + N 1 * ε ^ 2 + N 2 * ε ^ 4) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (Continuous.tendsto (by fun_prop) (0 : ℝ)).isBigO_one ℝ
    simpa using (isBigO_refl (fun ε : ℝ ↦ ε ^ 6) (𝓝 0)).mul h
  refine (h1.add h2).congr_left fun ε ↦ ?_
  simp only [hA]
  rw [hN]
  ring

/-- **Lemma 2.4**, (2.5). With `c_p = 1 - p/2`, for every small `ε > 0`,
`‖1 + ε (z₁ + z₂) + c_p ε² z₁ z₂‖_p < ‖1 + ε (z₁ + z₂)‖_p`. -/
theorem lemma_2_4 (hp : 1 ≤ p) (hp2 : p ≠ 2) (hpt : p ≠ ∞) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin 2 → Circle ↦ 1 + ε * ((z 0 : ℂ) + z 1) +
        ((1 - p.toReal / 2 : ℝ) : ℂ) * ε ^ 2 * (z 0 * z 1)) p (haarT (Fin 2)) <
      eLpNorm (fun z : Fin 2 → Circle ↦ 1 + ε * ((z 0 : ℂ) + z 1)) p (haarT (Fin 2)) := by
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq2 : p.toReal ≠ 2 := fun h ↦ hp2 (by
    rw [← ENNReal.ofReal_toReal hpt, h, ENNReal.ofReal_ofNat])
  set q := p.toReal
  set c : ℝ := 1 - q / 2 with hc
  have h1 := integral_norm_rpow_plane q c
  have h0 := integral_norm_rpow_plane q 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  have hneg : -(q ^ 2 / 4 * (q / 2 - 1) ^ 2) < 0 :=
    neg_neg_of_pos (mul_pos (div_pos (pow_pos (by linarith) 2) (by norm_num))
      (sq_pos_of_ne_zero fun h ↦ hq2 (by linarith)))
  have key := eventually_neg_of_isBigO (m := 6) (n := 4)
    (f := fun ε : ℝ ↦ (∫ z : Fin 2 → Circle,
        ‖1 + ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ^ q ∂haarT (Fin 2)) -
      ∫ z : Fin 2 → Circle, ‖1 + ε * ((z 0 : ℂ) + z 1)‖ ^ q ∂haarT (Fin 2)) hneg (by norm_num)
    ((h1.sub h0).congr_left fun ε ↦ by
      rw [hc]
      ring)
  filter_upwards [key] with ε hε
  exact eLpNorm_lt_of_integral_lt hp hpt (by fun_prop) (by fun_prop) (sub_neg.1 hε)

/-- **Lemma 2.4**, (2.6), with the values `2√2` and `3` of the two norms. -/
theorem lemma_2_4_top :
    eLpNorm (fun z : Fin 2 → Circle ↦ 1 + (z 0 : ℂ) + z 1 - z 0 * z 1) ∞ (haarT (Fin 2)) =
        ENNReal.ofReal (2 * √2) ∧
      eLpNorm (fun z : Fin 2 → Circle ↦ 1 + (z 0 : ℂ) + z 1) ∞ (haarT (Fin 2)) = 3 := by
  have hf : Continuous fun z : Fin 2 → Circle ↦ 1 + (z 0 : ℂ) + z 1 - z 0 * z 1 := by fun_prop
  have hg : Continuous fun z : Fin 2 → Circle ↦ 1 + (z 0 : ℂ) + z 1 := by fun_prop
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun z ↦ ?_)
    have h : 1 + (z 0 : ℂ) + z 1 - z 0 * z 1 = (1 + (z 1 : ℂ)) + z 0 * (1 - z 1) := by ring
    have hsum := parallelogram_law_with_norm ℝ (1 : ℂ) (z 1 : ℂ)
    rw [norm_one, Circle.norm_coe] at hsum
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [sq_nonneg (‖1 + (z 1 : ℂ)‖ - ‖1 - (z 1 : ℂ)‖), Real.sqrt_nonneg 2,
      norm_nonneg (1 + (z 1 : ℂ)), norm_nonneg (1 - (z 1 : ℂ))]
  · let i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
    refine le_of_eq_of_le ?_ (enorm_le_eLpNorm_top hf fun _ ↦ i)
    have h : 1 + Complex.I + Complex.I - Complex.I * Complex.I = 2 * (1 + Complex.I) := by
      linear_combination -Complex.I_mul_I
    have h1 : ‖1 + Complex.I‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [← ofReal_norm]
    change _ = ENNReal.ofReal ‖1 + Complex.I + Complex.I - Complex.I * Complex.I‖
    rw [h, norm_mul, h1, RCLike.norm_ofNat]
  · rw [eLpNorm_exponent_top hg.aestronglyMeasurable, ← ENNReal.ofReal_ofNat 3]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun z ↦ (norm_add₃_le).trans_eq ?_)
    rw [norm_one, Circle.norm_coe, Circle.norm_coe]
    norm_num
  · refine le_of_eq_of_le ?_ (enorm_le_eLpNorm_top hg 1)
    have h : (1 : ℂ) + 1 + 1 = 3 := by norm_num
    rw [← ofReal_norm]
    change _ = ENNReal.ofReal ‖(1 : ℂ) + 1 + 1‖
    rw [h, RCLike.norm_ofNat, ENNReal.ofReal_ofNat]

end IdempotentHardy
