/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.InfiniteTorus

/-!
# Hardy spaces of Dirichlet series: the Bohr correspondence and Corollary 4.2

The Dirichlet polynomial `f` and its Bohr lift `Bf` are related by `(Bf)(φ_t) = f(it)`, where
`φ_t = (p_j^{-it})_j` is a flow on `𝕋^∞`. The time averages of a continuous function along this flow
converge to its integral, which gives the isometry for `p < ∞`. For `p = ∞` one also uses that a
polynomial is bounded on the closed polydisc by its supremum on the torus.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public noncomputable section

namespace IdempotentHardy

/-! ### Factorization into primes -/

/-- The entries of `primeIndex n` are the exponents of the primes in `n`. -/
private theorem primeIndex_apply (n : ℕ+) (i : ℕ) :
    primeIndex n i = ((n : ℕ).factorization (Nat.nth Nat.Prime i) : ℤ) :=
  rfl

/-- Placing the entry `i` of `α(n)` at the `i`-th prime gives the factorization of `n`. -/
private theorem mapDomain_primeIndex (n : ℕ+) :
    (primeIndex n).mapDomain (Nat.nth Nat.Prime) =
      (n : ℕ).factorization.mapRange (↑) Nat.cast_zero := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  ext q
  by_cases hq : q.Prime
  · obtain ⟨i, rfl⟩ : q ∈ range (Nat.nth Nat.Prime) := by
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact hq
    rw [Finsupp.mapDomain_apply_of_injective hinj, primeIndex_apply, Finsupp.mapRange_apply]
  · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.mapRange_apply,
      Nat.factorization_eq_zero_of_not_prime _ hq, Nat.cast_zero]
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact hq

/-- `α(n)` runs through `ℕ₀^(∞)` when `n` runs through the positive integers. -/
private theorem range_primeIndex : range primeIndex = cone ℕ := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  refine Subset.antisymm ?_ fun α hα ↦ ?_
  · rintro _ ⟨n, rfl⟩ i
    rw [primeIndex_apply]
    exact Int.natCast_nonneg _
  set g : ℕ →₀ ℕ := (α.mapRange Int.toNat Int.toNat_zero).mapDomain (Nat.nth Nat.Prime) with hg
  have hprime : ∀ q ∈ g.support, q.Prime := fun q hq ↦ by
    classical
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    exact Nat.prime_nth_prime i
  have hpos : 0 < g.prod (· ^ ·) :=
    Finset.prod_pos fun q hq ↦ pow_pos (hprime q hq).pos _
  let n : ℕ+ := ⟨_, hpos⟩
  refine ⟨n, Finsupp.ext fun i ↦ ?_⟩
  rw [primeIndex_apply, show (n : ℕ) = g.prod (· ^ ·) from rfl,
    Nat.factorization_prod_pow_eq_self hprime, hg,
    Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapRange_apply,
    Int.toNat_of_nonneg (hα i)]

/-! ### The flow `t ↦ (p_j^{-it})_j` on `𝕋^∞` -/

/-- The point `(p_j^{-it})_j` of `𝕋^∞`. -/
private def flow (t : ℝ) : ℕ → Circle :=
  fun i ↦ Circle.exp (-(t * Real.log (Nat.nth Nat.Prime i)))

/-- The frequency `∑ α_j log p_j` of the monomial `z^α` along the flow. -/
private def logFreq (α : ℕ →₀ ℤ) : ℝ := α.sum fun i k ↦ k * Real.log (Nat.nth Nat.Prime i)

/-- The flow is continuous. -/
private theorem continuous_flow : Continuous flow :=
  continuous_pi fun _ ↦ Circle.exp.continuous.comp (continuous_id.mul continuous_const).neg

/-- Along the flow the monomial `z^α` is the exponential of frequency `logFreq α`. -/
private theorem mono_flow (α : ℕ →₀ ℤ) (t : ℝ) :
    mono α (flow t) = Complex.exp (-(logFreq α * Complex.I) * t) := by
  rw [mono, logFreq, Finsupp.sum, Finsupp.prod]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [flow, Circle.coe_exp, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- The frequency of the monomial `z^{α(n)}` is `log n`. -/
private theorem logFreq_primeIndex (n : ℕ+) : logFreq (primeIndex n) = Real.log (n : ℕ) := by
  have h : logFreq (primeIndex n) =
      ((primeIndex n).mapDomain (Nat.nth Nat.Prime)).sum fun q k ↦ (k : ℝ) * Real.log q :=
    (Finsupp.sum_mapDomain_index_inj (f := Nat.nth Nat.Prime) (s := primeIndex n)
      (h := fun q (k : ℤ) ↦ (k : ℝ) * Real.log q)
      (Nat.nth_injective Nat.infinite_setOfPred_prime)).symm
  rw [h, mapDomain_primeIndex, Finsupp.sum_mapRange_index fun _ ↦ by simp,
    Real.log_nat_eq_sum_factorization]
  simp

/-- Unique factorization: the frequencies `∑ α_j log p_j` of the nontrivial monomials are not
zero. -/
private theorem logFreq_ne_zero {α : ℕ →₀ ℤ} (hα : α ≠ 0) : logFreq α ≠ 0 := by
  intro h
  have hcone : ∀ β : ℕ →₀ ℤ, β.mapRange (fun k ↦ (k.toNat : ℤ)) rfl ∈ range primeIndex := by
    intro β
    rw [range_primeIndex]
    exact fun i ↦ Int.natCast_nonneg _
  obtain ⟨n, hn⟩ := hcone α
  obtain ⟨m, hm⟩ := hcone (-α)
  have hsub : α = primeIndex n - primeIndex m := by
    ext i
    rw [Finsupp.sub_apply, hn, hm, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      Finsupp.neg_apply, Int.toNat_sub_toNat_neg]
  have hadd : logFreq (primeIndex n) = logFreq α + logFreq (primeIndex m) := by
    rw [show primeIndex n = α + primeIndex m by rw [hsub, sub_add_cancel]]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by push_cast; ring
  rw [h, zero_add, logFreq_primeIndex, logFreq_primeIndex] at hadd
  have hnm : (n : ℕ) = (m : ℕ) := by
    exact_mod_cast Real.log_injOn_pos (mem_Ioi.2 (by exact_mod_cast n.pos))
      (mem_Ioi.2 (by exact_mod_cast m.pos)) hadd
  rw [PNat.coe_inj] at hnm
  exact hα (by rw [hsub, hnm, sub_self])

/-- The Bohr lift of `∑ a_n n^{-s}` is `∑ a_n z^{α(n)}`. -/
private theorem trigPoly_bohrLift (a : ℕ+ →₀ ℂ) (z : ℕ → Circle) :
    trigPoly (bohrLift a) z = a.sum fun n c ↦ c * mono (primeIndex n) z := by
  rw [trigPoly, bohrLift, Finsupp.sum_mapDomain_index]
  · simp
  · intro α b c
    exact add_mul _ _ _

/-- `(Bf)(φ_t) = f(it)`. -/
private theorem trigPoly_bohrLift_flow (a : ℕ+ →₀ ℂ) (t : ℝ) :
    trigPoly (bohrLift a) (flow t) = dirichletPoly a (t * Complex.I) := by
  rw [trigPoly_bohrLift, dirichletPoly]
  refine Finsupp.sum_congr fun n _ ↦ ?_
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.pos.ne'
  rw [mono_flow, logFreq_primeIndex, Complex.cpow_def_of_ne_zero hn, ← Complex.natCast_log]
  congr 2
  ring

/-! ### Equidistribution of the flow -/

/-- The average of `F` along the flow over the times in `[-T, T]`. -/
private def timeAvg (F : (ℕ → Circle) → ℂ) (T : ℝ) : ℂ :=
  (2 * T)⁻¹ • ∫ t in (-T)..T, F (flow t)

/-- The time averages of a monomial along the flow converge to its integral. -/
private theorem tendsto_timeAvg_mono (α : ℕ →₀ ℤ) :
    Tendsto (timeAvg (mono α)) atTop (𝓝 (∫ z, mono α z ∂haarT ℕ)) := by
  classical
  rw [integral_mono]
  split_ifs with hα
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with T hT
    have h1 : ∀ t, mono α (flow t) = 1 := fun t ↦ by rw [hα, mono_zero]
    simp only [timeAvg, h1, intervalIntegral.integral_const, sub_neg_eq_add, smul_smul,
      ← two_mul]
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  set c : ℂ := -(logFreq α * Complex.I) with hc
  have hc0 : c ≠ 0 := by simp [hc, logFreq_ne_zero hα]
  have hcre : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1 := fun x ↦ by
    rw [Complex.norm_exp]
    simp [hc]
  have hbound : ∀ᶠ T : ℝ in atTop, ‖timeAvg (mono α) T‖ ≤ ‖c‖⁻¹ * T⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [timeAvg, mono_flow, ← hc]
    rw [integral_exp_mul_complex hc0, norm_smul, norm_div, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖Complex.exp (c * (T : ℝ)) - Complex.exp (c * (-T : ℝ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [hcre, hcre]; norm_num)
    calc _ ≤ (2 * T)⁻¹ * (2 / ‖c‖) := by gcongr
      _ = ‖c‖⁻¹ * T⁻¹ := by field_simp
  refine squeeze_zero_norm' hbound ?_
  simpa using tendsto_inv_atTop_zero.const_mul ‖c‖⁻¹

/-- A continuous function is integrable along the flow on every bounded interval of times. -/
private theorem intervalIntegrable_flow {F : (ℕ → Circle) → ℂ} (hF : Continuous F) (T : ℝ) :
    IntervalIntegrable (fun t ↦ F (flow t)) volume (-T) T :=
  (hF.comp continuous_flow).intervalIntegrable _ _

/-- The time averages of a polynomial along the flow converge to its integral. -/
private theorem tendsto_timeAvg_trigPoly (c : (ℕ →₀ ℤ) →₀ ℂ) :
    Tendsto (timeAvg (trigPoly c)) atTop (𝓝 (∫ z, trigPoly c z ∂haarT ℕ)) := by
  have hint : ∫ z, trigPoly c z ∂haarT ℕ = ∑ α ∈ c.support, c α * ∫ z, mono α z ∂haarT ℕ := by
    simp only [trigPoly, Finsupp.sum]
    rw [integral_finsetSum _ fun α _ ↦ ?_]
    · simp only [integral_const_mul]
    · exact ((continuous_mono α).const_smul (c α)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have havg : timeAvg (trigPoly c) = fun T ↦ ∑ α ∈ c.support, c α * timeAvg (mono α) T := by
    funext T
    simp only [timeAvg, trigPoly, Finsupp.sum]
    rw [intervalIntegral.integral_finsetSum
      (f := fun α t ↦ c α * mono α (flow t))
      fun α _ ↦ intervalIntegrable_flow (continuous_const.mul (continuous_mono α)) T,
      Finset.smul_sum]
    simp only [intervalIntegral.integral_const_mul, mul_smul_comm]
  rw [hint, havg]
  exact tendsto_finsetSum _ fun α _ ↦ (tendsto_timeAvg_mono α).const_mul _

/-- The time averages of a continuous function along the flow converge to its integral. -/
private theorem tendsto_timeAvg {F : (ℕ → Circle) → ℂ} (hF : Continuous F) :
    Tendsto (timeAvg F) atTop (𝓝 (∫ z, F z ∂haarT ℕ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc⟩ := exists_trigPoly_near hF (show 0 < ε / 4 by positivity)
  have hint : ∀ G : (ℕ → Circle) → ℂ, Continuous G → Integrable G (haarT ℕ) := fun G hG ↦
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : dist (∫ z, F z ∂haarT ℕ) (∫ z, trigPoly c z ∂haarT ℕ) ≤ ε / 4 := by
    rw [dist_eq_norm, ← integral_sub (hint _ hF) (hint _ (continuous_trigPoly c))]
    refine (norm_integral_le_of_norm_le_const (C := ε / 4)
      (.of_forall fun z ↦ (hc z).le)).trans_eq ?_
    simp
  filter_upwards [eventually_gt_atTop 0,
    Metric.tendsto_nhds.1 (tendsto_timeAvg_trigPoly c) (ε / 4) (by positivity)] with T hT h2
  have h3 : dist (timeAvg F T) (timeAvg (trigPoly c) T) ≤ ε / 4 := by
    rw [dist_eq_norm, timeAvg, timeAvg, ← smul_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_flow hF T)
        (intervalIntegrable_flow (continuous_trigPoly c) T), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / 4) fun t _ ↦ (hc (flow t)).le) (by positivity)).trans_eq ?_
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    field_simp
  have h4 := dist_triangle4 (timeAvg F T) (timeAvg (trigPoly c) T)
    (∫ z, trigPoly c z ∂haarT ℕ) (∫ z, F z ∂haarT ℕ)
  rw [dist_comm (∫ z, trigPoly c z ∂haarT ℕ)] at h4
  linarith

/-! ### The polydisc -/

/-
Adapted from `supNorm_le_of_forall_torus` in MR2811605, `BohnenblustHille/Polydisc.lean`.
-/
/-- A bound for a polynomial on the torus holds on the closed polydisc. -/
private theorem norm_eval_le_of_forall_torus (P : MvPolynomial ℕ ℂ) {M : ℝ}
    (h : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ = 1) → ‖MvPolynomial.eval z P‖ ≤ M) {z : ℕ → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) : ‖MvPolynomial.eval z P‖ ≤ M := by
  classical
  have key (S : Finset ℕ) : ∀ z : ℕ → ℂ, (∀ i, ‖z i‖ ≤ 1) → (∀ i ∉ S, ‖z i‖ = 1) →
      ‖MvPolynomial.eval z P‖ ≤ M := by
    induction S using Finset.induction_on with
    | empty => exact fun z _ hz ↦ h z fun i ↦ hz i (Finset.notMem_empty i)
    | insert j S hj ih =>
      intro z hz1 hz2
      have hd : Differentiable ℂ fun w ↦ MvPolynomial.eval (Function.update z j w) P := by
        simp_rw [MvPolynomial.eval_eq]
        refine Differentiable.fun_sum fun α _ ↦ (differentiable_const _).mul ?_
        refine Differentiable.fun_finsetProd fun i _ ↦ Differentiable.pow ?_ _
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
      have := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
        Metric.isBounded_ball hd.diffContOnCl (C := M) (fun w hw ↦ ?_) (z := z j) ?_
      · simpa using this
      · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
        refine ih _ (fun i ↦ ?_) fun i hi ↦ ?_
        · by_cases hij : i = j
          · subst hij; simp [hw]
          · simpa [Function.update_of_ne hij] using hz1 i
        · by_cases hij : i = j
          · subst hij; simp [hw]
          · simpa [Function.update_of_ne hij] using hz2 i (by simp [hij, hi])
      · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
        exact hz1 j
  let w : ℕ → ℂ := fun i ↦ if i ∈ P.vars then z i else 1
  have hw : MvPolynomial.eval z P = MvPolynomial.eval w P :=
    MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ by simp [w, hi]) rfl
  rw [hw]
  refine key P.vars w (fun i ↦ ?_) fun i hi ↦ by simp [w, hi]
  by_cases hi : i ∈ P.vars
  · simpa [w, hi] using hz i
  · simp [w, hi]

/-- `n^{-s} = ∏_j (p_j^{-s})^{α_j}`: the map `n ↦ n^{-s}` is completely multiplicative. -/
private theorem prod_cpow_primeIndex (n : ℕ+) (s : ℂ) :
    ((primeIndex n).support.prod fun i ↦
      ((Nat.nth Nat.Prime i : ℂ) ^ (-s)) ^ (primeIndex n i).toNat) = ((n : ℕ) : ℂ) ^ (-s) := by
  have hcast : ∀ (u : Finset ℕ) (f : ℕ → ℕ),
      ((∏ i ∈ u, f i : ℕ) : ℂ) ^ (-s) = ∏ i ∈ u, (f i : ℂ) ^ (-s) := by
    intro u f
    induction u using Finset.cons_induction with
    | empty => simp
    | cons a u ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul, Complex.natCast_mul_cpow, ih]
  have hn : (n : ℕ) = ∏ i ∈ (primeIndex n).support,
      Nat.nth Nat.Prime i ^ (primeIndex n i).toNat := by
    have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
    have h := congrArg (fun f : ℕ →₀ ℤ ↦ f.prod fun q k ↦ q ^ k.toNat) (mapDomain_primeIndex n)
    rw [Finsupp.prod_mapDomain_index_inj hinj,
      Finsupp.prod_mapRange_index fun _ ↦ by simp] at h
    simp only [Int.toNat_natCast] at h
    exact (Nat.prod_factorization_pow_eq_self n.pos.ne').symm.trans h.symm
  conv_rhs => rw [hn, hcast]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow, ← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]

/-- `sup_{Re s > 0} |f(s)| ≤ ‖Bf‖_∞`. -/
private theorem norm_dirichletPoly_le (a : ℕ+ →₀ ℂ) {s : ℂ} (hs : 0 ≤ s.re) {M : ℝ}
    (hM : ∀ z : ℕ → Circle, ‖trigPoly (bohrLift a) z‖ ≤ M) : ‖dirichletPoly a s‖ ≤ M := by
  set P : MvPolynomial ℕ ℂ := ∑ n ∈ a.support, MvPolynomial.C (a n) *
    ∏ i ∈ (primeIndex n).support, MvPolynomial.X i ^ (primeIndex n i).toNat with hP
  have heval : ∀ w : ℕ → ℂ, MvPolynomial.eval w P =
      ∑ n ∈ a.support, a n * ∏ i ∈ (primeIndex n).support, w i ^ (primeIndex n i).toNat := by
    intro w
    simp [hP]
  have h1 : MvPolynomial.eval (fun i ↦ (Nat.nth Nat.Prime i : ℂ) ^ (-s)) P =
      dirichletPoly a s := by
    rw [heval, dirichletPoly, Finsupp.sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [prod_cpow_primeIndex]
  rw [← h1]
  refine norm_eval_le_of_forall_torus P (fun z hz ↦ ?_) fun i ↦ ?_
  · let w : ℕ → Circle := fun i ↦ ⟨z i, mem_sphere_zero_iff_norm.2 (hz i)⟩
    refine le_of_eq_of_le (congrArg _ ?_) (hM w)
    rw [heval, trigPoly_bohrLift, Finsupp.sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
  · have hp := Nat.prime_nth_prime i
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by simpa using hs)

/-! ### The Bohr correspondence -/

/-- The Bohr correspondence is an isometry, `1 ≤ p < ∞`: the Besicovitch means converge to the norm
in `L^p(𝕋^∞)` of the Bohr lift. -/
theorem tendsto_besicovitchMean {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (a : ℕ+ →₀ ℂ) :
    Tendsto (besicovitchMean p.toReal a) atTop
      (𝓝 ((eLpNorm (trigPoly (bohrLift a)) p (haarT ℕ)).toReal ^ p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set P := trigPoly (bohrLift a) with hP
  have hPc : Continuous P := continuous_trigPoly _
  have hcont : Continuous fun z ↦ ((‖P z‖ ^ p.toReal : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hPc.norm.rpow_const fun _ ↦ .inr hq.le)
  have hmem : MemLp P p (haarT ℕ) := hPc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hlim : (eLpNorm P p (haarT ℕ)).toReal ^ p.toReal = ∫ z, ‖P z‖ ^ p.toReal ∂haarT ℕ := by
    have h0 : 0 ≤ ∫ z, ‖P z‖ ^ p.toReal ∂haarT ℕ := integral_nonneg fun _ ↦ by positivity
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hpt, ENNReal.toReal_ofReal (by positivity),
      Real.rpow_inv_rpow h0 hq.ne']
  rw [hlim, ← Filter.tendsto_ofReal_iff, ← integral_complex_ofReal]
  refine (tendsto_timeAvg hcont).congr fun T ↦ ?_
  simp only [timeAvg, besicovitchMean, hP, trigPoly_bohrLift_flow,
    intervalIntegral.integral_ofReal, Complex.real_smul, Complex.ofReal_mul]

/-- The Bohr correspondence is an isometry from the Dirichlet polynomials, with the norm of `ℋ^p`,
to `H^p(𝕋^∞)`, for `1 ≤ p ≤ ∞`. -/
theorem dirichletNorm_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℕ+ →₀ ℂ) :
    dirichletNorm p a = (eLpNorm (trigPoly (bohrLift a)) p (haarT ℕ)).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [dirichletNorm]
  split_ifs with hpt
  swap
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    rw [(tendsto_besicovitchMean hp hpt a).limUnder_eq,
      Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne']
  subst hpt
  set P := trigPoly (bohrLift a)
  have hPc : Continuous P := continuous_trigPoly _
  have hfin : eLpNorm P ∞ (haarT ℕ) ≠ ∞ :=
    (hPc.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  have : Nonempty {s : ℂ // 0 < s.re} := ⟨⟨1, by simp⟩⟩
  have hle : ∀ s : {s : ℂ // 0 < s.re}, ‖dirichletPoly a s‖ ≤ (eLpNorm P ∞ (haarT ℕ)).toReal := by
    refine fun s ↦ norm_dirichletPoly_le a s.property.le fun z ↦ ?_
    simpa using ENNReal.toReal_mono hfin (enorm_le_eLpNorm_top hPc z)
  refine le_antisymm (ciSup_le hle) ?_
  set S := ⨆ s : {s : ℂ // 0 < s.re}, ‖dirichletPoly a s‖
  have hbdd : BddAbove (range fun s : {s : ℂ // 0 < s.re} ↦ ‖dirichletPoly a s‖) :=
    ⟨_, forall_mem_range.2 hle⟩
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hline : ∀ t : ℝ, ‖P (flow t)‖ ≤ S := by
    intro t
    have hd : Continuous fun σ : ℝ ↦ ‖dirichletPoly a (σ + t * Complex.I)‖ := by
      refine (continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_).norm
      exact Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast n.pos.ne'))
    have hlim := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Complex.ofReal_zero, zero_add, ← trigPoly_bohrLift_flow] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact le_ciSup hbdd ⟨σ + t * Complex.I, by simpa using hσ⟩
  have hae : ∀ᵐ z ∂haarT ℕ, ‖P z‖ ≤ S := by
    set F : (ℕ → Circle) → ℝ := fun z ↦ max (‖P z‖ - S) 0
    have hFc : Continuous F := (hPc.norm.sub continuous_const).max continuous_const
    have h0 : timeAvg (fun z ↦ (F z : ℂ)) = fun _ ↦ 0 := by
      funext T
      have : ∀ t, F (flow t) = 0 := fun t ↦ max_eq_right (sub_nonpos.2 (hline t))
      simp [timeAvg, this]
    have h1 := tendsto_timeAvg (F := fun z ↦ (F z : ℂ)) (Complex.continuous_ofReal.comp hFc)
    rw [h0, integral_complex_ofReal] at h1
    have h2 : ∫ z, F z ∂haarT ℕ = 0 := by
      exact_mod_cast (tendsto_nhds_unique tendsto_const_nhds h1).symm
    have h3 := (integral_eq_zero_iff_of_nonneg (fun z ↦ le_max_right _ _)
      (hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h2
    filter_upwards [h3] with z hz
    exact sub_nonpos.1 (max_eq_right_iff.1 hz)
  have hbound : eLpNorm P ∞ (haarT ℕ) ≤ ENNReal.ofReal S := by
    rw [eLpNorm_exponent_top hPc.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound hae
  simpa [ENNReal.toReal_ofReal hS0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- The Bohr correspondence maps the Dirichlet polynomials onto the polynomials. -/
theorem range_bohrLift :
    range bohrLift = {c : (ℕ →₀ ℤ) →₀ ℂ | (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ} := by
  refine Subset.antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨a, rfl⟩ α hα
    classical
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hα)
    exact range_primeIndex ▸ mem_range_self n
  have hinj : Function.Injective primeIndex := fun n m h ↦ by
    have h' := congrArg logFreq h
    rw [logFreq_primeIndex, logFreq_primeIndex] at h'
    refine PNat.coe_injective ?_
    exact_mod_cast Real.log_injOn_pos (mem_Ioi.2 (by exact_mod_cast n.pos))
      (mem_Ioi.2 (by exact_mod_cast m.pos)) h'
  refine ⟨c.comapDomain primeIndex hinj.injOn, Finsupp.mapDomain_comapDomain _ hinj _ ?_⟩
  rw [range_primeIndex]
  exact hc

/-- The operator that multiplies the coefficients of a Dirichlet polynomial by `w`. -/
private def multiplierPNat (w : ℕ+ → ℂ) : (ℕ+ →₀ ℂ) →ₗ[ℂ] (ℕ+ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n ↦ w n • Finsupp.lsingle n

/-- **Corollary 4.2.** For every `n ≥ 1` there is a linear operator on the Dirichlet polynomials
that extends to a bounded operator on `ℋ^p`, `1 ≤ p ≤ ∞`, that is, it is bounded for the norm of
`ℋ^p`, if and only if `p = 2, 4, …, 2(n+1)`. -/
theorem corollary_4_2 {n : ℕ} (hn : 1 ≤ n) : ∃ T : (ℕ+ →₀ ℂ) →ₗ[ℂ] (ℕ+ →₀ ℂ),
    ∀ p : ℝ≥0∞, 1 ≤ p →
      ((∃ C : ℝ, ∀ a, dirichletNorm p (T a) ≤ C * dirichletNorm p a) ↔
        ∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k) := by
  obtain ⟨w, hw⟩ := theorem_1_4 hn
  set T : (ℕ+ →₀ ℂ) →ₗ[ℂ] (ℕ+ →₀ ℂ) := multiplierPNat fun m ↦ w (primeIndex m) with hTdef
  have hT : ∀ a, bohrLift (T a) = multiplier w (bohrLift a) := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp [bohrLift]
    | add f g hf hg => simp only [bohrLift, map_add, Finsupp.mapDomain_add] at *; rw [hf, hg]
    | single m c =>
      simp only [hTdef, bohrLift, multiplierPNat, multiplier, Finsupp.mapDomain_single,
        Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single]
  have hmem : ∀ (p : ℝ≥0∞) (c : (ℕ →₀ ℤ) →₀ ℂ), MemLp (trigPoly c) p (haarT ℕ) := fun _ c ↦
    (continuous_trigPoly c).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨T, fun p hp ↦ ⟨?_, fun hk ↦ ⟨Real.pi ^ 2 / 6, fun a ↦ ?_⟩⟩⟩
  · rintro ⟨C, hC⟩
    by_contra h
    obtain ⟨c, hc, h1⟩ := (hw p hp).2 h C
    obtain ⟨a, rfl⟩ : c ∈ range bohrLift := by
      rw [range_bohrLift]
      exact hc
    have h2 := hC a
    rw [dirichletNorm_eq hp, dirichletNorm_eq hp, hT] at h2
    have h3 := ENNReal.toReal_strict_mono (hmem p _).eLpNorm_ne_top h1
    rw [ENNReal.toReal_mul] at h3
    have h4 : C ≤ (ENNReal.ofReal C).toReal := by simp [ENNReal.toReal_ofReal']
    exact absurd ((mul_le_mul_of_nonneg_right h4 ENNReal.toReal_nonneg).trans_lt h3)
      (not_lt.2 h2)
  · have hs : ((bohrLift a).support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ := by
      have : bohrLift a ∈ range bohrLift := ⟨a, rfl⟩
      rwa [range_bohrLift] at this
    obtain ⟨g, hg, h1, h2⟩ := (hw p hp).1 hk (trigPoly (bohrLift a)) ⟨hmem p _, fun α hα ↦ by
      rw [coeff_trigPoly]
      by_contra h0
      exact hα (hs (Finsupp.mem_support_iff.2 h0))⟩
    have h3 : g =ᵐ[haarT ℕ] trigPoly (multiplier w (bohrLift a)) := by
      refine ae_eq_of_coeff_eq (hg.memLp.integrable hp) ((hmem p _).integrable hp) ?_
      ext α
      rw [h1, coeff_trigPoly, coeff_trigPoly, multiplier_apply]
    rw [dirichletNorm_eq hp, dirichletNorm_eq hp, hT, ← eLpNorm_congr_ae h3]
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmem p _).eLpNorm_ne_top) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

end IdempotentHardy
