/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Sufficiency
public import IdempotentHardy.Perturbation

/-!
# Theorem 1.1: the contractive projection sets for `L^p`

## Implementation notes

In the proof of Theorem 1.1, for dependent `α`, `β` the frequency `γ` with `α = kγ`, `β = jγ` is
given by a Bezout identity for the coprime coefficients, instead of by divisibility of the entries.
The modified Euclidean algorithm is stated with common divisors: `n` belongs to the set if every
common divisor of `a` and `b` divides `n`.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞} {Λ : Set (ι →₀ ℤ)}

omit [Countable ι] in
/-- The components of `monoMap` are monomials. -/
private theorem coe_monoMap {κ : Type*} (a : κ → ι →₀ ℤ) (z : ι → Circle) (k : κ) :
    (monoMap a z k : ℂ) = mono (a k) z := by
  refine (map_finsuppProd Circle.coeHom (a k) fun i n ↦ z i ^ n).trans ?_
  exact Finsupp.prod_congr fun i _ ↦ Circle.coe_zpow _ _

/-- The norm of `z^β F(Φ z)`, for independent monomials `Φ`, is the norm of `F`. -/
private theorem eLpNorm_mono_mul_comp_monoMap {κ : Type*} [Countable κ] {a : κ → ι →₀ ℤ}
    (ha : LinearIndependent ℤ a) (β : ι →₀ ℤ) {F : (κ → Circle) → ℂ} (hF : Continuous F)
    {f : (ι → Circle) → ℂ} (hf : ∀ z, f z = mono β z * F (monoMap a z)) :
    eLpNorm f p (haarT ι) = eLpNorm F p (haarT κ) := by
  have h := measurePreserving_monoMap ha
  have hF' : AEStronglyMeasurable (F ∘ monoMap a) (haarT ι) :=
    (hF.comp (continuous_monoMap a)).aestronglyMeasurable
  have hfc : AEStronglyMeasurable f (haarT ι) := by
    rw [funext hf]
    exact (continuous_mono β).aestronglyMeasurable.mul hF'
  rw [← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable h]
  exact eLpNorm_congr_norm_ae hfc hF' (.of_forall fun z ↦ by simp [hf, norm_mono])

/-- A contractive projection set for `L^p`, `p ≠ 2`, is closed under linear reflection. -/
theorem IsContractiveLp.two_smul_sub_mem (hp : 1 ≤ p) (hp2 : p ≠ 2) (h : IsContractiveLp p Λ)
    {α β : ι →₀ ℤ} (hα : α ∈ Λ) (hβ : β ∈ Λ) : 2 • β - α ∈ Λ := by
  classical
  by_cases hne : α = β
  · rwa [hne, two_nsmul, add_sub_cancel_right]
  by_contra hmem
  obtain ⟨ε, hε⟩ := (lemma_2_3 hp hp2).exists
  set a : Fin 1 → ι →₀ ℤ := ![α - β] with ha
  have hind : LinearIndependent ℤ a :=
    linearIndependent_unique_iff.mpr (by simpa [ha, sub_eq_zero] using hne)
  set d : ℂ := ((2 / p.toReal - 1 : ℝ) : ℂ) * ε
  set c : (ι →₀ ℤ) →₀ ℂ :=
    Finsupp.single β 1 + Finsupp.single α (ε : ℂ) + Finsupp.single (2 • β - α) d with hc
  have hPc : c.filter (· ∈ Λ) = Finsupp.single β 1 + Finsupp.single α (ε : ℂ) := by
    rw [hc, Finsupp.filter_add, Finsupp.filter_add, Finsupp.filter_single_of_pos _ hβ,
      Finsupp.filter_single_of_pos _ hα, Finsupp.filter_single_of_neg _ hmem, add_zero]
  have h1 : mono α = fun z : ι → Circle ↦ mono β z * mono (α - β) z := by
    funext z
    rw [← mono_add, add_sub_cancel]
  have h2 (z : ι → Circle) : mono (2 • β - α) z = mono β z * conj (mono (α - β) z) := by
    rw [← mono_neg, ← mono_add, two_nsmul]
    congr 2
    abel
  have hfc : eLpNorm (trigPoly c) p (haarT ι) =
      eLpNorm (fun u : Fin 1 → Circle ↦ d * conj (u 0 : ℂ) + 1 + ε * (u 0 : ℂ)) p
        (haarT (Fin 1)) := by
    refine eLpNorm_mono_mul_comp_monoMap hind β (by fun_prop) fun z ↦ ?_
    simp only [hc, trigPoly_add, trigPoly_single, coe_monoMap, ha, Matrix.cons_val_zero, h1, h2]
    ring
  have hfP : eLpNorm (trigPoly (c.filter (· ∈ Λ))) p (haarT ι) =
      eLpNorm (fun u : Fin 1 → Circle ↦ 1 + ε * (u 0 : ℂ)) p (haarT (Fin 1)) := by
    refine eLpNorm_mono_mul_comp_monoMap hind β (by fun_prop) fun z ↦ ?_
    simp only [hPc, trigPoly_add, trigPoly_single, coe_monoMap, ha, Matrix.cons_val_zero, h1]
    ring
  have hle := (isContractiveLp_iff_trigPoly hp Λ).mp h c
  rw [hfc, hfP] at hle
  exact hle.not_gt hε

/-- A contractive projection set for `L^p`, `p ≠ 2`, that contains `0` is closed under the sum of
independent elements. -/
theorem IsContractiveLp.add_mem_of_linearIndependent (hp : 1 ≤ p) (hp2 : p ≠ 2)
    (h : IsContractiveLp p Λ) (h0 : 0 ∈ Λ) {α β : ι →₀ ℤ} (hα : α ∈ Λ) (hβ : β ∈ Λ)
    (hind : LinearIndependent ℤ ![α, β]) : α + β ∈ Λ := by
  classical
  by_contra hmem
  -- the two polynomials of Lemma 2.4, transported by the monomials `z^α`, `z^β`
  have key (ε d : ℂ) (F G : (Fin 2 → Circle) → ℂ) (hF : Continuous F) (hG : Continuous G)
      (hFe : ∀ u, F u = 1 + ε * ((u 0 : ℂ) + u 1) + d * (u 0 * u 1))
      (hGe : ∀ u, G u = 1 + ε * ((u 0 : ℂ) + u 1)) :
      eLpNorm G p (haarT (Fin 2)) ≤ eLpNorm F p (haarT (Fin 2)) := by
    set c : (ι →₀ ℤ) →₀ ℂ := Finsupp.single 0 1 + Finsupp.single α ε + Finsupp.single β ε +
      Finsupp.single (α + β) d with hc
    have hPc : c.filter (· ∈ Λ) =
        Finsupp.single 0 1 + Finsupp.single α ε + Finsupp.single β ε := by
      simp only [hc, Finsupp.filter_add]
      rw [Finsupp.filter_single_of_pos _ h0, Finsupp.filter_single_of_pos _ hα,
        Finsupp.filter_single_of_pos _ hβ, Finsupp.filter_single_of_neg _ hmem, add_zero]
    have hfc : eLpNorm (trigPoly c) p (haarT ι) = eLpNorm F p (haarT (Fin 2)) := by
      refine eLpNorm_mono_mul_comp_monoMap hind 0 hF fun z ↦ ?_
      simp only [hc, trigPoly_add, trigPoly_single, hFe, coe_monoMap, Matrix.cons_val_zero,
        Matrix.cons_val_one, mono_add, mono_zero]
      ring
    have hfP : eLpNorm (trigPoly (c.filter (· ∈ Λ))) p (haarT ι) =
        eLpNorm G p (haarT (Fin 2)) := by
      refine eLpNorm_mono_mul_comp_monoMap hind 0 hG fun z ↦ ?_
      simp only [hPc, trigPoly_add, trigPoly_single, hGe, coe_monoMap, Matrix.cons_val_zero,
        Matrix.cons_val_one, mono_zero]
      ring
    have hle := (isContractiveLp_iff_trigPoly hp Λ).mp h c
    rwa [hfc, hfP] at hle
  by_cases hpt : p = ∞
  · have hle := key 1 (-1) (fun u ↦ 1 + (u 0 : ℂ) + u 1 - u 0 * u 1)
      (fun u ↦ 1 + (u 0 : ℂ) + u 1) (by fun_prop) (by fun_prop) (fun u ↦ by ring)
      (fun u ↦ by ring)
    rw [hpt, lemma_2_4_top.1, lemma_2_4_top.2, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have h2 : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  · obtain ⟨ε, hε⟩ := (lemma_2_4 hp hp2 hpt).exists
    refine (key ε (((1 - p.toReal / 2 : ℝ) : ℂ) * ε ^ 2) _ _ ?_ ?_ (fun _ ↦ rfl)
      (fun _ ↦ rfl)).not_gt hε
    · fun_prop
    · fun_prop

/-- *Modified Euclidean algorithm*: a set of integers that contains `0` and is closed under
reflections contains every multiple of the greatest common divisor of two of its elements. -/
private theorem mem_of_reflection_closed {S : Set ℤ} (h0 : 0 ∈ S)
    (hr : ∀ x ∈ S, ∀ y ∈ S, 2 * y - x ∈ S) (a b : ℤ) (ha : a ∈ S) (hb : b ∈ S) (n : ℤ)
    (hn : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ n) : n ∈ S := by
  have hneg (x : ℤ) (hx : x ∈ S) : -x ∈ S := by simpa using hr x hx 0 h0
  have habs (x : ℤ) (hx : x ∈ S) : |x| ∈ S := by
    rcases abs_choice x with h | h <;> rw [h]
    exacts [hx, hneg x hx]
  -- the multiples of an element
  have hmul (b : ℤ) (hb : b ∈ S) (m : ℤ) : m * b ∈ S := by
    have h (k : ℕ) : (k : ℤ) * b ∈ S ∧ ((k : ℤ) + 1) * b ∈ S := by
      induction k with
      | zero => simpa using ⟨h0, hb⟩
      | succ k ih =>
        refine ⟨by exact_mod_cast ih.2, ?_⟩
        have := hr _ ih.1 _ ih.2
        convert this using 1
        push_cast
        ring
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact (h k).1
    · rw [neg_mul]
      exact hneg _ (h k).1
  -- the algorithm, for nonnegative elements
  have main (N : ℕ) : ∀ a b : ℤ, 0 ≤ a → a ≤ b → a + b = N → a ∈ S → b ∈ S →
      (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ n) → n ∈ S := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b h0a hab hN ha hb hn
      by_cases hbase : a = 0 ∨ a = b
      · have hbn : b ∣ n := hn b (by rcases hbase with h | h <;> simp [h]) dvd_rfl
        obtain ⟨m, rfl⟩ := hbn
        rw [mul_comm]
        exact hmul b hb m
      obtain ⟨hane, habne⟩ := not_or.mp hbase
      set b' := |2 * a - b|
      have hb'S : b' ∈ S := habs _ (hr b hb a ha)
      have hb'0 : 0 ≤ b' := abs_nonneg _
      have hb'lt : b' < b := abs_lt.mpr ⟨by omega, by omega⟩
      have hd (d : ℤ) (hda : d ∣ a) (hdb : d ∣ b') : d ∣ n := by
        refine hn d hda ?_
        have h := (hda.mul_left 2).sub ((dvd_abs _ _).mp hdb)
        rwa [sub_sub_cancel] at h
      rcases le_total a b' with hle | hle
      · exact ih (a + b').toNat (by omega) a b' h0a hle (by omega) ha hb'S hd
      · exact ih (b' + a).toNat (by omega) b' a hb'0 hle (by omega) hb'S ha
          fun d h1 h2 ↦ hd d h2 h1
  have hd (d : ℤ) (h1 : d ∣ |a|) (h2 : d ∣ |b|) : d ∣ n :=
    hn d ((dvd_abs _ _).mp h1) ((dvd_abs _ _).mp h2)
  have h1 := abs_nonneg a
  have h2 := abs_nonneg b
  rcases le_total |a| |b| with hle | hle
  · exact main (|a| + |b|).toNat _ _ h1 hle (by omega) (habs a ha) (habs b hb) hd
  · exact main (|b| + |a|).toNat _ _ h2 hle (by omega) (habs b hb) (habs a ha)
      fun d x y ↦ hd d y x

/-- A contractive projection set for `L^p`, `p ≠ 2`, that contains `0` is closed under sums. -/
private theorem IsContractiveLp.add_mem (hp : 1 ≤ p) (hp2 : p ≠ 2) (h : IsContractiveLp p Λ)
    (h0 : 0 ∈ Λ) {α β : ι →₀ ℤ} (hα : α ∈ Λ) (hβ : β ∈ Λ) : α + β ∈ Λ := by
  by_cases hα0 : α = 0
  · rwa [hα0, zero_add]
  by_cases hβ0 : β = 0
  · rwa [hβ0, add_zero]
  by_cases hind : LinearIndependent ℤ ![α, β]
  · exact h.add_mem_of_linearIndependent hp hp2 h0 hα hβ hind
  -- dependent elements are multiples of one frequency `γ`
  obtain ⟨s, t, hst, hne⟩ :
      ∃ s t : ℤ, s • α + t • β = 0 ∧ ¬(s = 0 ∧ t = 0) := by
    rw [LinearIndependent.pair_iff] at hind
    push Not at hind
    obtain ⟨s, t, hst, hne⟩ := hind
    exact ⟨s, t, hst, fun h ↦ hne h.1 h.2⟩
  have ht : t ≠ 0 := fun ht ↦ by
    rw [ht, zero_smul, add_zero, smul_eq_zero] at hst
    exact hne ⟨hst.resolve_right hα0, ht⟩
  obtain ⟨g, s', t', hg, hcop, rfl, rfl⟩ :
      ∃ (g : ℕ) (s' t' : ℤ), 0 < g ∧ IsCoprime s' t' ∧ s = s' * g ∧ t = t' * g := by
    obtain ⟨g, s', t', hg, hcop, h1, h2⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right s ht)
    exact ⟨g, s', t', hg, Int.isCoprime_iff_gcd_eq_one.mpr hcop, h1, h2⟩
  have hst' : s' • α + t' • β = 0 := by
    have : (g : ℤ) • (s' • α + t' • β) = 0 := by
      rw [smul_add, smul_smul, smul_smul, mul_comm, mul_comm (g : ℤ)]
      exact hst
    exact (smul_eq_zero.mp this).resolve_left (by omega)
  obtain ⟨u, v, huv⟩ := hcop
  set γ := v • α - u • β with hγ
  have hγα : t' • γ = α := by
    have e : t' • γ = (u * s' + v * t') • α - u • (s' • α + t' • β) := by
      rw [hγ]
      module
    rw [e, huv, hst', one_smul, smul_zero, sub_zero]
  have hγβ : (-s') • γ = β := by
    have e : (-s') • γ = (u * s' + v * t') • β - v • (s' • α + t' • β) := by
      rw [hγ]
      module
    rw [e, huv, hst', one_smul, smul_zero, sub_zero]
  have hS : t' + -s' ∈ {n : ℤ | n • γ ∈ Λ} := by
    refine mem_of_reflection_closed (S := {n : ℤ | n • γ ∈ Λ}) (by simpa using h0)
      (fun x hx y hy ↦ ?_) t' (-s') (by simpa [hγα] using hα)
      (show (-s') • γ ∈ Λ by rwa [hγβ]) _ fun d h1 h2 ↦ dvd_add h1 h2
    have h' := h.two_smul_sub_mem hp hp2 hx hy
    rwa [← natCast_zsmul, smul_smul, ← sub_smul] at h'
  have hS' : (t' + -s') • γ ∈ Λ := hS
  rwa [add_smul, hγα, hγβ] at hS'

/-- **Theorem 1.1.** For `1 ≤ p ≤ ∞`, `p ≠ 2`, a nonempty subset `Λ` of `ℤ^d` is a contractive
projection set for `L^p(𝕋^d)` if and only if it is a coset in `ℤ^d`. Here `ι` is any countable set
of variables, so that `𝕋^∞` is included. -/
theorem theorem_1_1 (hp : 1 ≤ p) (hp2 : p ≠ 2) (hΛ : Λ.Nonempty) :
    IsContractiveLp p Λ ↔ IsCoset Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isContractiveLp hp⟩
  obtain ⟨γ, hγ⟩ := hΛ
  set Λ' : Set (ι →₀ ℤ) := {α | α + γ ∈ Λ} with hΛ'
  have h' : IsContractiveLp p Λ' := (isContractiveLp_translate_iff Λ γ).mpr h
  have h0 : (0 : ι →₀ ℤ) ∈ Λ' := by simpa [hΛ'] using hγ
  let H : AddSubgroup (ι →₀ ℤ) :=
    { carrier := Λ'
      zero_mem' := h0
      add_mem' := fun ha hb ↦ h'.add_mem hp hp2 h0 ha hb
      neg_mem' := fun ha ↦ by simpa using h'.two_smul_sub_mem hp hp2 ha h0 }
  refine ⟨H, γ, Set.ext fun α ↦ ?_⟩
  change α ∈ Λ ↔ α - γ + γ ∈ Λ
  rw [sub_add_cancel]

end IdempotentHardy
