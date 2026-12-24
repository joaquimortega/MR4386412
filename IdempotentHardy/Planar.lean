/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Extension

/-!
# Two-dimensional sets of frequencies: Lemmas 3.8 and 3.9

## Implementation notes

* Lemma 3.8: the path of the paper inside the triangle is replaced by a descent on the two
  nonpositive coefficients (`mem_of_nExt_two_eq`).
* Lemma 3.9: as in the paper a triangle of minimal area is taken, here the absolute value of a
  `2 × 2` minor in two fixed coordinates. The descent is the one of Lemma 3.8, with the coefficients
  multiplied by the minor, so that all of them are integers.
* The descent of the paper inside the triangle (p. 1402) leaves the triangle: see item 27 of
  NOTEBOOK.md. The paths inside the triangle in Lemma 3.8 are treated in items 2 and 3.
-/

open Set

public section

namespace IdempotentHardy

variable {ι : Type*}

/-- A `2`-closed set contains the sums of three of its points minus two of them that lie in the
narrow cone. -/
private theorem mem_of_two_ext {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {a b c d e : ι →₀ ℤ}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (hd : d ∈ Γ) (he : e ∈ Γ)
    (h : a + b + c - d - e ∈ cone ι) : a + b + c - d - e ∈ Γ := by
  have : a + b + c - d - e ∈ nExt 2 Γ := by
    refine mem_nExt_iff.2 ⟨h, ![a, b, c], ![d, e], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      abel
  rwa [hΓ] at this

/-- The case `u = v` of the step of Lemma 3.8: the point `(1 + 2u) a - u b - u c` is reached from
`a` with the steps `2 a - b - c`. -/
private theorem mem_of_nExt_two_eq_diag {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) (u : ℕ)
    {a b c : ι →₀ ℤ} (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (h : (1 + u + u) • a - u • b - u • c ∈ cone ι) : (1 + u + u) • a - u • b - u • c ∈ Γ := by
  have hΓc : Γ ⊆ cone ι := hΓ ▸ nExt_subset_cone
  have hco : ∀ i, 0 ≤ (1 + u + u : ℤ) * a i - u * b i - u * c i := fun i ↦ by
    simpa using h i
  have key : ∀ j ≤ u, a + j • (a + a - b - c) ∈ Γ := by
    intro j hj
    induction j with
    | zero => simpa using ha
    | succ j ihj =>
      have hu : (1 : ℤ) ≤ u := by omega
      have hline : ∀ k ≤ u, ∀ i, 0 ≤ a i + (k : ℤ) * (a i + a i - b i - c i) := by
        intro k hk i
        have hk' : (k : ℤ) ≤ u := by exact_mod_cast hk
        rcases le_total 0 (a i + a i - b i - c i) with hd | hd
        · exact add_nonneg (hΓc ha i) (mul_nonneg (by positivity) hd)
        · nlinarith [hco i, mul_le_mul_of_nonpos_right hk' hd]
      have hq : a + a + a - b - c ∈ Γ := by
        refine mem_of_two_ext hΓ ha ha ha hb hc fun i ↦ ?_
        have := hline 1 (by omega) i
        simp only [Finsupp.sub_apply, Finsupp.add_apply]
        omega
      have e : a + (j + 1) • (a + a - b - c)
          = (a + j • (a + a - b - c)) + (a + a + a - b - c) - a := by
        rw [succ_nsmul]; abel
      rw [e]
      refine add_sub_mem_of_nExt_eq one_le_two hΓ (ihj (by omega)) hq ha ?_
      rw [← e]
      intro i
      simpa using hline (j + 1) hj i
  have e : (1 + u + u) • a - u • b - u • c = a + u • (a + a - b - c) := by module
  rw [e]
  exact key u le_rfl

/-- The step of Lemma 3.8. A set `Γ` with `E_2(Γ) = Γ` that contains `a`, `b`, `c` contains the
points `(1 + u + v) a - u b - v c` of the narrow cone, for `u, v ≥ 0`. -/
theorem mem_of_nExt_two_eq {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) (u v : ℕ) {a b c : ι →₀ ℤ}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (h : (1 + u + v) • a - u • b - v • c ∈ cone ι) : (1 + u + v) • a - u • b - v • c ∈ Γ := by
  have hΓc : Γ ⊆ cone ι := hΓ ▸ nExt_subset_cone
  induction hN : u + v using Nat.strong_induction_on generalizing u v a b c with
  | _ N ih =>
  have hco : ∀ i, 0 ≤ (1 + u + v : ℤ) * a i - u * b i - v * c i := fun i ↦ by
    simpa using h i
  rcases (by omega : u = v ∨ v + 1 ≤ u ∨ u + 1 ≤ v) with huv | huv | huv
  · subst huv
    exact mem_of_nExt_two_eq_diag hΓ u ha hb hc h
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + v + 1 := ⟨u - v - 1, by omega⟩
    have hp : a + a - b ∈ Γ := by
      refine add_sub_mem_of_nExt_eq one_le_two hΓ ha ha hb fun i ↦ ?_
      have h1 : 0 ≤ (1 + (u' + v + 1) + v : ℤ) * (a i + a i - b i) := by
        have h2 := hco i
        push_cast at h2
        nlinarith [h2, mul_nonneg (Int.natCast_nonneg u') (hΓc hb i),
          mul_nonneg (Int.natCast_nonneg v) (hΓc hc i)]
      simpa using nonneg_of_mul_nonneg_right h1 (by positivity)
    have e : (1 + (u' + v + 1) + v) • a - (u' + v + 1) • b - v • c
        = (1 + u' + v) • (a + a - b) - u' • a - v • c := by
      simp only [add_nsmul, one_nsmul, nsmul_add, nsmul_sub]; abel
    rw [e] at h ⊢
    exact ih (u' + v) (by omega) u' v hp ha hc h rfl
  · obtain ⟨v', rfl⟩ : ∃ v', v = v' + u + 1 := ⟨v - u - 1, by omega⟩
    have hp : a + a - c ∈ Γ := by
      refine add_sub_mem_of_nExt_eq one_le_two hΓ ha ha hc fun i ↦ ?_
      have h1 : 0 ≤ (1 + u + (v' + u + 1) : ℤ) * (a i + a i - c i) := by
        have h2 := hco i
        push_cast at h2
        nlinarith [h2, mul_nonneg (Int.natCast_nonneg v') (hΓc hc i),
          mul_nonneg (Int.natCast_nonneg u) (hΓc hb i)]
      simpa using nonneg_of_mul_nonneg_right h1 (by positivity)
    have e : (1 + u + (v' + u + 1)) • a - u • b - (v' + u + 1) • c
        = (1 + v' + u) • (a + a - c) - v' • a - u • b := by
      simp only [add_nsmul, one_nsmul, nsmul_add, nsmul_sub]; abel
    rw [e] at h ⊢
    exact ih (v' + u) (by omega) v' u hp ha hb h rfl

/-- The previous lemma with integer coefficients `l, m ≤ 0` of the last two points. -/
private theorem mem_of_two_nonpos {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {x y z : ι →₀ ℤ}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hz : z ∈ Γ) {k l m : ℤ} (hs : k + l + m = 1) (hl : l ≤ 0)
    (hm : m ≤ 0) (h : k • x + l • y + m • z ∈ cone ι) : k • x + l • y + m • z ∈ Γ := by
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, l = -u := ⟨(-l).toNat, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, m = -v := ⟨(-m).toNat, by omega⟩
  obtain rfl : k = ((1 + u + v : ℕ) : ℤ) := by push_cast; omega
  simp only [neg_smul, natCast_zsmul, ← sub_eq_add_neg] at h ⊢
  exact mem_of_nExt_two_eq hΓ u v hx hy hz h

/-- The case of Lemma 3.8 with one negative coefficient: the point `z` is replaced by
`x + y - z`. -/
private theorem mem_of_two_pos {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {x y z : ι →₀ ℤ}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hz : z ∈ Γ) {k l m : ℤ} (hs : k + l + m = 1) (hk : 1 ≤ k)
    (hl : 1 ≤ l) (h : k • x + l • y + m • z ∈ cone ι) : k • x + l • y + m • z ∈ Γ := by
  have hΓc : Γ ⊆ cone ι := hΓ ▸ nExt_subset_cone
  obtain rfl : m = 1 - k - l := by omega
  have hc : x + y - z ∈ Γ := by
    refine add_sub_mem_of_nExt_eq one_le_two hΓ hx hy hz fun i ↦ ?_
    have h1 : 0 ≤ (k + l - 1) * (x i + y i - z i) := by
      have h2 := h i
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2
      nlinarith [h2, mul_nonneg (show 0 ≤ l - 1 by omega) (hΓc hx i),
        mul_nonneg (show 0 ≤ k - 1 by omega) (hΓc hy i)]
    simpa using nonneg_of_mul_nonneg_right h1 (by omega)
  have e : k • x + l • y + (1 - k - l) • z
      = (k + l - 1) • (x + y - z) + (1 - l) • x + (1 - k) • y := by module
  rw [e] at h ⊢
  exact mem_of_two_nonpos hΓ hc hx hy (by ring) (by omega) (by omega) h

/-- A `2`-closed set contains the integer affine combinations of three of its points that lie in
the narrow cone. -/
private theorem mem_of_combination {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {x y z : ι →₀ ℤ}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hz : z ∈ Γ) {k l m : ℤ} (hs : k + l + m = 1)
    (h : k • x + l • y + m • z ∈ cone ι) : k • x + l • y + m • z ∈ Γ := by
  have e₁ : k • x + l • y + m • z = l • y + k • x + m • z := by abel
  have e₂ : k • x + l • y + m • z = m • z + k • x + l • y := by abel
  have e₃ : k • x + l • y + m • z = k • x + m • z + l • y := by abel
  have e₄ : k • x + l • y + m • z = l • y + m • z + k • x := by abel
  rcases (by omega : (l ≤ 0 ∧ m ≤ 0) ∨ (k ≤ 0 ∧ m ≤ 0) ∨ (k ≤ 0 ∧ l ≤ 0) ∨
      (1 ≤ k ∧ 1 ≤ l) ∨ (1 ≤ k ∧ 1 ≤ m) ∨ (1 ≤ l ∧ 1 ≤ m)) with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact mem_of_two_nonpos hΓ hx hy hz hs h₁ h₂ h
  · rw [e₁] at h ⊢
    exact mem_of_two_nonpos hΓ hy hx hz (by omega) h₁ h₂ h
  · rw [e₂] at h ⊢
    exact mem_of_two_nonpos hΓ hz hx hy (by omega) h₁ h₂ h
  · exact mem_of_two_pos hΓ hx hy hz hs h₁ h₂ h
  · rw [e₃] at h ⊢
    exact mem_of_two_pos hΓ hx hz hy (by omega) h₁ h₂ h
  · rw [e₄] at h ⊢
    exact mem_of_two_pos hΓ hy hz hx (by omega) h₁ h₂ h

/-- The coset generated by three points consists of their integer affine combinations. -/
private theorem mem_cosetSpan_triple {a : Fin 3 → ι →₀ ℤ} {β : ι →₀ ℤ} :
    β ∈ cosetSpan (range a) ↔
      ∃ k l m : ℤ, k + l + m = 1 ∧ β = k • a 0 + l • a 1 + m • a 2 := by
  rw [mem_cosetSpan_range]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w 0, w 1, w 2, by simpa [Fin.sum_univ_three] using hw, Fin.sum_univ_three _⟩
  · rintro ⟨k, l, m, hs, rfl⟩
    exact ⟨![k, l, m], by simpa [Fin.sum_univ_three] using hs, by simp [Fin.sum_univ_three]⟩

/-- **Lemma 3.8.** The `2`-completion of a set `T` of three points of `ℕ₀^d` is `Λ(T) ∩ ℕ₀^d`. The
points need not be affinely independent. -/
theorem lemma_3_8 (a : Fin 3 → ι →₀ ℤ) (ha : ∀ j, a j ∈ cone ι) :
    nCompletion 2 (range a) = cosetSpan (range a) ∩ cone ι := by
  have hT : range a ⊆ cone ι := range_subset_iff.2 ha
  refine Subset.antisymm nCompletion_subset fun β ⟨hβ, hβc⟩ ↦ ?_
  have hmem : ∀ j, a j ∈ nCompletion 2 (range a) := fun j ↦
    subset_nCompletion hT (mem_range_self j)
  obtain ⟨k, l, m, hs, rfl⟩ := mem_cosetSpan_triple.1 hβ
  exact mem_of_combination nExt_nCompletion (hmem 0) (hmem 1) (hmem 2) hs hβc

/-- The `2 × 2` minor of the triangle `(a, b, c)` in the coordinates `i`, `j`. -/
private def minor (i j : ι) (a b c : ι →₀ ℤ) : ℤ :=
  (b i - a i) * (c j - a j) - (b j - a j) * (c i - a i)

/-- The minor is invariant under cyclic permutations of the three points. -/
private theorem minor_rotate (i j : ι) (a b c : ι →₀ ℤ) : minor i j b c a = minor i j a b c := by
  simp only [minor]; ring

/-- A coset generated by three points contains the coset generated by any three of its points. -/
private theorem cosetSpan_triple_subset {a b c x y z : ι →₀ ℤ}
    (hx : x ∈ cosetSpan (range ![a, b, c])) (hy : y ∈ cosetSpan (range ![a, b, c]))
    (hz : z ∈ cosetSpan (range ![a, b, c])) :
    cosetSpan (range ![x, y, z]) ⊆ cosetSpan (range ![a, b, c]) := by
  refine cosetSpan_subset (isCoset_cosetSpan (range_nonempty _)) (range_subset_iff.2 fun k ↦ ?_)
  fin_cases k <;> assumption

/-- If `N t = (N + U + V) a - U b - V c` with `U, V ≥ 0`, where `N` is the smallest nonzero
absolute value of the minors of the points of `Γ` and the value for `(a, b, c)`, then `U` and `V`
are zero or at least `N`. -/
private theorem coeff_eq_zero_or_le {Γ : Set (ι →₀ ℤ)} {i j : ι} {N : ℤ} (hN : 0 < N)
    (hmin : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ, minor i j x y z ≠ 0 → N ≤ |minor i j x y z|)
    {U V : ℤ} {a b c t : ι →₀ ℤ} (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (ht : t ∈ Γ)
    (hD : |minor i j a b c| = N) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (heq : N • t = (N + U + V) • a - U • b - V • c) : (U = 0 ∨ N ≤ U) ∧ (V = 0 ∨ N ≤ V) := by
  have hco : ∀ k, N * t k = (N + U + V) * a k - U * b k - V * c k := fun k ↦ by
    simpa using DFunLike.congr_fun heq k
  have hstar : ∀ (W : ℤ) (x y z : ι →₀ ℤ), x ∈ Γ → y ∈ Γ → z ∈ Γ →
      N * |minor i j x y z| = W * |minor i j a b c| → W = 0 ∨ N ≤ W := by
    intro W x y z hx hy hz h
    rw [hD, mul_comm W] at h
    have h' : |minor i j x y z| = W := mul_left_cancel₀ hN.ne' h
    by_cases h0 : minor i j x y z = 0
    · exact .inl (by rw [← h', h0, abs_zero])
    · exact .inr (h' ▸ hmin x hx y hy z hz h0)
  refine ⟨hstar U a t c ha ht hc ?_, hstar V a b t ha hb ht ?_⟩
  · have e : N * minor i j a t c = -U * minor i j a b c := by
      simp only [minor]
      linear_combination (c j - a j) * hco i - (c i - a i) * hco j
    have := congrArg abs e
    rwa [abs_mul, abs_mul, abs_neg, abs_of_pos hN, abs_of_nonneg hU] at this
  · have e : N * minor i j a b t = -V * minor i j a b c := by
      simp only [minor]
      linear_combination (b i - a i) * hco j - (b j - a j) * hco i
    have := congrArg abs e
    rwa [abs_mul, abs_mul, abs_neg, abs_of_pos hN, abs_of_nonneg hV] at this

/-- If `N t = (N + U + V) a - U b - V c` with `N ≥ 0`, `V ≥ 0` and `U ≥ V + N > 0`, then the
reflection `2 a - b` of `b` in `a` is in the `2`-closed set. -/
private theorem two_nsmul_sub_mem_of_le {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {N U V : ℤ}
    (hN : 0 < N) (hV : 0 ≤ V) (h : V + N ≤ U) {a b c t : ι →₀ ℤ} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hc : c ∈ Γ) (ht : t ∈ Γ) (heq : N • t = (N + U + V) • a - U • b - V • c) :
    a + a - b ∈ Γ := by
  have hΓc : Γ ⊆ cone ι := hΓ ▸ nExt_subset_cone
  refine add_sub_mem_of_nExt_eq one_le_two hΓ ha ha hb fun k ↦ ?_
  have hco : N * t k = (N + U + V) * a k - U * b k - V * c k := by
    simpa using DFunLike.congr_fun heq k
  have h1 : 0 ≤ (N + U + V) * (a k + a k - b k) := by
    nlinarith [hco, mul_nonneg hN.le (hΓc ht k), mul_nonneg hV (hΓc hc k),
      mul_nonneg (show 0 ≤ U - V - N by omega) (hΓc hb k)]
  simpa using nonneg_of_mul_nonneg_right h1 (by omega)

/-- If `N t = (N + U + V) a - U b - V c` with `N ≤ U < V + N` and `N ≤ V < U + N`, then
`t + b + c - 2 a` is in the `2`-closed set. -/
private theorem add_add_sub_mem_of_lt {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {N U V : ℤ}
    (hU : N ≤ U) (hV : N ≤ V) (hUV : U < V + N) (hVU : V < U + N) {a b c t : ι →₀ ℤ}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (ht : t ∈ Γ)
    (heq : N • t = (N + U + V) • a - U • b - V • c) : t + b + c - a - a ∈ Γ := by
  have hΓc : Γ ⊆ cone ι := hΓ ▸ nExt_subset_cone
  refine mem_of_two_ext hΓ ht hb hc ha ha fun k ↦ ?_
  have hco : N * t k = (N + U + V) * a k - U * b k - V * c k := by
    simpa using DFunLike.congr_fun heq k
  have h5 : 0 ≤ (N + U + V) * (t k + b k + c k - a k - a k) := by
    have e : (N + U + V) * (t k + b k + c k - a k - a k)
        = (U + V - N) * t k + (N + V - U) * b k + (N + U - V) * c k := by
      linear_combination 2 * hco
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg (by omega) (hΓc ht k))
      (mul_nonneg (by omega) (hΓc hb k))) (mul_nonneg (by omega) (hΓc hc k))
  simpa using nonneg_of_mul_nonneg_right h5 (by omega)

/-- The descent of Lemma 3.9. Let `(a, b, c)` be a triangle of points of `Γ` whose minor has the
smallest nonzero absolute value `N`. A point `t` of `Γ` with `N t = (N + U + V) a - U b - V c`,
where `U, V ≥ 0`, is in the coset generated by `a`, `b`, `c`. -/
private theorem mem_cosetSpan_of_minimal {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {i j : ι} {N : ℤ}
    (hN : 0 < N)
    (hmin : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ, minor i j x y z ≠ 0 → N ≤ |minor i j x y z|)
    (n : ℕ) : ∀ (U V : ℤ) (a b c t : ι →₀ ℤ), a ∈ Γ → b ∈ Γ → c ∈ Γ → t ∈ Γ →
      |minor i j a b c| = N → 0 ≤ U → 0 ≤ V → (U + V).toNat = n →
      N • t = (N + U + V) • a - U • b - V • c → t ∈ cosetSpan (range ![a, b, c]) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U V a b c t ha hb hc ht hD hU hV hn heq
  obtain ⟨hU', hV'⟩ := coeff_eq_zero_or_le hN hmin ha hb hc ht hD hU hV heq
  have hself : ∀ x y z : ι →₀ ℤ, ∀ k l m : ℤ, k + l + m = 1 →
      k • x + l • y + m • z ∈ cosetSpan (range ![x, y, z]) := fun x y z k l m h ↦
    mem_cosetSpan_triple.2 ⟨k, l, m, h, rfl⟩
  have haS : a ∈ cosetSpan (range ![a, b, c]) := subset_cosetSpan ⟨0, rfl⟩
  have hbS : b ∈ cosetSpan (range ![a, b, c]) := subset_cosetSpan ⟨1, rfl⟩
  have hcS : c ∈ cosetSpan (range ![a, b, c]) := subset_cosetSpan ⟨2, rfl⟩
  rcases (by omega : (U = 0 ∧ V = 0) ∨ V + N ≤ U ∨ U + N ≤ V ∨ (N ≤ U ∧ N ≤ V ∧ U < V + N ∧
      V < U + N)) with ⟨rfl, rfl⟩ | h | h | ⟨h1, h2, h3, h4⟩
  · have : t = a := smul_right_injective (ι →₀ ℤ) hN.ne' (by simpa using heq)
    exact this ▸ haS
  · have hp := two_nsmul_sub_mem_of_le hΓ hN hV h ha hb hc ht heq
    have hpS : a + a - b ∈ cosetSpan (range ![a, b, c]) := by
      have e : a + a - b = (2 : ℤ) • a + (-1 : ℤ) • b + (0 : ℤ) • c := by module
      rw [e]; exact hself _ _ _ _ _ _ (by norm_num)
    refine cosetSpan_triple_subset hpS haS hcS (ih (U - N).toNat (by omega) (U - V - N) V
      (a + a - b) a c t hp ha hc ht ?_ (by omega) hV (by congr 1; ring) ?_)
    · have e : minor i j (a + a - b) a c = minor i j a b c := by
        simp only [minor, Finsupp.sub_apply, Finsupp.add_apply]; ring
      rwa [e]
    · rw [heq]; module
  · have hp := two_nsmul_sub_mem_of_le hΓ hN hU h ha hc hb ht (by rw [heq]; module)
    have hpS : a + a - c ∈ cosetSpan (range ![a, b, c]) := by
      have e : a + a - c = (2 : ℤ) • a + (0 : ℤ) • b + (-1 : ℤ) • c := by module
      rw [e]; exact hself _ _ _ _ _ _ (by norm_num)
    refine cosetSpan_triple_subset hpS haS hbS (ih (V - N).toNat (by omega) (V - U - N) U
      (a + a - c) a b t hp ha hb ht ?_ (by omega) hU (by congr 1; ring) ?_)
    · have e : minor i j (a + a - c) a b = -minor i j a b c := by
        simp only [minor, Finsupp.sub_apply, Finsupp.add_apply]; ring
      rwa [e, abs_neg]
    · rw [heq]; module
  · have htau := add_add_sub_mem_of_lt hΓ h1 h2 h3 h4 ha hb hc ht heq
    have hrec := ih (U - N + (V - N)).toNat (by omega) (U - N) (V - N) a b c _ ha hb hc htau hD
      (by omega) (by omega) rfl (by
        simp only [smul_sub, smul_add, heq]; module)
    obtain ⟨k, l, m, hs, he⟩ := mem_cosetSpan_triple.1 hrec
    have e : t = (k + 2) • a + (l - 1) • b + (m - 1) • c := by
      calc t = (t + b + c - a - a) - b - c + a + a := by abel
        _ = _ := by
          rw [he]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          module
    exact e ▸ hself _ _ _ _ _ _ (by omega)

/-- A set of dimension two contains a triangle with a nonzero minor, and the differences of its
points are real combinations of two sides of the triangle. -/
private theorem exists_minor_ne_zero {T : Set (ι →₀ ℤ)} (h : HasDim T 2) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, (∃ i j, minor i j a b c ≠ 0) ∧ ∀ t ∈ T, ∃ r s : ℝ,
      ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k) := by
  let f : (ι →₀ ℤ) → (ι → ℝ) := fun α i ↦ (α i : ℝ)
  have hne : T.Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    rw [HasDim, h0, image_empty, vectorSpan_empty, rank_bot] at h
    norm_num at h
  obtain ⟨a, ha⟩ := hne
  obtain ⟨B, hBs, hspan, hli⟩ := exists_linearIndependent ℝ ((· -ᵥ f a) '' (f '' T))
  have hV : vectorSpan ℝ (f '' T) = Submodule.span ℝ B := by
    rw [hspan, vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem f ha)]
  have hcard : Cardinal.mk B = 2 := by
    rw [← rank_span_set hli, ← hV]
    exact h
  obtain ⟨v, w, hvw, huniv⟩ := Cardinal.mk_eq_two_iff.1 hcard
  have hB : B = {(v : ι → ℝ), (w : ι → ℝ)} := by
    refine Subset.antisymm (fun x hx ↦ ?_) 
      (insert_subset v.property (singleton_subset_iff.2 w.property))
    have : (⟨x, hx⟩ : B) ∈ ({v, w} : Set B) := huniv ▸ mem_univ _
    simpa [Subtype.ext_iff] using this
  have hpre : ∀ x ∈ B, ∃ b ∈ T, f b - f a = x := fun x hx ↦ by
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hBs hx
    exact ⟨b, hb, rfl⟩
  obtain ⟨b, hb, hbv⟩ := hpre v v.property
  obtain ⟨c, hc, hcw⟩ := hpre w w.property
  refine ⟨a, ha, b, hb, c, hc, ?_, fun t ht ↦ ?_⟩
  · have hv0 : (v : ι → ℝ) ≠ 0 := hli.ne_zero v
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    have : ∃ j, (v : ι → ℝ) i * (w : ι → ℝ) j - (v : ι → ℝ) j * (w : ι → ℝ) i ≠ 0 := by
      by_contra! hcon
      have hpair := hli
      rw [← linearIndepOn_id_range_iff Subtype.val_injective, Subtype.range_coe_subtype,
        ofPred_mem_eq] at hpair
      rw [hB] at hpair
      have h2 := (LinearIndepOn.pair_iff id (fun e ↦ hvw (Subtype.ext e))).1 hpair
        ((w : ι → ℝ) i) (-(v : ι → ℝ) i) (by
          ext j
          simp only [id, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linear_combination -hcon j)
      exact hi (neg_eq_zero.1 h2.2)
    obtain ⟨j, hj⟩ := this
    refine ⟨i, j, fun h0 ↦ hj ?_⟩
    rw [← hbv, ← hcw]
    simp only [f, Pi.sub_apply, minor] at h0 ⊢
    exact_mod_cast h0
  · have : f t - f a ∈ Submodule.span ℝ B := by
      rw [← hV]
      exact vsub_mem_vectorSpan ℝ (mem_image_of_mem f ht) (mem_image_of_mem f ha)
    rw [hB, Submodule.mem_span_pair] at this
    obtain ⟨r, s, hrs⟩ := this
    refine ⟨r, s, fun k ↦ ?_⟩
    have := congrFun hrs k
    rw [← hbv, ← hcw] at this
    simpa [f] using this.symm

/-- The points of the coset generated by `T` lie in the real plane of the triangle. -/
private theorem plane_of_mem_cosetSpan {T : Set (ι →₀ ℤ)} {a b c : ι →₀ ℤ}
    (hplane : ∀ t ∈ T, ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k))
    {t : ι →₀ ℤ} (ht : t ∈ cosetSpan T) :
    ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k) := by
  refine affineSpan_induction (k := ℤ)
    (p := fun t : ι →₀ ℤ ↦ ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k))
    ht hplane fun n x y z hx hy hz ↦ ?_
  obtain ⟨r₁, s₁, h₁⟩ := hx
  obtain ⟨r₂, s₂, h₂⟩ := hy
  obtain ⟨r₃, s₃, h₃⟩ := hz
  refine ⟨n * (r₁ - r₂) + r₃, n * (s₁ - s₂) + s₃, fun k ↦ ?_⟩
  simp only [vsub_eq_sub, vadd_eq_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
    smul_eq_mul]
  push_cast
  linear_combination (n : ℝ) * h₁ k - (n : ℝ) * h₂ k + h₃ k

/-- The coordinates of a point of the plane of a triangle are quotients of minors. -/
private theorem minor_smul_eq {i j : ι} {a b c t : ι →₀ ℤ}
    (h : ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k)) :
    minor i j a b c • t =
      minor i j t b c • a + minor i j a t c • b + minor i j a b t • c := by
  obtain ⟨r, s, h⟩ := h
  have ht : ∀ k, (t k : ℝ) = a k + r * (b k - a k) + s * (c k - a k) := fun k ↦ by
    linear_combination h k
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [← Int.cast_inj (α := ℝ)]
  simp only [minor, Int.cast_add, Int.cast_mul, Int.cast_sub, ht]
  ring

/-- The plane of a triangle with a nonzero minor, inside a plane, is that plane. -/
private theorem plane_of_triangle {i j : ι} {a₀ b₀ c₀ a b c t : ι →₀ ℤ}
    (hD : minor i j a b c ≠ 0)
    (ha : ∃ r s : ℝ, ∀ k, (a k : ℝ) - a₀ k = r * (b₀ k - a₀ k) + s * (c₀ k - a₀ k))
    (hb : ∃ r s : ℝ, ∀ k, (b k : ℝ) - a₀ k = r * (b₀ k - a₀ k) + s * (c₀ k - a₀ k))
    (hc : ∃ r s : ℝ, ∀ k, (c k : ℝ) - a₀ k = r * (b₀ k - a₀ k) + s * (c₀ k - a₀ k))
    (ht : ∃ r s : ℝ, ∀ k, (t k : ℝ) - a₀ k = r * (b₀ k - a₀ k) + s * (c₀ k - a₀ k)) :
    ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k) := by
  obtain ⟨r₁, s₁, h₁⟩ := ha
  obtain ⟨r₂, s₂, h₂⟩ := hb
  obtain ⟨r₃, s₃, h₃⟩ := hc
  obtain ⟨r, s, h⟩ := ht
  -- the coordinates of the sides and of `t - a` in the basis `b₀ - a₀`, `c₀ - a₀`
  have hΔ : (r₂ - r₁) * (s₃ - s₁) - (r₃ - r₁) * (s₂ - s₁) ≠ 0 := fun h0 ↦ by
    apply hD
    have e : (minor i j a b c : ℝ) = ((r₂ - r₁) * (s₃ - s₁) - (r₃ - r₁) * (s₂ - s₁))
        * ((b₀ i - a₀ i) * (c₀ j - a₀ j) - (b₀ j - a₀ j) * (c₀ i - a₀ i)) := by
      have e₁ : ∀ k, (b k : ℝ) - a k
          = (r₂ - r₁) * (b₀ k - a₀ k) + (s₂ - s₁) * (c₀ k - a₀ k) := fun k ↦ by
        linear_combination h₂ k - h₁ k
      have e₂ : ∀ k, (c k : ℝ) - a k
          = (r₃ - r₁) * (b₀ k - a₀ k) + (s₃ - s₁) * (c₀ k - a₀ k) := fun k ↦ by
        linear_combination h₃ k - h₁ k
      simp only [minor, Int.cast_sub, Int.cast_mul, e₁, e₂]
      ring
    rw [h0, zero_mul] at e
    exact_mod_cast e
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = (r₂ - r₁) * (s₃ - s₁) - (r₃ - r₁) * (s₂ - s₁) := ⟨_, rfl⟩
  rw [← hΔdef] at hΔ
  refine ⟨((r - r₁) * (s₃ - s₁) - (r₃ - r₁) * (s - s₁)) / Δ,
    ((r₂ - r₁) * (s - s₁) - (r - r₁) * (s₂ - s₁)) / Δ, fun k ↦ ?_⟩
  field_simp
  rw [hΔdef]
  linear_combination ((r₂ - r₁) * (s₃ - s₁) - (r₃ - r₁) * (s₂ - s₁)) * (h k - h₁ k)
    - ((r - r₁) * (s₃ - s₁) - (r₃ - r₁) * (s - s₁)) * (h₂ k - h₁ k)
    - ((r₂ - r₁) * (s - s₁) - (r - r₁) * (s₂ - s₁)) * (h₃ k - h₁ k)

/-- A point `t` of `Γ` in the plane of a triangle with a minimal nonzero minor `±N` satisfies
`N t = n₁ a + n₂ b + n₃ c` with `n₁ + n₂ + n₃ = N`, and each `nᵢ` is zero or at least `N` in
absolute value. -/
private theorem exists_coeff_of_minimal {Γ : Set (ι →₀ ℤ)} {i j : ι} {a b c t : ι →₀ ℤ}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (ht : t ∈ Γ)
    (hmin : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ, minor i j x y z ≠ 0 →
      |minor i j a b c| ≤ |minor i j x y z|)
    (hpl : ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k)) :
    ∃ n₁ n₂ n₃ : ℤ, (n₁ = 0 ∨ |minor i j a b c| ≤ |n₁|) ∧
      (n₂ = 0 ∨ |minor i j a b c| ≤ |n₂|) ∧ (n₃ = 0 ∨ |minor i j a b c| ≤ |n₃|) ∧
      n₁ + n₂ + n₃ = |minor i j a b c| ∧ |minor i j a b c| • t = n₁ • a + n₂ • b + n₃ • c := by
  obtain ⟨N, hN⟩ : ∃ N, N = |minor i j a b c| := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨ε, hε, hεD⟩ : ∃ ε : ℤ, |ε| = 1 ∧ ε * minor i j a b c = N := by
    rcases abs_choice (minor i j a b c) with h | h
    · exact ⟨1, by simp, by omega⟩
    · exact ⟨-1, by simp, by omega⟩
  have hstar : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ,
      ε * minor i j x y z = 0 ∨ N ≤ |ε * minor i j x y z| := fun x hx y hy z hz ↦ by
    by_cases h0 : minor i j x y z = 0
    · exact .inl (by rw [h0, mul_zero])
    · exact .inr (by rw [abs_mul, hε, one_mul, hN]; exact hmin x hx y hy z hz h0)
  refine ⟨_, _, _, hstar t ht b hb c hc, hstar a ha t ht c hc, hstar a ha b hb t ht, ?_, ?_⟩
  · rw [← hεD]; simp only [minor]; ring
  · rw [← hεD, mul_smul, minor_smul_eq hpl]
    simp only [smul_add, mul_smul]

/-- The case of Lemma 3.9 with one negative coefficient: the vertex `z` of the minimal triangle is
replaced by `x + y - z`. -/
private theorem mem_of_one_neg {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {i j : ι} {N : ℤ}
    (hN : 0 < N)
    (hmin : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ, minor i j x y z ≠ 0 → N ≤ |minor i j x y z|)
    {S : Set (ι →₀ ℤ)} (hS : ∀ x y z : ι →₀ ℤ, x ∈ cosetSpan S → y ∈ cosetSpan S →
      z ∈ cosetSpan S → cosetSpan (range ![x, y, z]) ⊆ cosetSpan S)
    {x y z t : ι →₀ ℤ} {k l m : ℤ} (hx : x ∈ Γ) (hy : y ∈ Γ) (hz : z ∈ Γ) (ht : t ∈ Γ)
    (hD : |minor i j x y z| = N) (hk : N ≤ k) (hl : N ≤ l) (hm : m < 0) (hs : k + l + m = N)
    (he : N • t = k • x + l • y + m • z) (hxS : x ∈ cosetSpan S) (hyS : y ∈ cosetSpan S)
    (hzS : z ∈ cosetSpan S) : t ∈ cosetSpan S := by
  have hΓc : Γ ⊆ cone ι := hΓ ▸ nExt_subset_cone
  obtain rfl : m = N - k - l := by omega
  have hw : x + y - z ∈ Γ := by
    refine add_sub_mem_of_nExt_eq one_le_two hΓ hx hy hz fun q ↦ ?_
    have h5 : 0 ≤ (k + l - N) * (x q + y q - z q) := by
      have h6 : N * t q = k * x q + l * y q + (N - k - l) * z q := by
        simpa using DFunLike.congr_fun he q
      nlinarith [h6, mul_nonneg hN.le (hΓc ht q), mul_nonneg (sub_nonneg.2 hl) (hΓc hx q),
        mul_nonneg (sub_nonneg.2 hk) (hΓc hy q)]
    simpa using nonneg_of_mul_nonneg_right h5 (by omega)
  have hwS : x + y - z ∈ cosetSpan S := by
    refine hS x y z hxS hyS hzS (mem_cosetSpan_triple.2 ⟨1, 1, -1, by norm_num, ?_⟩)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  refine hS _ x y hwS hxS hyS (mem_cosetSpan_of_minimal hΓ hN hmin _ (l - N) (k - N)
    (x + y - z) x y t hw hx hy ht ?_ (by omega) (by omega) rfl ?_)
  · have e : minor i j (x + y - z) x y = -minor i j x y z := by
      simp only [minor, Finsupp.sub_apply, Finsupp.add_apply]; ring
    rw [e, abs_neg, hD]
  · rw [he]; module

/-- With a triangle of minimal nonzero minor, every point of `Γ` in the plane of the triangle is in
the coset generated by its vertices. -/
private theorem mem_cosetSpan_of_plane {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) {i j : ι}
    {a b c t : ι →₀ ℤ} (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (ht : t ∈ Γ)
    (hD : minor i j a b c ≠ 0)
    (hmin : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ, minor i j x y z ≠ 0 →
      |minor i j a b c| ≤ |minor i j x y z|)
    (hpl : ∃ r s : ℝ, ∀ k, (t k : ℝ) - a k = r * (b k - a k) + s * (c k - a k)) :
    t ∈ cosetSpan (range ![a, b, c]) := by
  obtain ⟨n₁, n₂, n₃, h₁, h₂, h₃, hsum, heq⟩ :=
    exists_coeff_of_minimal ha hb hc ht hmin hpl
  obtain ⟨N, hN⟩ : ∃ N, N = |minor i j a b c| := ⟨_, rfl⟩
  rw [← hN] at h₁ h₂ h₃ hsum heq
  have hN0 : 0 < N := hN ▸ abs_pos.2 hD
  have hmin' : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z ∈ Γ, minor i j x y z ≠ 0 → N ≤ |minor i j x y z| :=
    hN ▸ hmin
  -- the descent, for any numbering `(x, y, z)` of the vertices
  have key : ∀ (x y z : ι →₀ ℤ) (U V : ℤ), x ∈ Γ → y ∈ Γ → z ∈ Γ → |minor i j x y z| = N →
      0 ≤ U → 0 ≤ V → N • t = (N + U + V) • x - U • y - V • z →
      cosetSpan (range ![x, y, z]) ⊆ cosetSpan (range ![a, b, c]) →
      t ∈ cosetSpan (range ![a, b, c]) :=
    fun x y z U V hx hy hz hD' hU hV he hsub ↦
      hsub (mem_cosetSpan_of_minimal hΓ hN0 hmin' _ U V x y z t hx hy hz ht hD' hU hV rfl he)
  have hS : ∀ k, ![a, b, c] k ∈ cosetSpan (range ![a, b, c]) := fun k ↦
    subset_cosetSpan (mem_range_self k)
  have haS : a ∈ cosetSpan (range ![a, b, c]) := hS 0
  have hbS : b ∈ cosetSpan (range ![a, b, c]) := hS 1
  have hcS : c ∈ cosetSpan (range ![a, b, c]) := hS 2
  have reflect := fun {x y z : ι →₀ ℤ} {k l m : ℤ} ↦
    mem_of_one_neg hΓ hN0 hmin' (S := range ![a, b, c])
      (fun _ _ _ ↦ cosetSpan_triple_subset) (x := x) (y := y) (z := z) (t := t)
      (k := k) (l := l) (m := m)
  have hDb : |minor i j b c a| = N := by rw [minor_rotate, hN]
  have hDc : |minor i j c a b| = N := by rw [← minor_rotate, hN]
  rw [le_abs] at h₁ h₂ h₃
  rcases (by omega : (n₂ ≤ 0 ∧ n₃ ≤ 0) ∨ (n₃ ≤ 0 ∧ n₁ ≤ 0) ∨ (n₁ ≤ 0 ∧ n₂ ≤ 0) ∨
      (N ≤ n₁ ∧ N ≤ n₂ ∧ n₃ < 0) ∨ (N ≤ n₂ ∧ N ≤ n₃ ∧ n₁ < 0) ∨
      (N ≤ n₃ ∧ N ≤ n₁ ∧ n₂ < 0)) with
    ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ | ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩
  · refine key a b c (-n₂) (-n₃) ha hb hc hN.symm (by omega) (by omega) ?_
      (cosetSpan_triple_subset haS hbS hcS)
    obtain rfl : n₁ = N - n₂ - n₃ := by omega
    rw [heq]; module
  · refine key b c a (-n₃) (-n₁) hb hc ha hDb (by omega) (by omega) ?_
      (cosetSpan_triple_subset hbS hcS haS)
    obtain rfl : n₂ = N - n₃ - n₁ := by omega
    rw [heq]; module
  · refine key c a b (-n₁) (-n₂) hc ha hb hDc (by omega) (by omega) ?_
      (cosetSpan_triple_subset hcS haS hbS)
    obtain rfl : n₃ = N - n₁ - n₂ := by omega
    rw [heq]; module
  · exact reflect ha hb hc ht hN.symm k₁ k₂ k₃ hsum heq haS hbS hcS
  · exact reflect hb hc ha ht hDb k₁ k₂ k₃ (by omega) (by rw [heq]; abel) hbS hcS haS
  · exact reflect hc ha hb ht hDc k₁ k₂ k₃ (by omega) (by rw [heq]; abel) hcS haS hbS

/-- **Lemma 3.9.** The `2`-completion of a set `T` of dimension two is `Λ(T) ∩ ℕ₀^d`. -/
theorem lemma_3_9 {T : Set (ι →₀ ℤ)} (hT : T ⊆ cone ι) (h : HasDim T 2) :
    nCompletion 2 T = cosetSpan T ∩ cone ι := by
  refine Subset.antisymm nCompletion_subset fun β ⟨hβ, hβc⟩ ↦ ?_
  have hΓ : nExt 2 (nCompletion 2 T) = nCompletion 2 T := nExt_nCompletion
  have hTΓ : T ⊆ nCompletion 2 T := subset_nCompletion hT
  obtain ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, ⟨i, j, hD₀⟩, hplane⟩ := exists_minor_ne_zero h
  -- a triangle of points of the completion with a minimal nonzero minor
  have hex : ∃ n : ℕ, ∃ a ∈ nCompletion 2 T, ∃ b ∈ nCompletion 2 T, ∃ c ∈ nCompletion 2 T,
      minor i j a b c ≠ 0 ∧ (minor i j a b c).natAbs = n :=
    ⟨_, a₀, hTΓ ha₀, b₀, hTΓ hb₀, c₀, hTΓ hc₀, hD₀, rfl⟩
  classical
  obtain ⟨a, ha, b, hb, c, hc, hD, hn⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ nCompletion 2 T, ∀ y ∈ nCompletion 2 T, ∀ z ∈ nCompletion 2 T,
      minor i j x y z ≠ 0 → |minor i j a b c| ≤ |minor i j x y z| := fun x hx y hy z hz h0 ↦ by
    have := Nat.find_min' hex ⟨x, hx, y, hy, z, hz, h0, rfl⟩
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hn]
    exact_mod_cast this
  have hplaneΓ : ∀ t ∈ nCompletion 2 T, ∃ r s : ℝ, ∀ k,
      (t k : ℝ) - a₀ k = r * (b₀ k - a₀ k) + s * (c₀ k - a₀ k) := fun t ht ↦
    plane_of_mem_cosetSpan hplane (nCompletion_subset ht).1
  -- all the points of the completion are in the coset generated by this triangle
  have hsub : nCompletion 2 T ⊆ cosetSpan (range ![a, b, c]) := fun t ht ↦ by
    refine mem_cosetSpan_of_plane hΓ ha hb hc ht hD hmin ?_
    -- the plane of `(a, b, c)` is the plane of `(a₀, b₀, c₀)`
    exact plane_of_triangle (i := i) (j := j) hD (hplaneΓ a ha) (hplaneΓ b hb) (hplaneΓ c hc)
      (hplaneΓ t ht)
  have hβ' : β ∈ cosetSpan (range ![a, b, c]) :=
    cosetSpan_subset (isCoset_cosetSpan (range_nonempty _)) (hTΓ.trans hsub) hβ
  obtain ⟨k, l, m, hs, rfl⟩ := mem_cosetSpan_triple.1 hβ'
  exact mem_of_combination hΓ ha hb hc hs hβc

end IdempotentHardy
