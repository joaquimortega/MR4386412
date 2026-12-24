/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Extension

/-!
# Sets of codimension zero in `ℕ₀²` and `ℕ₀³`: Lemmas 3.10 and 3.11

## Implementation notes

* Lemma 3.11 does not follow the seven cases of the paper (NOTEBOOK: in Case 5 the index need not
  increase, and it is not shown that the iterations stop). The vectors are changed by
  `2`-extensions as in the paper, but the quantity that improves is the determinant `affDet`;
  Dickson's lemma then gives the translation vector.
* In `exists_negIndex_lt`, if the two vectors have the same signs the new pair is `(v, u - v)`
  (NOTEBOOK: the paper takes `(v₁, v₁ - v₂)`, which has the same negativity index).
* The two finite lists of combinations in `exists_two_extension` are linear arithmetic on twelve
  integers, proved by `omega`.
-/

open Set

public section

namespace IdempotentHardy

/-- In a set closed under `1`-extensions, `a + b - c` is in the set if it is in the cone. -/
private theorem add_sub_mem_of_nExt_one_eq {ι : Type*} {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 1 Γ = Γ)
    {a b c : ι →₀ ℤ} (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (h : a + b - c ∈ cone ι) :
    a + b - c ∈ Γ := by
  rw [← hΓ, nExt_one_eq]
  exact ⟨h, a, ha, b, hb, c, hc, rfl⟩

/-- The two cases of the step of Lemma 3.10 in which both vectors have entries of both signs. -/
private theorem exists_negIndex_lt_aux {Γ : Set (Fin 2 →₀ ℤ)} (hΓ : nExt 1 Γ = Γ)
    {α u v : Fin 2 →₀ ℤ} (hα : α ∈ Γ) (hu : α + u ∈ Γ) (hv : α + v ∈ Γ) {i j : Fin 2}
    (hij : i ≠ j) (h : u i * v j - u j * v i ≠ 0) (hui : 0 < u i) (huj : u j < 0)
    (hv' : 0 < v i ∧ v j < 0 ∧ v i ≤ u i ∨ v i < 0 ∧ 0 < v j) :
    (∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ α + w ∈ Γ) ∨
      ∃ u' v', α + u' ∈ Γ ∧ α + v' ∈ Γ ∧ u' i * v' j - u' j * v' i ≠ 0 ∧
        negIndex u v < negIndex u' v' := by
  have hcone : Γ ⊆ cone (Fin 2) := hΓ ▸ nExt_subset_cone
  have hsum : ∀ f : Fin 2 → ℤ, ∑ k, f k = f i + f j := fun f ↦ by
    rw [Fin.sum_univ_two]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · rfl
    · exact add_comm _ _
  have hforall : ∀ P : Fin 2 → Prop, P i → P j → ∀ k, P k := fun P hi hj k ↦ by
    obtain rfl | rfl : k = i ∨ k = j := by omega
    exacts [hi, hj]
  have hαi := hcone hα i
  have hui' := hcone hu i
  have huj' := hcone hu j
  have hvi' := hcone hv i
  have hvj' := hcone hv j
  simp only [Finsupp.add_apply] at hui' huj' hvi' hvj'
  obtain ⟨hvi, hvj, hle⟩ | ⟨hvi, hvj⟩ := hv'
  · have hmem : α + (u - v) ∈ Γ := by
      have e : α + (u - v) = (α + u) + α - (α + v) := by abel
      rw [e]
      refine add_sub_mem_of_nExt_one_eq hΓ hu hα hv (e ▸ hforall _ ?_ ?_) <;>
        simp only [Finsupp.add_apply, Finsupp.sub_apply] <;> omega
    by_cases hd : u j < v j
    · refine Or.inr ⟨v, u - v, hv, hmem, ?_, ?_⟩
      · simp only [Finsupp.sub_apply]
        intro h0
        apply h
        linear_combination -h0
      · simp only [negIndex, hsum, Finsupp.sub_apply]
        omega
    · refine Or.inl ⟨u - v, fun h0 ↦ h ?_, hforall _ ?_ ?_, hmem⟩
      · rw [sub_eq_zero.1 h0, mul_comm, sub_self]
      · simp only [Finsupp.sub_apply]; omega
      · simp only [Finsupp.sub_apply]; omega
  · have hmem : α + (u + v) ∈ Γ := by
      have e : α + (u + v) = (α + u) + (α + v) - α := by abel
      rw [e]
      refine add_sub_mem_of_nExt_one_eq hΓ hu hv hα (e ▸ hforall _ ?_ ?_) <;>
        simp only [Finsupp.add_apply] <;> omega
    refine Or.inr ⟨u, u + v, hu, hmem, ?_, ?_⟩
    · simp only [Finsupp.add_apply]
      intro h0
      apply h
      linear_combination h0
    · simp only [negIndex, hsum, Finsupp.add_apply]
      omega

/-- The step of Lemma 3.10. If `u`, `v` are linearly independent vectors with `α`, `α + u`, `α + v`
in a set `Γ` with `E_1(Γ) = Γ`, then either `Γ` contains `α + w` for a nonzero `w` with nonnegative
entries, or there is such a pair with a larger negativity index. -/
theorem exists_negIndex_lt {Γ : Set (Fin 2 →₀ ℤ)} (hΓ : nExt 1 Γ = Γ) {α u v : Fin 2 →₀ ℤ}
    (hα : α ∈ Γ) (hu : α + u ∈ Γ) (hv : α + v ∈ Γ) (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    (∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ α + w ∈ Γ) ∨
      ∃ u' v', α + u' ∈ Γ ∧ α + v' ∈ Γ ∧ u' 0 * v' 1 - u' 1 * v' 0 ≠ 0 ∧
        negIndex u v < negIndex u' v' := by
  have hcone : Γ ⊆ cone (Fin 2) := hΓ ▸ nExt_subset_cone
  have key : ∀ z, α + z ∈ Γ → z ≠ 0 → (∀ i, 0 ≤ z i) ∨ (∀ i, z i ≤ 0) →
      ∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ α + w ∈ Γ := by
    rintro z hz h0 (hpos | hneg)
    · exact ⟨z, h0, hpos, hz⟩
    · have hc : -z ∈ cone (Fin 2) := fun i ↦ by
        rw [Finsupp.neg_apply]; exact neg_nonneg.2 (hneg i)
      have e : α + -z = α + α - (α + z) := by abel
      refine ⟨-z, neg_ne_zero.2 h0, hc, e ▸ ?_⟩
      refine add_sub_mem_of_nExt_one_eq hΓ hα hα hz (e ▸ fun i ↦ ?_)
      exact add_nonneg (hcone hα i) (hc i)
  have hu0 : u ≠ 0 := by rintro rfl; simp at h
  have hv0 : v ≠ 0 := by rintro rfl; simp at h
  by_cases hu' : (∀ i, 0 ≤ u i) ∨ (∀ i, u i ≤ 0)
  · exact Or.inl (key u hu hu0 hu')
  by_cases hv' : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)
  · exact Or.inl (key v hv hv0 hv')
  simp only [not_or, Fin.forall_fin_two, not_and_or, not_le] at hu' hv'
  obtain ⟨i, j, hij, hui, huj, h', hdet⟩ : ∃ i j : Fin 2, i ≠ j ∧ 0 < u i ∧ u j < 0 ∧
      (0 < v i ∧ v j < 0 ∨ v i < 0 ∧ 0 < v j) ∧ u i * v j - u j * v i ≠ 0 := by
    have hv'' : 0 < v 0 ∧ v 1 < 0 ∨ v 0 < 0 ∧ 0 < v 1 := by omega
    obtain hu'' | hu'' : 0 < u 0 ∧ u 1 < 0 ∨ 0 < u 1 ∧ u 0 < 0 := by omega
    · exact ⟨0, 1, by decide, hu''.1, hu''.2, hv'', h⟩
    · exact ⟨1, 0, by decide, hu''.1, hu''.2, by omega, fun h0 ↦ h (by linear_combination -h0)⟩
  have hback : ∀ a b : Fin 2 →₀ ℤ, a i * b j - a j * b i ≠ 0 → a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro a b hab h0
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · exact hab h0
    · exact hab (by linear_combination -h0)
  have main : (∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ α + w ∈ Γ) ∨
      ∃ u' v', α + u' ∈ Γ ∧ α + v' ∈ Γ ∧ u' i * v' j - u' j * v' i ≠ 0 ∧
        negIndex u v < negIndex u' v' := by
    by_cases hle : 0 < v i → v i ≤ u i
    · exact exists_negIndex_lt_aux hΓ hα hu hv hij hdet hui huj (by omega)
    · have hcomm : negIndex u v = negIndex v u := by simp only [negIndex, min_comm]
      rw [hcomm]
      exact exists_negIndex_lt_aux hΓ hα hv hu hij (fun h0 ↦ hdet (by linear_combination -h0))
        (by omega) (by omega) (Or.inl ⟨hui, huj, by omega⟩)
  exact main.imp_right fun ⟨u', v', h1, h2, h3, h4⟩ ↦ ⟨u', v', h1, h2, hback _ _ h3, h4⟩


/-- The determinant with the rows `(1, x j)`. -/
private def affDet {d : ℕ} (x : Fin (d + 1) → Fin d → ℤ) : ℤ :=
  (Matrix.of fun j ↦ (Fin.cons 1 (x j) : Fin (d + 1) → ℤ)).det

/-- `d + 1` points of `ℤ^d` are affinely independent if and only if `affDet` does not vanish. -/
private theorem affineIndependent_iff_affDet_ne_zero {d : ℕ} (x : Fin (d + 1) → Fin d → ℤ) :
    AffineIndependent ℝ (fun j i ↦ (x j i : ℝ)) ↔ affDet x ≠ 0 := by
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun j ↦ (Fin.cons 1 (x j) : Fin (d + 1) → ℤ) with hA
  set B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := A.map (Int.castRingHom ℝ) with hB
  have hdet : B.det = (affDet x : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have h0 : ∀ g : Fin (d + 1) → ℝ, ∑ j, g j • B.row j = 0 ↔
      ∑ j, g j = 0 ∧ ∑ j, g j • (fun i ↦ (x j i : ℝ)) = 0 := by
    intro g
    simp [funext_iff, Fin.forall_fin_succ, hB, hA, Matrix.row]
  have h1 : AffineIndependent ℝ (fun j i ↦ (x j i : ℝ)) ↔ LinearIndependent ℝ B.row := by
    rw [affineIndependent_iff_of_fintype, Fintype.linearIndependent_iff]
    refine forall_congr' fun g ↦ ?_
    rw [h0, and_imp]
    refine imp_congr_right fun hg ↦ ?_
    rw [Finset.weightedVSub_eq_linear_combination _ hg]
  rw [h1, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet,
    isUnit_iff_ne_zero, Int.cast_ne_zero]

/-- No coordinate is constant on `d + 1` affinely independent points of `ℤ^d`. -/
private theorem exists_apply_lt_of_affDet_ne_zero {d : ℕ} {x : Fin (d + 1) → Fin d → ℤ}
    (h : affDet x ≠ 0) (i : Fin d) : ∃ j k, x j i < x k i := by
  by_contra! hc
  apply h
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun j ↦ (Fin.cons 1 (x j) : Fin (d + 1) → ℤ) with hA
  have h1 := Matrix.det_updateCol_add_smul_self A (Fin.succ_ne_zero i) (-x 0 i)
  rw [affDet, ← hA, ← h1]
  refine Matrix.det_eq_zero_of_column_eq_zero i.succ fun k ↦ ?_
  have : x k i = x 0 i := le_antisymm (hc 0 k) (hc k 0)
  simp [hA, this]

/-- The end of the proofs of Lemmas 3.10 and 3.11: if `Γ` is closed under `1`-extensions, is
invariant by the translation by `w ≥ 0`, and contains `x`, `y` with `y - x` positive where `w`
vanishes, then it contains a point beyond every point of `Γ`. -/
private theorem exists_forall_pos_sub {d : ℕ} {Γ : Set (Fin d →₀ ℤ)} (hΓ : nExt 1 Γ = Γ)
    {w x y α : Fin d →₀ ℤ} (hw : w ∈ cone (Fin d)) (hstep : ∀ z ∈ Γ, z + w ∈ Γ)
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hxy : ∀ i, w i = 0 → x i < y i) (hα : α ∈ Γ) :
    ∃ β ∈ Γ, ∀ i, 0 < (β - α) i := by
  have hcone : Γ ⊆ cone (Fin d) := hΓ ▸ nExt_subset_cone
  set m : ℕ := ∑ i, (x i).toNat + 1
  have hmem : ∀ k : ℕ, y + k • w ∈ Γ := fun k ↦ by
    induction k with
    | zero => simpa using hy
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hstep _ ih
  have hpos : ∀ i, 0 < (y + m • w - x) i := fun i ↦ by
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hyi := hcone hy i
    obtain h0 | h0 : w i = 0 ∨ 0 < w i := (hw i).eq_or_lt.imp Eq.symm id
    · have := hxy i h0
      rw [h0, mul_zero]; omega
    · have h1 : (x i).toNat < m :=
        Nat.lt_succ_of_le (Finset.single_le_sum (f := fun k ↦ (x k).toNat) (by simp)
          (Finset.mem_univ i))
      have h2 : (m : ℤ) ≤ m * w i := le_mul_of_one_le_right (by positivity) h0
      omega
  refine ⟨α + (y + m • w - x), ?_, fun i ↦ by rw [add_sub_cancel_left]; exact hpos i⟩
  have e : α + (y + m • w - x) = α + (y + m • w) - x := by abel
  rw [e]
  refine add_sub_mem_of_nExt_one_eq hΓ hα (hmem m) hx (e ▸ fun i ↦ ?_)
  exact add_nonneg (hcone hα i) (hpos i).le

/-- A set closed under `1`-extensions that contains three points in general position, `α` among
them, contains `α + w` for a nonzero `w ≥ 0`. -/
private theorem exists_add_mem_of_det_ne_zero {Γ : Set (Fin 2 →₀ ℤ)} (hΓ : nExt 1 Γ = Γ)
    {α u v : Fin 2 →₀ ℤ} (hα : α ∈ Γ) (hu : α + u ∈ Γ) (hv : α + v ∈ Γ)
    (h : u 0 * v 1 - u 1 * v 0 ≠ 0) : ∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ α + w ∈ Γ := by
  induction hn : (-negIndex u v).toNat using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    obtain hw | ⟨u', v', hu', hv', h', hlt⟩ := exists_negIndex_lt hΓ hα hu hv h
    · exact hw
    · have : negIndex u' v' ≤ 0 := Finset.sum_nonpos fun _ _ ↦ min_le_left _ _
      exact ih _ (by omega) hu' hv' h' rfl

/-- **Lemma 3.10.** Let `T` be a set of three affinely independent points of `ℕ₀²`. For every `α` in
`T` there is `β` in `E_1^∞(T)` such that the entries of `β - α` are positive. -/
theorem lemma_3_10 {a : Fin 3 → Fin 2 →₀ ℤ} (ha : ∀ j, a j ∈ cone (Fin 2))
    (h : AffineIndependent ℝ fun j (i : Fin 2) ↦ (a j i : ℝ)) (j : Fin 3) :
    ∃ β ∈ nCompletion 1 (range a), ∀ i, 0 < (β - a j) i := by
  have hT : range a ⊆ cone (Fin 2) := range_subset_iff.2 ha
  set Γ := nCompletion 1 (range a)
  have hΓ : nExt 1 Γ = Γ := nExt_nCompletion hT
  have haΓ : ∀ k, a k ∈ Γ := fun k ↦ subset_nCompletion hT (mem_range_self k)
  have hdet := (affineIndependent_iff_affDet_ne_zero fun k ↦ ⇑(a k)).1 h
  obtain ⟨w, hw0, hw, hαw⟩ : ∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ a j + w ∈ Γ := by
    refine exists_add_mem_of_det_ne_zero hΓ (haΓ j) (u := a (j + 1) - a j)
      (v := a (j + 2) - a j) (by rw [add_sub_cancel]; exact haΓ _)
      (by rw [add_sub_cancel]; exact haΓ _) fun h0 ↦ hdet ?_
    simp only [Finsupp.sub_apply] at h0
    rw [affDet, Matrix.det_fin_three]
    have h2 : ∀ y : Fin 2 → ℤ, (Fin.cons 1 y : Fin 3 → ℤ) 2 = y 1 := fun _ ↦ rfl
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_one, h2]
    fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceAdd] at h0 <;> linear_combination h0
  have hstep : ∀ z ∈ Γ, z + w ∈ Γ := fun z hz ↦ by
    have e : z + w = z + (a j + w) - a j := by abel
    rw [e]
    refine add_sub_mem_of_nExt_one_eq hΓ hz hαw (haΓ j) (e ▸ fun i ↦ ?_)
    exact add_nonneg (nCompletion_subset hz |>.2 i) (hw i)
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Γ, ∃ y ∈ Γ, ∀ i, w i = 0 → x i < y i := by
    by_cases h0 : ∃ i, w i = 0
    · obtain ⟨i, hi⟩ := h0
      obtain ⟨k, l, hkl⟩ := exists_apply_lt_of_affDet_ne_zero hdet i
      refine ⟨a k, haΓ k, a l, haΓ l, fun i' hi' ↦ ?_⟩
      obtain rfl : i' = i := by
        by_contra hne
        refine hw0 (Finsupp.ext fun m ↦ ?_)
        obtain rfl | rfl : m = i ∨ m = i' := by omega
        exacts [hi, hi']
      exact hkl
    · exact ⟨a j, haΓ j, a j, haΓ j, fun i hi ↦ (h0 ⟨i, hi⟩).elim⟩
  exact exists_forall_pos_sub hΓ hw hstep hx hy hxy (haΓ j)

/-- A set of dimension `d` in `ℤ^d`, `d ≠ 0`, contains `d + 1` affinely independent points. -/
private theorem exists_affineIndependent_of_hasDim {d : ℕ} (hd : d ≠ 0)
    {T : Set (Fin d →₀ ℤ)} (h : HasDim T d) : ∃ a : Fin (d + 1) → Fin d →₀ ℤ,
      (∀ j, a j ∈ T) ∧ AffineIndependent ℝ fun j i ↦ (a j i : ℝ) := by
  set f : (Fin d →₀ ℤ) → Fin d → ℝ := fun α i ↦ (α i : ℝ)
  have hrank : Module.finrank ℝ (vectorSpan ℝ (f '' T)) = d := Module.finrank_eq_of_rank_eq h
  obtain ⟨t, hts, hspan, hind⟩ := exists_affineIndependent ℝ (Fin d → ℝ) (f '' T)
  have : Finite t := ((finite_vectorSpan_iff_setFinite ℝ hind).1 inferInstance).to_subtype
  have := Fintype.ofFinite t
  have hvs : vectorSpan ℝ (range ((↑) : t → Fin d → ℝ)) = vectorSpan ℝ (f '' T) := by
    rw [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan]
  have : Nonempty t := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [range_eq_empty, vectorSpan_empty] at hvs
    rw [← hvs, finrank_bot] at hrank
    exact hd hrank.symm
  have hcard : Fintype.card t = d + 1 := by
    rw [← hind.finrank_vectorSpan_add_one, hvs, hrank]
  let e : Fin (d + 1) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have he : ∀ j, ∃ α ∈ T, f α = e j := fun j ↦ hts (e j).property
  choose a haT ha using he
  refine ⟨a, haT, ?_⟩
  have : (fun j i ↦ (a j i : ℝ)) = ((↑) : t → Fin d → ℝ) ∘ e := funext ha
  rw [this]
  exact hind.comp_embedding e.toEmbedding

/-- If the `n`-completions of `d + 1` affinely independent points of `ℕ₀^d` contain points beyond
these, then the `n`-completion of a set `T` of dimension `d` is `Λ(T) ∩ ℕ₀^d`. -/
private theorem nCompletion_eq_of_exists_pos {d n : ℕ} (hd : d ≠ 0) (hn : 1 ≤ n)
    (H : ∀ a : Fin (d + 1) → Fin d →₀ ℤ, (∀ j, a j ∈ cone (Fin d)) →
      (AffineIndependent ℝ fun j i ↦ (a j i : ℝ)) →
      ∀ j, ∃ β ∈ nCompletion n (range a), ∀ i, 0 < (β - a j) i)
    {T : Set (Fin d →₀ ℤ)} (hT : T ⊆ cone (Fin d)) (h : HasDim T d) :
    nCompletion n T = cosetSpan T ∩ cone (Fin d) := by
  obtain ⟨a, haT, hind⟩ := exists_affineIndependent_of_hasDim hd h
  obtain ⟨β, hβ, hpos⟩ := H a (fun j ↦ hT (haT j)) hind 0
  have hsub : nCompletion n (range a) ⊆ nCompletion n T :=
    nCompletion_subset_of_nExt_eq
      (range_subset_iff.2 fun j ↦ subset_nCompletion hT (haT j)) (nExt_nCompletion hT)
  exact (lemma_3_3 hn hT (subset_nCompletion hT (haT 0)) (hsub hβ) hpos).1

/-- The `1`-completion of a two-dimensional subset of `ℕ₀²` is `Λ(T) ∩ ℕ₀²`. -/
theorem nCompletion_one_eq_of_hasDim_two {T : Set (Fin 2 →₀ ℤ)} (hT : T ⊆ cone (Fin 2))
    (h : HasDim T 2) : nCompletion 1 T = cosetSpan T ∩ cone (Fin 2) :=
  nCompletion_eq_of_exists_pos two_ne_zero le_rfl (fun _ ↦ lemma_3_10) hT h

/-- The conclusion of `exists_two_extension`, from the coefficients `k₀`, …, `k₃` of the points
numbered by `e`. -/
private theorem two_extension_of_perm {x : Fin 4 → Fin 3 → ℤ} (e : Equiv.Perm (Fin 4))
    (k₀ k₁ k₂ k₃ : ℤ) (h1 : k₀ + k₁ + k₂ + k₃ = 1)
    (h3 : k₀.toNat + k₁.toNat + k₂.toNat + k₃.toNat ≤ 3)
    (h2 : 2 ≤ |k₀| ∨ 2 ≤ |k₁| ∨ 2 ≤ |k₂| ∨ 2 ≤ |k₃|)
    (h : ∀ i, 0 ≤ k₀ * x (e 0) i + k₁ * x (e 1) i + k₂ * x (e 2) i + k₃ * x (e 3) i) :
    ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
      ∀ i, 0 ≤ ∑ j, c j * x j i := by
  set k : Fin 4 → ℤ := ![k₀, k₁, k₂, k₃] with hk
  refine ⟨k ∘ e.symm, ?_, ?_, ?_, fun i ↦ ?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp e.symm k]
    simpa [hk, Fin.sum_univ_four] using h1
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp e.symm fun j ↦ (k j).toNat]
    simpa [hk, Fin.sum_univ_four] using h3
  · obtain h2 | h2 | h2 | h2 := h2
    exacts [⟨e 0, by simpa [hk] using h2⟩, ⟨e 1, by simpa [hk] using h2⟩,
      ⟨e 2, by simpa [hk] using h2⟩, ⟨e 3, by simpa [hk] using h2⟩]
  · rw [← Equiv.sum_comp e]
    simpa [hk, Fin.sum_univ_four] using h i

/-- The case of three different maximal points: the list of the five combinations, on the
coordinates of the points `a`, `b`, `c` and `p`. -/
private theorem three_maxima_list (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ p₁ p₂ p₃ : ℤ)
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hb₁ : 0 ≤ b₁) (hb₃ : 0 ≤ b₃) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hp₂ : 0 ≤ p₂) (h₃ : p₁ ≤ a₁) (h₄ : a₂ ≤ b₂) (h₅ : c₂ ≤ b₂)
    (h₆ : p₂ ≤ b₂) (h₈ : b₃ ≤ c₃) (h₉ : p₃ ≤ c₃) (hp : a₁ + b₁ + c₁ < 2 * p₁) (hq : 2 * p₂ < a₂) :
    (0 ≤ a₁ - b₁ + 2 * c₁ - p₁ ∧ 0 ≤ a₂ - b₂ + 2 * c₂ - p₂ ∧ 0 ≤ a₃ - b₃ + 2 * c₃ - p₃) ∨
    (0 ≤ 2 * a₁ + c₁ - 2 * p₁ ∧ 0 ≤ 2 * a₂ + c₂ - 2 * p₂ ∧ 0 ≤ 2 * a₃ + c₃ - 2 * p₃) ∨
    (0 ≤ -a₁ + 2 * b₁ - c₁ + p₁ ∧ 0 ≤ -a₂ + 2 * b₂ - c₂ + p₂ ∧
      0 ≤ -a₃ + 2 * b₃ - c₃ + p₃) ∨
    (0 ≤ 2 * a₁ - b₁ + c₁ - p₁ ∧ 0 ≤ 2 * a₂ - b₂ + c₂ - p₂ ∧ 0 ≤ 2 * a₃ - b₃ + c₃ - p₃) ∨
    (0 ≤ -a₁ + b₁ - c₁ + 2 * p₁ ∧ 0 ≤ -a₂ + b₂ - c₂ + 2 * p₂ ∧
      0 ≤ -a₃ + b₃ - c₃ + 2 * p₃) := by
  omega

/-- The case of two different maximal points: the list of the nine combinations, on the coordinates
of the points `a`, `c`, `p` and `q`. -/
private theorem two_maxima_list (a₁ a₂ a₃ c₁ c₂ c₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (ha₁ : 0 ≤ a₁) (ha₃ : 0 ≤ a₃) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) (h₂ : p₁ ≤ a₁)
    (h₃ : q₁ ≤ a₁) (h₅ : p₂ ≤ a₂) (h₆ : q₂ ≤ a₂) (h₈ : p₃ ≤ c₃)
    (h₉ : q₃ ≤ c₃) :
    (0 ≤ 2 * p₁ - c₁ ∧ 0 ≤ 2 * p₂ - c₂ ∧ 0 ≤ 2 * p₃ - c₃) ∨
    (0 ≤ 2 * q₁ - c₁ ∧ 0 ≤ 2 * q₂ - c₂ ∧ 0 ≤ 2 * q₃ - c₃) ∨
    (0 ≤ 2 * q₁ - p₁ ∧ 0 ≤ 2 * q₂ - p₂ ∧ 0 ≤ 2 * q₃ - p₃) ∨
    (0 ≤ 2 * p₁ - q₁ ∧ 0 ≤ 2 * p₂ - q₂ ∧ 0 ≤ 2 * p₃ - q₃) ∨
    (0 ≤ 2 * a₁ + c₁ - 2 * p₁ ∧ 0 ≤ 2 * a₂ + c₂ - 2 * p₂ ∧ 0 ≤ 2 * a₃ + c₃ - 2 * p₃) ∨
    (0 ≤ 2 * a₁ + c₁ - 2 * q₁ ∧ 0 ≤ 2 * a₂ + c₂ - 2 * q₂ ∧ 0 ≤ 2 * a₃ + c₃ - 2 * q₃) ∨
    (0 ≤ a₁ + 2 * c₁ - 2 * q₁ ∧ 0 ≤ a₂ + 2 * c₂ - 2 * q₂ ∧ 0 ≤ a₃ + 2 * c₃ - 2 * q₃) ∨
    (0 ≤ 2 * c₁ - 2 * p₁ + q₁ ∧ 0 ≤ 2 * c₂ - 2 * p₂ + q₂ ∧ 0 ≤ 2 * c₃ - 2 * p₃ + q₃) ∨
    (0 ≤ a₁ + 2 * c₁ - p₁ - q₁ ∧ 0 ≤ a₂ + 2 * c₂ - p₂ - q₂ ∧
      0 ≤ a₃ + 2 * c₃ - p₃ - q₃) := by
  omega

/-- `exists_two_extension` if the point `a` is maximal in the coordinates `i` and `j`, and the point
`c ≠ a` is maximal in the third coordinate `k`. -/
private theorem two_extension_of_two_maxima (x : Fin 4 → Fin 3 → ℤ) (hx : ∀ j i, 0 ≤ x j i)
    {a c : Fin 4} (hac : a ≠ c) {i j k : Fin 3} (hijk : ∀ l, l = i ∨ l = j ∨ l = k)
    (hi : ∀ m, x m i ≤ x a i) (hj : ∀ m, x m j ≤ x a j) (hk : ∀ m, x m k ≤ x c k) :
    ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
      ∀ i, 0 ≤ ∑ j, c j * x j i := by
  obtain ⟨e, rfl, rfl⟩ : ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = c := by
    have key : ∀ a c : Fin 4, a ≠ c → ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = c := by
      decide
    exact key a c hac
  have H : ∀ k₀ k₁ k₂ k₃ : ℤ, k₀ + k₁ + k₂ + k₃ = 1 →
      k₀.toNat + k₁.toNat + k₂.toNat + k₃.toNat ≤ 3 →
      2 ≤ |k₀| ∨ 2 ≤ |k₁| ∨ 2 ≤ |k₂| ∨ 2 ≤ |k₃| →
      (0 ≤ k₀ * x (e 0) i + k₁ * x (e 1) i + k₂ * x (e 2) i + k₃ * x (e 3) i ∧
        0 ≤ k₀ * x (e 0) j + k₁ * x (e 1) j + k₂ * x (e 2) j + k₃ * x (e 3) j ∧
        0 ≤ k₀ * x (e 0) k + k₁ * x (e 1) k + k₂ * x (e 2) k + k₃ * x (e 3) k) →
      ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
        ∀ i, 0 ≤ ∑ j, c j * x j i := fun k₀ k₁ k₂ k₃ h1 h3 h2 h ↦ by
    refine two_extension_of_perm e k₀ k₁ k₂ k₃ h1 h3 h2 fun l ↦ ?_
    obtain rfl | rfl | rfl := hijk l
    exacts [h.1, h.2.1, h.2.2]
  obtain h | h | h | h | h | h | h | h | h := two_maxima_list
    (x (e 0) i) (x (e 0) j) (x (e 0) k) (x (e 1) i) (x (e 1) j) (x (e 1) k)
    (x (e 2) i) (x (e 2) j) (x (e 2) k) (x (e 3) i) (x (e 3) j) (x (e 3) k)
    (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _)
    (hi _) (hi _) (hj _) (hj _) (hk _) (hk _)
  · exact H 0 (-1) 2 0 (by decide) (by decide) (by decide) (by omega)
  · exact H 0 (-1) 0 2 (by decide) (by decide) (by decide) (by omega)
  · exact H 0 0 (-1) 2 (by decide) (by decide) (by decide) (by omega)
  · exact H 0 0 2 (-1) (by decide) (by decide) (by decide) (by omega)
  · exact H 2 1 (-2) 0 (by decide) (by decide) (by decide) (by omega)
  · exact H 2 1 0 (-2) (by decide) (by decide) (by decide) (by omega)
  · exact H 1 2 0 (-2) (by decide) (by decide) (by decide) (by omega)
  · exact H 0 2 (-2) 1 (by decide) (by decide) (by decide) (by omega)
  · exact H 1 2 (-1) (-1) (by decide) (by decide) (by decide) (by omega)

/-- `exists_two_extension` for three different maximal points `a`, `b`, `c` of the coordinates `i`,
`j`, `k`, if `2 p_i > a_i + b_i + c_i` and `2 p_j < a_j` for the fourth point `p`. -/
private theorem two_extension_of_three_maxima (x : Fin 4 → Fin 3 → ℤ) (hx : ∀ j i, 0 ≤ x j i)
    (e : Equiv.Perm (Fin 4)) {i j k : Fin 3} (hijk : ∀ l, l = i ∨ l = j ∨ l = k)
    (hi : ∀ m, x m i ≤ x (e 0) i) (hj : ∀ m, x m j ≤ x (e 1) j) (hk : ∀ m, x m k ≤ x (e 2) k)
    (hp : x (e 0) i + x (e 1) i + x (e 2) i < 2 * x (e 3) i) (hq : 2 * x (e 3) j < x (e 0) j) :
    ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
      ∀ i, 0 ≤ ∑ j, c j * x j i := by
  have H : ∀ k₀ k₁ k₂ k₃ : ℤ, k₀ + k₁ + k₂ + k₃ = 1 →
      k₀.toNat + k₁.toNat + k₂.toNat + k₃.toNat ≤ 3 →
      2 ≤ |k₀| ∨ 2 ≤ |k₁| ∨ 2 ≤ |k₂| ∨ 2 ≤ |k₃| →
      (0 ≤ k₀ * x (e 0) i + k₁ * x (e 1) i + k₂ * x (e 2) i + k₃ * x (e 3) i ∧
        0 ≤ k₀ * x (e 0) j + k₁ * x (e 1) j + k₂ * x (e 2) j + k₃ * x (e 3) j ∧
        0 ≤ k₀ * x (e 0) k + k₁ * x (e 1) k + k₂ * x (e 2) k + k₃ * x (e 3) k) →
      ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
        ∀ i, 0 ≤ ∑ j, c j * x j i := fun k₀ k₁ k₂ k₃ h1 h3 h2 h ↦ by
    refine two_extension_of_perm e k₀ k₁ k₂ k₃ h1 h3 h2 fun l ↦ ?_
    obtain rfl | rfl | rfl := hijk l
    exacts [h.1, h.2.1, h.2.2]
  obtain h | h | h | h | h := three_maxima_list
    (x (e 0) i) (x (e 0) j) (x (e 0) k) (x (e 1) i) (x (e 1) j) (x (e 1) k)
    (x (e 2) i) (x (e 2) j) (x (e 2) k) (x (e 3) i) (x (e 3) j) (x (e 3) k)
    (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _) (hx _ _)
    (hi _) (hj _) (hj _) (hj _) (hk _) (hk _) hp hq
  · exact H 1 (-1) 2 (-1) (by decide) (by decide) (by decide) (by omega)
  · exact H 2 0 1 (-2) (by decide) (by decide) (by decide) (by omega)
  · exact H (-1) 2 (-1) 1 (by decide) (by decide) (by decide) (by omega)
  · exact H 2 (-1) 1 (-1) (by decide) (by decide) (by decide) (by omega)
  · exact H (-1) 1 (-1) 2 (by decide) (by decide) (by decide) (by omega)

/-- `exists_two_extension` for three different maximal points, if `2 p_i > a_i + b_i + c_i`. -/
private theorem two_extension_of_sum_lt (x : Fin 4 → Fin 3 → ℤ) (hx : ∀ j i, 0 ≤ x j i)
    (e : Equiv.Perm (Fin 4)) {i j k : Fin 3} (hijk : ∀ l, l = i ∨ l = j ∨ l = k)
    (hi : ∀ m, x m i ≤ x (e 0) i) (hj : ∀ m, x m j ≤ x (e 1) j) (hk : ∀ m, x m k ≤ x (e 2) k)
    (hp : x (e 0) i + x (e 1) i + x (e 2) i < 2 * x (e 3) i) :
    ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
      ∀ i, 0 ≤ ∑ j, c j * x j i := by
  by_cases hq : 2 * x (e 3) j < x (e 0) j
  · exact two_extension_of_three_maxima x hx e hijk hi hj hk hp hq
  by_cases hr : 2 * x (e 3) k < x (e 0) k
  · set e' : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans e
    have h0 : e' 0 = e 0 := congrArg e (by decide)
    have h1 : e' 1 = e 2 := congrArg e (by decide)
    have h2 : e' 2 = e 1 := congrArg e (by decide)
    have h3 : e' 3 = e 3 := congrArg e (by decide)
    refine two_extension_of_three_maxima x hx e' (i := i) (j := k) (k := j)
      (fun l ↦ (hijk l).imp_right Or.symm) (by rwa [h0]) (by rwa [h1]) (by rwa [h2]) ?_
      (by rwa [h0, h3])
    rw [h0, h1, h2, h3]
    omega
  refine two_extension_of_perm e (-1) 0 0 2 (by decide) (by decide) (by decide) fun l ↦ ?_
  have := hx (e 1) i
  have := hx (e 2) i
  have := hi (e 0)
  obtain rfl | rfl | rfl := hijk l <;> omega

/-- The key step of Lemma 3.11: for four points of `ℕ₀³` there is a `2`-extension
`∑ c_j x_j ∈ ℕ₀³`, with `∑ c_j = 1` and `∑ c_j^+ ≤ 3`, in which some coefficient has absolute value
at least two. -/
theorem exists_two_extension (x : Fin 4 → Fin 3 → ℤ) (hx : ∀ j i, 0 ≤ x j i) :
    ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
      ∀ i, 0 ≤ ∑ j, c j * x j i := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun m ↦ x m 0
  obtain ⟨b, hb⟩ := Finite.exists_max fun m ↦ x m 1
  obtain ⟨c, hc⟩ := Finite.exists_max fun m ↦ x m 2
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      obtain ⟨p, hp⟩ := exists_ne a
      obtain ⟨e, rfl, rfl⟩ : ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = p := by
        have key : ∀ a p : Fin 4, p ≠ a → ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = p := by
          decide
        exact key a p hp
      refine two_extension_of_perm e 2 (-1) 0 0 (by decide) (by decide) (by decide) fun l ↦ ?_
      have hle : x (e 1) l ≤ x (e 0) l := by
        obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        exacts [ha _, hb _, hc _]
      have := hx (e 0) l
      omega
    · exact two_extension_of_two_maxima x hx hac (i := 0) (j := 1) (k := 2) (by decide) ha hb hc
  by_cases hac : a = c
  · subst hac
    exact two_extension_of_two_maxima x hx hab (i := 0) (j := 2) (k := 1) (by decide) ha hc hb
  by_cases hbc : b = c
  · subst hbc
    exact two_extension_of_two_maxima x hx (Ne.symm hab) (i := 1) (j := 2) (k := 0) (by decide)
      hb hc ha
  obtain ⟨e, rfl, rfl, rfl⟩ : ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = b ∧ e 2 = c := by
    have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = b ∧ e 2 = c := by
      decide
    exact key a b c hab hac hbc
  by_cases hgood : ∀ l, 0 ≤ x (e 0) l + x (e 1) l + x (e 2) l - 2 * x (e 3) l
  · refine two_extension_of_perm e 1 1 1 (-2) (by decide) (by decide) (by decide) fun l ↦ ?_
    have := hgood l
    omega
  obtain ⟨l, hl⟩ := not_forall.1 hgood
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · exact two_extension_of_sum_lt x hx e (i := 0) (j := 1) (k := 2) (by decide) ha hb hc
      (by omega)
  · set e' : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans e
    have h0 : e' 0 = e 1 := congrArg e (by decide)
    have h1 : e' 1 = e 0 := congrArg e (by decide)
    have h2 : e' 2 = e 2 := congrArg e (by decide)
    have h3 : e' 3 = e 3 := congrArg e (by decide)
    refine two_extension_of_sum_lt x hx e' (i := 1) (j := 0) (k := 2) (by decide) (by rwa [h0])
      (by rwa [h1]) (by rwa [h2]) ?_
    rw [h0, h1, h2, h3]
    omega
  · set e' : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans e
    have h0 : e' 0 = e 2 := congrArg e (by decide)
    have h1 : e' 1 = e 1 := congrArg e (by decide)
    have h2 : e' 2 = e 0 := congrArg e (by decide)
    have h3 : e' 3 = e 3 := congrArg e (by decide)
    refine two_extension_of_sum_lt x hx e' (i := 2) (j := 1) (k := 0) (by decide) (by rwa [h0])
      (by rwa [h1]) (by rwa [h2]) ?_
    rw [h0, h1, h2, h3]
    omega

/-- In a set closed under `2`-extensions, a combination `∑ c_j x_j` of its points with
`∑ c_j = 1` and `∑ c_j^+ ≤ 3` is in the set if it is in the cone. -/
private theorem sum_smul_mem_of_nExt_two_eq {ι : Type*} {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ)
    {x : Fin 4 → ι →₀ ℤ} (hx : ∀ j, x j ∈ Γ) {c : Fin 4 → ℤ} (h1 : ∑ j, c j = 1)
    (h3 : ∑ j, (c j).toNat ≤ 3) (h : ∑ j, c j • x j ∈ cone ι) : ∑ j, c j • x j ∈ Γ := by
  set P : ℕ := ∑ j, (c j).toNat with hP
  set N : ℕ := ∑ j, (-c j).toNat with hN
  have hPN : P = N + 1 := by
    have : (P : ℤ) = N + 1 := by
      rw [← h1, hP, hN, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by omega
    omega
  set L : Multiset (ι →₀ ℤ) :=
    (∑ j, Multiset.replicate (c j).toNat (x j)) + Multiset.replicate (3 - P) (x 0) with hL
  set M : Multiset (ι →₀ ℤ) :=
    (∑ j, Multiset.replicate (-c j).toNat (x j)) + Multiset.replicate (3 - P) (x 0) with hM
  have hLΓ : ∀ z ∈ L, z ∈ Γ := fun z hz ↦ by
    simp only [hL, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate] at hz
    obtain ⟨j, -, -, rfl⟩ | ⟨-, rfl⟩ := hz
    exacts [hx j, hx 0]
  have hMΓ : ∀ z ∈ M, z ∈ Γ := fun z hz ↦ by
    simp only [hM, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate] at hz
    obtain ⟨j, -, -, rfl⟩ | ⟨-, rfl⟩ := hz
    exacts [hx j, hx 0]
  have hLc : L.card = 3 := by
    simp only [hL, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate, ← hP]
    omega
  have hMc : M.card = 2 := by
    simp only [hM, Multiset.card_add, Multiset.card_sum, Multiset.card_replicate, ← hN]
    omega
  have hsum : L.sum - M.sum = ∑ j, c j • x j := by
    simp only [hL, hM, Multiset.sum_add, Multiset.sum_sum, Multiset.sum_replicate]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
  obtain ⟨p, q, r, hpqr⟩ := Multiset.card_eq_three.1 hLc
  obtain ⟨s, t, hst⟩ := Multiset.card_eq_two.1 hMc
  rw [← hΓ, mem_nExt_iff]
  refine ⟨h, ![p, q, r], ![s, t], fun i ↦ hLΓ _ ?_, fun i ↦ hMΓ _ ?_, ?_⟩
  · rw [hpqr]; fin_cases i <;> simp
  · rw [hst]; fin_cases i <;> simp
  · rw [← hsum, hpqr, hst]
    simp [Fin.sum_univ_three, add_assoc]

/-- A set closed under `2`-extensions that contains `d + 1 = 4` affinely independent points of
`ℕ₀³` is infinite: the determinant of four of its points is unbounded. -/
private theorem infinite_of_nExt_two_eq {Γ : Set (Fin 3 →₀ ℤ)} (hΓ : nExt 2 Γ = Γ)
    (hcone : Γ ⊆ cone (Fin 3)) {a : Fin 4 → Fin 3 →₀ ℤ} (ha : ∀ j, a j ∈ Γ)
    (h : affDet (fun j ↦ ⇑(a j)) ≠ 0) : Γ.Infinite := by
  have key : ∀ n : ℕ, ∃ x : Fin 4 → Fin 3 →₀ ℤ, (∀ j, x j ∈ Γ) ∧
      n < (affDet fun j ↦ ⇑(x j)).natAbs := fun n ↦ by
    induction n with
    | zero => exact ⟨a, ha, Int.natAbs_pos.2 h⟩
    | succ n ih =>
      obtain ⟨x, hx, hlt⟩ := ih
      obtain ⟨c, h1, h3, ⟨k, hk⟩, hpos⟩ :=
        exists_two_extension (fun j ↦ ⇑(x j)) fun j ↦ hcone (hx j)
      set y := ∑ j, c j • x j with hy
      have hyΓ : y ∈ Γ := by
        refine sum_smul_mem_of_nExt_two_eq hΓ hx h1 h3 fun i ↦ ?_
        simpa [Finsupp.finsetSum_apply] using hpos i
      refine ⟨Function.update x k y, fun j ↦ ?_, ?_⟩
      · obtain rfl | hj := eq_or_ne j k
        · simpa using hyΓ
        · simpa [hj] using hx j
      have hdet : (affDet fun j ↦ ⇑(Function.update x k y j)) =
          c k * affDet fun j ↦ ⇑(x j) := by
        set A : Matrix (Fin 4) (Fin 4) ℤ :=
          Matrix.of fun j ↦ (Fin.cons 1 ⇑(x j) : Fin 4 → ℤ) with hA
        have hup : (Matrix.of fun j ↦ (Fin.cons 1 ⇑(Function.update x k y j) : Fin 4 → ℤ)) =
            A.updateRow k (∑ j, c j • A j) := by
          ext j m
          obtain rfl | hj := eq_or_ne j k
          · rw [Matrix.updateRow_self]
            cases m using Fin.cases with
            | zero => simpa [hA, Finset.sum_apply] using h1.symm
            | succ m => simp [hA, hy, Finset.sum_apply]
          · simp [hA, hj]
        rw [affDet, hup, Matrix.det_updateRow_sum, smul_eq_mul, affDet]
      rw [hdet, Int.natAbs_mul]
      have h2 : 2 ≤ (c k).natAbs := by
        rw [Int.abs_eq_natAbs] at hk
        exact_mod_cast hk
      have := Nat.mul_le_mul_right (affDet fun j ↦ ⇑(x j)).natAbs h2
      omega
  intro hfin
  have : Finite Γ := hfin.to_subtype
  obtain ⟨M, hM⟩ := Finite.exists_le fun x : Fin 4 → Γ ↦ (affDet fun j ↦ ⇑(x j).val).natAbs
  obtain ⟨x, hx, hlt⟩ := key M
  exact hlt.not_ge (hM fun j ↦ ⟨x j, hx j⟩)

/-- Dickson's lemma: an infinite subset of `ℕ₀^d` is not an antichain. -/
private theorem exists_ne_sub_mem_cone {d : ℕ} {Γ : Set (Fin d →₀ ℤ)} (hΓ : Γ.Infinite)
    (hcone : Γ ⊆ cone (Fin d)) : ∃ x ∈ Γ, ∃ y ∈ Γ, x ≠ y ∧ y - x ∈ cone (Fin d) := by
  set f := hΓ.natEmbedding Γ
  obtain ⟨m, n, hmn, hle⟩ :=
    wellQuasiOrdered_le fun (k : ℕ) (i : Fin d) ↦ ((f k).val i).toNat
  refine ⟨f m, (f m).property, f n, (f n).property, fun he ↦ hmn.ne (f.injective (Subtype.ext he)),
    fun i ↦ ?_⟩
  have h1 := hcone (f m).property i
  have h2 := hcone (f n).property i
  have h3 : ((f m).val i).toNat ≤ ((f n).val i).toNat := hle i
  rw [Finsupp.sub_apply]
  omega

/-- If `Γ ⊆ ℕ₀³` is closed under `1`-extensions, is invariant by the translation by `w ≥ 0`, with
`w` vanishing in two coordinates and not in the third, then the projection of `Γ` on the two
coordinates is closed under `1`-extensions. -/
private theorem nExt_one_image_eq {Γ : Set (Fin 3 →₀ ℤ)} (hΓ : nExt 1 Γ = Γ) {w : Fin 3 →₀ ℤ}
    (hw : w ∈ cone (Fin 3)) (hstep : ∀ z ∈ Γ, z + w ∈ Γ) {l : Fin 3} (hl : w l ≠ 0)
    (h0 : ∀ t : Fin 2, w (l.succAbove t) = 0)
    (π : (Fin 3 →₀ ℤ) →+ (Fin 2 →₀ ℤ)) (hπ : ∀ z t, π z t = z (l.succAbove t)) :
    nExt 1 (π '' Γ) = π '' Γ := by
  have hcone : Γ ⊆ cone (Fin 3) := hΓ ▸ nExt_subset_cone
  have hcone' : π '' Γ ⊆ cone (Fin 2) := by
    rintro _ ⟨z, hz, rfl⟩ t
    rw [hπ]; exact hcone hz _
  refine Subset.antisymm ?_ (subset_nExt hcone')
  rw [nExt_one_eq]
  rintro _ ⟨hv, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
  set m : ℕ := (c l).toNat with hm
  have hmem : ∀ k : ℕ, a + k • w ∈ Γ := fun k ↦ by
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hstep _ ih
  have hπw : π w = 0 := Finsupp.ext fun t ↦ by rw [hπ, h0, Finsupp.zero_apply]
  refine ⟨a + m • w + b - c, ?_, by rw [map_sub, map_add, map_add, map_nsmul, hπw,
    smul_zero, add_zero]⟩
  refine add_sub_mem_of_nExt_one_eq hΓ (hmem m) hb hc fun i ↦ ?_
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  have hwi := hw i
  have hai := hcone ha i
  have hbi := hcone hb i
  obtain rfl | hi := eq_or_ne i l
  · have h1 : (m : ℤ) ≤ m * w i := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
    have := hv t
    simp only [Finsupp.sub_apply, Finsupp.add_apply, hπ] at this
    rw [h0, mul_zero, add_zero]
    exact this

/-- In the situation of Lemma 3.11, if the translation vector `w` vanishes in two coordinates,
there are `x`, `y` in `Γ` such that `y - x` is positive in these. -/
private theorem exists_lt_of_two_zeros {Γ : Set (Fin 3 →₀ ℤ)} (hΓ : nExt 1 Γ = Γ)
    {w : Fin 3 →₀ ℤ} (hw : w ∈ cone (Fin 3)) (hstep : ∀ z ∈ Γ, z + w ∈ Γ) {l : Fin 3}
    (hl : w l ≠ 0) (h0 : ∀ t : Fin 2, w (l.succAbove t) = 0) {a : Fin 4 → Fin 3 →₀ ℤ}
    (ha : ∀ j, a j ∈ Γ) (h : affDet (fun j ↦ ⇑(a j)) ≠ 0) :
    ∃ x ∈ Γ, ∃ y ∈ Γ, ∀ t : Fin 2, x (l.succAbove t) < y (l.succAbove t) := by
  set π : (Fin 3 →₀ ℤ) →+ (Fin 2 →₀ ℤ) :=
    Finsupp.comapDomain.addMonoidHom (Fin.succAbove_right_injective (p := l)) with hπ
  have hπa : ∀ z t, π z t = z (l.succAbove t) := fun z t ↦ by
    simp [hπ, Finsupp.comapDomain.addMonoidHom]
  have hcone : Γ ⊆ cone (Fin 3) := hΓ ▸ nExt_subset_cone
  -- three of the projections are affinely independent: expand the determinant along column `l`
  obtain ⟨r, hr⟩ : ∃ r : Fin 4, affDet (fun s ↦ ⇑(π (a (r.succAbove s)))) ≠ 0 := by
    by_contra! hc
    apply h
    rw [affDet, Matrix.det_succ_column _ l.succ]
    refine Finset.sum_eq_zero fun r _ ↦ mul_eq_zero_of_right _ ?_
    rw [← hc r, affDet]
    congr 1
    ext s m
    cases m using Fin.cases with
    | zero => simp
    | succ m => simp [Fin.succ_succAbove_succ, hπa]
  set b : Fin 3 → Fin 2 →₀ ℤ := fun s ↦ π (a (r.succAbove s)) with hb
  have hbΓ : range b ⊆ π '' Γ := range_subset_iff.2 fun s ↦ mem_image_of_mem _ (ha _)
  have hbc : ∀ s, b s ∈ cone (Fin 2) := fun s t ↦ by
    rw [hb, hπa]; exact hcone (ha _) _
  obtain ⟨β, hβ, hpos⟩ := lemma_3_10 hbc ((affineIndependent_iff_affDet_ne_zero _).2 hr) 0
  obtain ⟨y, hy, rfl⟩ := nCompletion_subset_of_nExt_eq hbΓ
    (nExt_one_image_eq hΓ hw hstep hl h0 π hπa) hβ
  refine ⟨a (r.succAbove 0), ha _, y, hy, fun t ↦ ?_⟩
  have := hpos t
  rw [Finsupp.sub_apply, hb, hπa, hπa] at this
  omega

/-- **Lemma 3.11.** Let `T` be a set of four affinely independent points of `ℕ₀³`. For every `α` in
`T` there is `β` in `E_2^∞(T)` such that the entries of `β - α` are positive. -/
theorem lemma_3_11 {a : Fin 4 → Fin 3 →₀ ℤ} (ha : ∀ j, a j ∈ cone (Fin 3))
    (h : AffineIndependent ℝ fun j (i : Fin 3) ↦ (a j i : ℝ)) (j : Fin 4) :
    ∃ β ∈ nCompletion 2 (range a), ∀ i, 0 < (β - a j) i := by
  have hT : range a ⊆ cone (Fin 3) := range_subset_iff.2 ha
  set Γ := nCompletion 2 (range a)
  have hΓ : nExt 2 Γ = Γ := nExt_nCompletion hT
  have hcone : Γ ⊆ cone (Fin 3) := fun z hz ↦ (nCompletion_subset hz).2
  have hΓ1 : nExt 1 Γ = Γ :=
    Subset.antisymm ((nExt_mono one_le_two Subset.rfl).trans hΓ.subset) (subset_nExt hcone)
  have haΓ : ∀ k, a k ∈ Γ := fun k ↦ subset_nCompletion hT (mem_range_self k)
  have hdet := (affineIndependent_iff_affDet_ne_zero fun k ↦ ⇑(a k)).1 h
  obtain ⟨u, hu, v, hv, huv, hw⟩ :=
    exists_ne_sub_mem_cone (infinite_of_nExt_two_eq hΓ hcone haΓ hdet) hcone
  set w := v - u with hwdef
  have hw0 : w ≠ 0 := sub_ne_zero.2 huv.symm
  have hstep : ∀ z ∈ Γ, z + w ∈ Γ := fun z hz ↦ by
    have e : z + w = z + v - u := by rw [hwdef]; abel
    rw [e]
    refine add_sub_mem_of_nExt_one_eq hΓ1 hz hv hu (e ▸ fun i ↦ ?_)
    exact add_nonneg (hcone hz i) (hw i)
  obtain ⟨l, hl⟩ : ∃ l, w l ≠ 0 := by
    by_contra! hc
    exact hw0 (Finsupp.ext hc)
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Γ, ∃ y ∈ Γ, ∀ i, w i = 0 → x i < y i := by
    by_cases h2 : ∀ t : Fin 2, w (l.succAbove t) = 0
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_lt_of_two_zeros hΓ1 hw hstep hl h2 haΓ hdet
      refine ⟨x, hx, y, hy, fun i hi ↦ ?_⟩
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := l) fun e ↦ hl (e ▸ hi)
      exact hxy t
    by_cases h0 : ∃ i, w i = 0
    · obtain ⟨i, hi⟩ := h0
      obtain ⟨p, q, hpq⟩ := exists_apply_lt_of_affDet_ne_zero hdet i
      refine ⟨a p, haΓ p, a q, haΓ q, fun i' hi' ↦ ?_⟩
      obtain rfl : i' = i := by
        by_contra hne
        refine h2 fun t ↦ ?_
        have h3 : i ≠ l := fun e ↦ hl (e ▸ hi)
        have h4 : i' ≠ l := fun e ↦ hl (e ▸ hi')
        have h5 := Fin.succAbove_ne l t
        obtain h6 | h6 : l.succAbove t = i ∨ l.succAbove t = i' := by omega
        · rwa [h6]
        · rwa [h6]
      exact hpq
    · exact ⟨a j, haΓ j, a j, haΓ j, fun i hi ↦ (h0 ⟨i, hi⟩).elim⟩
  exact exists_forall_pos_sub hΓ1 hw hstep hx hy hxy (haΓ j)

/-- The `2`-completion of a three-dimensional subset of `ℕ₀³` is `Λ(T) ∩ ℕ₀³`. -/
theorem nCompletion_two_eq_of_hasDim_three {T : Set (Fin 3 →₀ ℤ)} (hT : T ⊆ cone (Fin 3))
    (h : HasDim T 3) : nCompletion 2 T = cosetSpan T ∩ cone (Fin 3) :=
  nCompletion_eq_of_exists_pos three_ne_zero one_le_two (fun _ ↦ lemma_3_11) hT h

end IdempotentHardy
