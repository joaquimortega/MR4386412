/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Extension

/-!
# Examples 3.4, 3.5, 3.6 and 3.7

The sets of these examples, their extensions, and sets of dimension `k` that are not restrictions of
cosets to the narrow cone (`exists_hasDim_ne`, `exists_hasDim_two`, `exists_hasDim_three`,
`exists_hasDim_of_three_le`).

## Implementation notes

* The extensions of a finite family are described by the integer coefficients (`mem_nExt_range`).
* The dimension of a set is computed on `Fin d` and transported to `ι` by `Finsupp.embDomain`
  (`exists_of_missing`).
* In Example 3.7 with more variables, `k - 4` unit vectors are added, not `d - k` as printed: see
  item 15 of NOTEBOOK.md.
-/

open Set

public section

namespace IdempotentHardy

/-- The vector of `ℤ^d` with given entries. -/
@[expose] noncomputable def vec {d : ℕ} (v : Fin d → ℤ) : Fin d →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm v

/-- The set `{(3,0,0), (0,3,0), (1,1,1)}` of Example 3.4. -/
@[expose] noncomputable def setA : Set (Fin 3 →₀ ℤ) :=
  {vec ![3, 0, 0], vec ![0, 3, 0], vec ![1, 1, 1]}

/-- The set `{(4,0,0), (0,4,0), (0,0,4), (1,1,1)}` of Example 3.5. -/
@[expose] noncomputable def setB : Set (Fin 3 →₀ ℤ) :=
  {vec ![4, 0, 0], vec ![0, 4, 0], vec ![0, 0, 4], vec ![1, 1, 1]}

/-- The set `Γ_n` of Example 3.6. -/
@[expose] noncomputable def setC (n : ℕ) : Set (Fin 4 →₀ ℤ) :=
  {vec ![n, 1, 0, 1], vec ![n + 1, 0, 1, 0], vec ![0, 0, n + 1, 0], vec ![0, 0, 0, n + 1]}

/-- The set `Γ_n` of Example 3.7. -/
@[expose] noncomputable def setD (n : ℕ) : Set (Fin 4 →₀ ℤ) :=
  insert (vec ![0, n + 1, 0, 0]) (setC n)

/-! ### The extensions of a finite family -/

section Family

variable {ι κ : Type*} [Fintype κ] {γ : κ → ι →₀ ℤ} {l : ι →₀ ℤ}

/-- Formula (3.2) with multiplicities: `l` is in `E_n` of a finite family if and only if it is in
the narrow cone and is an integer combination of the family with coefficients of sum one, whose
positive parts have sum at most `n + 1`. -/
private theorem mem_nExt_range {n : ℕ} :
    l ∈ nExt n (range γ) ↔ l ∈ cone ι ∧
      ∃ k : κ → ℤ, ∑ i, k i = 1 ∧ ∑ i, (k i).toNat ≤ n + 1 ∧ l = ∑ i, k i • γ i := by
  classical
  constructor
  · intro h
    obtain ⟨hcone, s, t, hs, ht, rfl⟩ := mem_nExt_iff.1 h
    refine ⟨hcone, ?_⟩
    choose a ha using hs
    choose b hb using ht
    let A : κ → ℕ := fun i ↦ (Finset.univ.filter fun j ↦ a j = i).card
    let B : κ → ℕ := fun i ↦ (Finset.univ.filter fun j ↦ b j = i).card
    have hA : ∑ i, A i = n + 1 := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := a) (by simp)).symm
    have hB : ∑ i, B i = n := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := b) (by simp)).symm
    have sum_fib : ∀ {m : ℕ} (c : Fin m → κ),
        ∑ j, γ (c j) = ∑ i, ((Finset.univ.filter fun j ↦ c j = i).card : ℤ) • γ i := by
      intro m c
      rw [← Finset.sum_fiberwise Finset.univ c]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2],
        Finset.sum_const, natCast_zsmul]
    refine ⟨fun i ↦ (A i : ℤ) - B i, ?_, ?_, ?_⟩
    · rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hA, hB]
      omega
    · rw [← hA]
      exact Finset.sum_le_sum fun i _ ↦ by beta_reduce; omega
    · simp only [← ha, ← hb, sum_fib, sub_smul, Finset.sum_sub_distrib, A, B]
  · rintro ⟨hcone, k, hk, hpos, rfl⟩
    exact sum_zsmul_mem_nExt (fun i ↦ mem_range_self i) hk hpos hcone

end Family

/-- The entries of `vec v` are those of `v`. -/
private theorem vec_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) : vec v i = v i := rfl

/-- `vec v` is in the narrow cone if and only if all the entries of `v` are nonnegative. -/
private theorem vec_mem_cone {d : ℕ} {v : Fin d → ℤ} : vec v ∈ cone (Fin d) ↔ ∀ i, 0 ≤ v i :=
  Iff.rfl

/-- A vector of `ℤ^4` with nonnegative entries is in the narrow cone. -/
private theorem vec4_mem_cone {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    vec ![a, b, c, d] ∈ cone (Fin 4) := fun i ↦ by
  fin_cases i <;> assumption

/-! ### Example 3.4 -/

/-- The three points of `setA`, as a family. -/
private noncomputable def famA : Fin 3 → Fin 3 →₀ ℤ :=
  ![vec ![3, 0, 0], vec ![0, 3, 0], vec ![1, 1, 1]]

/-- `setA` is the range of `famA`. -/
private theorem setA_eq : setA = range famA := by
  simp only [setA, famA, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]

/-- The integer combinations of the points of `setA`, in coordinates. -/
private theorem sum_famA (k : Fin 3 → ℤ) :
    ∑ i, k i • famA i = vec ![3 * k 0 + k 2, 3 * k 1 + k 2, k 2] := by
  ext j
  fin_cases j <;> simp [famA, vec_apply, Fin.sum_univ_three, mul_comm]

/-- The points of `Λ(setA)` in the narrow cone, with their coefficients. -/
private theorem classify_setA {k : Fin 3 → ℤ} (hk : ∑ i, k i = 1)
    (hc : ∑ i, k i • famA i ∈ cone (Fin 3)) :
    (k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 0) ∨ (k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 0) ∨
      (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1) ∨ (k 0 = -1 ∧ k 1 = -1 ∧ k 2 = 3) := by
  rw [sum_famA, vec_mem_cone] at hc
  have h0 : 0 ≤ 3 * k 0 + k 2 := hc 0
  have h1 : 0 ≤ 3 * k 1 + k 2 := hc 1
  have h2 : 0 ≤ k 2 := hc 2
  rw [Fin.sum_univ_three] at hk
  omega

/-- The points of `setA` are in the narrow cone. -/
private theorem setA_subset_cone : setA ⊆ cone (Fin 3) := by
  rintro x (rfl | rfl | rfl) <;> rw [vec_mem_cone] <;> decide

/-- **Example 3.4.** -/
theorem example_3_4 : cosetSpan setA ∩ cone (Fin 3) = setA ∪ {vec ![0, 0, 3]} ∧
    nExt 1 setA = setA ∧ nExt 2 setA = cosetSpan setA ∩ cone (Fin 3) := by
  have hmem : vec ![0, 0, 3] ∈ nExt 2 setA := by
    rw [setA_eq, mem_nExt_range]
    refine ⟨vec_mem_cone.2 (by decide), ![-1, -1, 3], by decide, by decide, ?_⟩
    rw [sum_famA]
    simp
  have hsub : setA ∪ {vec ![0, 0, 3]} ⊆ nExt 2 setA :=
    union_subset (subset_nExt setA_subset_cone) (singleton_subset_iff.2 hmem)
  have hle : cosetSpan setA ∩ cone (Fin 3) ⊆ setA ∪ {vec ![0, 0, 3]} := by
    rintro l ⟨hl, hc⟩
    rw [setA_eq, mem_cosetSpan_range] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    have h := classify_setA hk hc
    rw [sum_famA]
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [setA, h0, h1, h2]
  have hext : nExt 2 setA ⊆ cosetSpan setA ∩ cone (Fin 3) := fun l hl ↦ hl.1
  refine ⟨hle.antisymm (hsub.trans hext), ?_, hext.antisymm (hle.trans hsub)⟩
  refine Subset.antisymm (fun l hl ↦ ?_) (subset_nExt setA_subset_cone)
  rw [setA_eq, mem_nExt_range] at hl
  obtain ⟨hc, k, hk, hpos, rfl⟩ := hl
  have h := classify_setA hk hc
  rw [Fin.sum_univ_three] at hpos
  rw [sum_famA]
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  iterate 3 simp [setA, h0, h1, h2]
  omega

/-! ### Example 3.5 -/

/-- The four points of `setB`, as a family. -/
private noncomputable def famB : Fin 4 → Fin 3 →₀ ℤ :=
  ![vec ![4, 0, 0], vec ![0, 4, 0], vec ![0, 0, 4], vec ![1, 1, 1]]

/-- `setB` is the range of `famB`. -/
private theorem setB_eq : setB = range famB := by
  simp only [setB, famB, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]

/-- The integer combinations of the points of `setB`, in coordinates. -/
private theorem sum_famB (k : Fin 4 → ℤ) :
    ∑ i, k i • famB i = vec ![4 * k 0 + k 3, 4 * k 1 + k 3, 4 * k 2 + k 3] := by
  ext j
  fin_cases j <;> simp [famB, vec_apply, Fin.sum_univ_four, mul_comm]

/-- The points of `setB` are in the narrow cone. -/
private theorem setB_subset_cone : setB ⊆ cone (Fin 3) := by
  rintro x (rfl | rfl | rfl | rfl) <;> rw [vec_mem_cone] <;> decide

/-- **Example 3.5.** -/
theorem example_3_5 : nExt 1 setB = setB ∧ vec ![2, 2, 2] ∈ nExt 2 setB ∧
    nCompletion 2 setB = cosetSpan setB ∩ cone (Fin 3) := by
  have h1 : nExt 1 setB = setB := by
    refine Subset.antisymm (fun l hl ↦ ?_) (subset_nExt setB_subset_cone)
    rw [setB_eq, mem_nExt_range] at hl
    obtain ⟨hc, k, hk, hpos, rfl⟩ := hl
    rw [sum_famB, vec_mem_cone] at hc
    have h0 : 0 ≤ 4 * k 0 + k 3 := hc 0
    have h1 : 0 ≤ 4 * k 1 + k 3 := hc 1
    have h2 : 0 ≤ 4 * k 2 + k 3 := hc 2
    rw [Fin.sum_univ_four] at hk hpos
    have h : (k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0) ∨ (k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 0 ∧ k 3 = 0) ∨
        (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 ∧ k 3 = 0) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 1) := by
      omega
    rw [sum_famB]
    rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
      simp [setB, h0, h1, h2, h3]
  have h2 : vec ![2, 2, 2] ∈ nExt 2 setB := by
    rw [setB_eq, mem_nExt_range]
    refine ⟨vec_mem_cone.2 (by decide), ![1, 1, 1, -2], by decide, by decide, ?_⟩
    rw [sum_famB]
    simp
  refine ⟨h1, h2, (lemma_3_3 (by norm_num) setB_subset_cone (α := vec ![1, 1, 1])
    (β := vec ![2, 2, 2]) (subset_nCompletion setB_subset_cone (by simp [setB]))
    (mem_iUnion.2 ⟨0, h2⟩) fun i ↦ ?_).1⟩
  rw [Finsupp.sub_apply, vec_apply, vec_apply]
  fin_cases i <;> simp

/-! ### Example 3.6 -/

/-- The four points of `setC n`, as a family. -/
private noncomputable def famC (n : ℕ) : Fin 4 → Fin 4 →₀ ℤ :=
  ![vec ![n, 1, 0, 1], vec ![n + 1, 0, 1, 0], vec ![0, 0, n + 1, 0], vec ![0, 0, 0, n + 1]]

/-- `setC n` is the range of `famC n`. -/
private theorem setC_eq (n : ℕ) : setC n = range (famC n) := by
  simp only [setC, famC, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]

/-- The integer combinations of the points of `setC n`, in coordinates. -/
private theorem sum_famC (n : ℕ) (k : Fin 4 → ℤ) :
    ∑ i, k i • famC n i = vec ![n * k 0 + (n + 1) * k 1, k 0, k 1 + (n + 1) * k 2,
      k 0 + (n + 1) * k 3] := by
  ext j
  fin_cases j <;> simp [famC, vec_apply, Fin.sum_univ_four, mul_comm]

/-- The points of `setC n` are in the narrow cone. -/
private theorem setC_subset_cone (n : ℕ) : setC n ⊆ cone (Fin 4) := by
  rintro x (rfl | rfl | rfl | rfl) <;>
    exact vec4_mem_cone (by positivity) (by positivity) (by positivity) (by positivity)

/-- The case `b < 0` of the system of Example 3.6: the solution is `(n + 1, -n, 1, -1)`. -/
private theorem solve_setC_neg {n a b c d : ℤ} (hn : 2 ≤ n) (hsum : a + b + c + d = 1)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) (hb : b < 0) : a = n + 1 ∧ b = -n ∧ c = 1 ∧ d = -1 := by
  have : (0 : ℤ) < n + 1 := by omega
  have htot : (n + 1) * a + (n + 1) * b + (n + 1) * c + (n + 1) * d = n + 1 := by
    linear_combination (n + 1) * hsum
  have ham : -b < a := by
    by_contra h
    nlinarith
  have hc : 0 < c := by
    by_contra h
    nlinarith
  have hle : n * a + (n + 1) * b + (n + 1) * c ≤ n + 1 := by linarith
  have hc1 : c = 1 := by
    have : c < 2 := by
      by_contra h
      nlinarith
    omega
  subst hc1
  have heq : n * (a + b) = -b := by
    have : n * a + (n + 1) * b = 0 := by linarith
    linear_combination this
  have ht : a + b = 1 := by
    have : a + b < 2 := by
      by_contra h
      have : -b ≤ n + 1 := by linarith
      nlinarith
    omega
  rw [ht, mul_one] at heq
  omega
/-- The integer solutions of the system of Example 3.6: the unit vectors and
`(n + 1, -n, 1, -1)`. The four cases are those of the paper, on `j = b`. -/
private theorem solve_setC {n a b c d : ℤ} (hn : 2 ≤ n) (hsum : a + b + c + d = 1)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h1 : 0 ≤ a) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
      (a = n + 1 ∧ b = -n ∧ c = 1 ∧ d = -1) := by
  have : (0 : ℤ) < n + 1 := by omega
  have htot : (n + 1) * a + (n + 1) * b + (n + 1) * c + (n + 1) * d = n + 1 := by
    linear_combination (n + 1) * hsum
  have key : n * a + n * b ≤ n + 1 ∨ n * a + (n + 1) * b + (n + 1) * c ≤ n + 1 := by
    right
    linarith
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · exact .inr (.inr (.inr (.inr (solve_setC_neg hn hsum h0 h2 h3 hb))))
  · have hle : n * a + (n + 1) * c ≤ n + 1 := by linarith
    have hc : 0 ≤ c := by
      by_contra h
      nlinarith
    have ha1 : a < 2 := by
      by_contra h
      nlinarith
    have hc1 : c < 2 := by
      by_contra h
      nlinarith
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · omega
    · omega
    · have : 0 ≤ d := by
        by_contra h
        nlinarith
      omega
    · omega
  · have hle : n * (a + b) ≤ n + 1 := by linarith
    have hab : a + b < 2 := by
      by_contra h
      nlinarith
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    have hc : 0 ≤ c := by
      by_contra h
      nlinarith
    have hd : 0 ≤ d := by
      by_contra h
      nlinarith
    omega

/-- The points of `Λ(setC n)` in the narrow cone, with their coefficients. -/
private theorem classify_setC {n : ℕ} (hn : 2 ≤ n) {k : Fin 4 → ℤ} (hk : ∑ i, k i = 1)
    (hc : ∑ i, k i • famC n i ∈ cone (Fin 4)) :
    (k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0) ∨ (k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 0 ∧ k 3 = 0) ∨
      (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 ∧ k 3 = 0) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 1) ∨
      (k 0 = n + 1 ∧ k 1 = -n ∧ k 2 = 1 ∧ k 3 = -1) := by
  rw [sum_famC, vec_mem_cone] at hc
  rw [Fin.sum_univ_four] at hk
  exact solve_setC (mod_cast hn) hk (hc 0) (hc 1) (hc 2) (hc 3)

/-- **Example 3.6.** -/
theorem example_3_6 {n : ℕ} (hn : 2 ≤ n) :
    cosetSpan (setC n) ∩ cone (Fin 4) = setC n ∪ {vec ![0, n + 1, 1, 0]} ∧
    nExt n (setC n) = setC n ∧ nExt (n + 1) (setC n) = cosetSpan (setC n) ∩ cone (Fin 4) := by
  have hmem : vec ![0, n + 1, 1, 0] ∈ nExt (n + 1) (setC n) := by
    rw [setC_eq, mem_nExt_range]
    refine ⟨vec4_mem_cone le_rfl (by positivity) zero_le_one le_rfl, ![n + 1, -n, 1, -1],
      ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]
    · rw [sum_famC]
      congr 1
      ext i
      fin_cases i <;> simp
      · ring
  have hsub : setC n ∪ {vec ![0, n + 1, 1, 0]} ⊆ nExt (n + 1) (setC n) :=
    union_subset (subset_nExt (setC_subset_cone n)) (singleton_subset_iff.2 hmem)
  have hval : ∀ k : Fin 4 → ℤ,
      (k 0 = n + 1 ∧ k 1 = -n ∧ k 2 = 1 ∧ k 3 = -1) →
        ∑ i, k i • famC n i = vec ![0, n + 1, 1, 0] := by
    rintro k ⟨h0, h1, h2, h3⟩
    rw [sum_famC, h0, h1, h2, h3]
    congr 1
    ext i
    fin_cases i <;> simp
    · ring
  have hunit : ∀ k : Fin 4 → ℤ,
      (k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0) ∨ (k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 0 ∧ k 3 = 0) ∨
      (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 ∧ k 3 = 0) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 1) →
        ∑ i, k i • famC n i ∈ setC n := by
    intro k h
    rw [sum_famC]
    rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
      simp [setC, h0, h1, h2, h3]
  have hle : cosetSpan (setC n) ∩ cone (Fin 4) ⊆ setC n ∪ {vec ![0, n + 1, 1, 0]} := by
    rintro l ⟨hl, hc⟩
    rw [setC_eq n, mem_cosetSpan_range] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    rcases classify_setC hn hk hc with h | h | h | h | h
    exacts [.inl (hunit k (.inl h)), .inl (hunit k (.inr (.inl h))),
      .inl (hunit k (.inr (.inr (.inl h)))), .inl (hunit k (.inr (.inr (.inr h)))),
      .inr (hval k h)]
  have hext : nExt (n + 1) (setC n) ⊆ cosetSpan (setC n) ∩ cone (Fin 4) := fun l hl ↦ hl.1
  refine ⟨hle.antisymm (hsub.trans hext), ?_, hext.antisymm (hle.trans hsub)⟩
  refine Subset.antisymm (fun l hl ↦ ?_) (subset_nExt (setC_subset_cone n))
  rw [setC_eq n, mem_nExt_range] at hl
  obtain ⟨hc, k, hk, hpos, rfl⟩ := hl
  rcases classify_setC hn hk hc with h | h | h | h | h
  iterate 4 exact hunit k (by tauto)
  rw [Fin.sum_univ_four] at hpos
  omega

/-! ### Example 3.7 -/

/-- The five points of `setD n`, as a family. -/
private noncomputable def famD (n : ℕ) : Fin 5 → Fin 4 →₀ ℤ :=
  ![vec ![n, 1, 0, 1], vec ![n + 1, 0, 1, 0], vec ![0, 0, n + 1, 0], vec ![0, 0, 0, n + 1],
    vec ![0, n + 1, 0, 0]]

/-- `setD n` is the range of `famD n`. -/
private theorem setD_eq (n : ℕ) : setD n = range (famD n) := by
  simp only [setD, setC, famD, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union]
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The integer combinations of the points of `setD n`, in coordinates. -/
private theorem sum_famD (n : ℕ) (k : Fin 5 → ℤ) :
    ∑ i, k i • famD n i = vec ![n * k 0 + (n + 1) * k 1, k 0 + (n + 1) * k 4,
      k 1 + (n + 1) * k 2, k 0 + (n + 1) * k 3] := by
  ext j
  fin_cases j <;> simp [famD, vec_apply, Fin.sum_univ_five, mul_comm]

/-- The points of `setD n` are in the narrow cone. -/
private theorem setD_subset_cone (n : ℕ) : setD n ⊆ cone (Fin 4) := by
  exact insert_subset (vec4_mem_cone le_rfl (by positivity) le_rfl le_rfl) (setC_subset_cone n)

/-- The system of Example 3.7 with `C = 0` has no solution with `e < 0`. -/
private theorem solve_setD_neg {n a b c d e : ℤ} (hn : 3 ≤ n) (hsum : a + b + c + d + e = 1)
    (hpos : (a.toNat : ℤ) + b.toNat + c.toNat + d.toNat + e.toNat ≤ n + 1)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h1 : 0 ≤ a + (n + 1) * e) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) (he : e < 0) :
    False := by
  have : (0 : ℤ) < n + 1 := by omega
  have part : ∀ x : ℤ, 0 ≤ (x.toNat : ℤ) ∧ x ≤ x.toNat := fun x ↦ by omega
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨_, d1⟩, ⟨e0, e1⟩⟩ :=
    And.intro (part a) (And.intro (part b) (And.intro (part c) (And.intro (part d) (part e))))
  have upa : a ≤ n + 1 := by linarith
  have ha : n + 1 ≤ a := by nlinarith
  obtain rfl : a = n + 1 := by linarith
  obtain rfl : e = -1 := by
    have : -2 < e := by
      by_contra h
      nlinarith
    omega
  have hb : -n ≤ b := by
    by_contra h
    nlinarith
  have hrest : b ≤ 0 ∧ c ≤ 0 ∧ d ≤ 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hc : 0 ≤ c := by
    by_contra h
    nlinarith
  obtain rfl : c = 0 := by omega
  obtain rfl : b = 0 := by omega
  have hd : -1 ≤ d := by
    by_contra
    nlinarith
  omega

/-- The solution of the system of Example 3.7 with `C = 0` and `e > 0` is the unit vector of
`e`. -/
private theorem solve_setD_of_pos {n a b c d e : ℤ} (hn : 3 ≤ n) (hsum : a + b + c + d + e = 1)
    (hpos : (a.toNat : ℤ) + b.toNat + c.toNat + d.toNat + e.toNat ≤ n + 1)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h1 : 0 ≤ a + (n + 1) * e) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) (he : 0 < e) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1 := by
  have : (0 : ℤ) < n + 1 := by omega
  have part : ∀ x : ℤ, 0 ≤ (x.toNat : ℤ) ∧ x ≤ x.toNat := fun x ↦ by omega
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨_, c1⟩, ⟨_, d1⟩, ⟨e0, e1⟩⟩ :=
    And.intro (part a) (And.intro (part b) (And.intro (part c) (And.intro (part d) (part e))))
  have upb : b ≤ n + 1 := by linarith
  have loa : -n ≤ a := by linarith
  have htot : (n + 1) * a + (n + 1) * b + (n + 1) * c + (n + 1) * d + (n + 1) * e = n + 1 := by
    linear_combination (n + 1) * hsum
  have hle : n * (a + b) + (n + 1) * e ≤ n + 1 := by linarith
  have hab : a + b ≤ 0 := by
    by_contra h
    nlinarith
  have hab0 : a + b = 0 := by
    by_contra h
    have : a + b ≤ -1 := by omega
    have : n ≤ b := by nlinarith
    omega
  obtain rfl : a = -b := by omega
  obtain rfl : e = 1 := by
    have : e < 2 := by
      by_contra h
      rw [hab0] at hle
      nlinarith
    omega
  have hb : 0 ≤ b := by linarith
  obtain rfl : b = 0 := by
    by_contra h
    have hd : 0 < d := by
      have : 0 < b := by omega
      by_contra h'
      nlinarith
    have : n + 1 ≤ b := by
      have : c ≤ -1 := by omega
      nlinarith
    omega
  have hc : 0 ≤ c := by
    by_contra h
    nlinarith
  have hd : 0 ≤ d := by
    by_contra h
    nlinarith
  omega

/-- The case `C = 0` of the system of Example 3.7: the only solutions are the unit vectors. -/
private theorem solve_setD_zero {n a b c d e : ℤ} (hn : 3 ≤ n) (hsum : a + b + c + d + e = 1)
    (hpos : (a.toNat : ℤ) + b.toNat + c.toNat + d.toNat + e.toNat ≤ n + 1)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h1 : 0 ≤ a + (n + 1) * e) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1) := by
  rcases lt_trichotomy e 0 with he | rfl | he
  · exact (solve_setD_neg hn hsum hpos h0 h1 h2 h3 he).elim
  · rcases solve_setC (by omega : (2 : ℤ) ≤ n) (by omega : a + b + c + d = 1) h0
      (by simpa using h1) h2 h3 with h | h | h | h | h
    iterate 4 omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have h4 : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
    have h5 : ((1 : ℤ).toNat : ℤ) = 1 := rfl
    linarith [Int.natCast_nonneg (-n).toNat, Int.natCast_nonneg (-1 : ℤ).toNat]
  · exact .inr (.inr (.inr (.inr (solve_setD_of_pos hn hsum hpos h0 h1 h2 h3 he))))

/-- The case `C ≥ 1` of the system of Example 3.7: the only solution is zero, with `C = 1`. -/
private theorem solve_setD_pos {n C a b c d e : ℤ} (hn : 3 ≤ n) (hC1 : 0 < C)
    (hsum : a + b + c + d + e = 1 - C)
    (hpos : (a.toNat : ℤ) + b.toNat + c.toNat + d.toNat + e.toNat ≤ n + 1 - C)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h1 : 0 ≤ a + (n + 1) * e) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) :
    C = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have : (0 : ℤ) < n + 1 := by omega
  -- bounds on each coefficient: at most `n + 1 - C`, and at least `-n`
  have part : ∀ x : ℤ, 0 ≤ (x.toNat : ℤ) ∧ x ≤ x.toNat := fun x ↦ by omega
  obtain ⟨⟨_, a1⟩, ⟨_, b1⟩, ⟨_, c1⟩, ⟨_, d1⟩, ⟨e0, e1⟩⟩ :=
    And.intro (part a) (And.intro (part b) (And.intro (part c) (And.intro (part d) (part e))))
  have upa : a ≤ n + 1 - C := by linarith
  have upb : b ≤ n + 1 - C := by linarith
  have loa : -n ≤ a := by linarith
  have lob : -n ≤ b := by linarith
  have : -n ≤ a ∧ a ≤ n := ⟨loa, by omega⟩
  have : -n ≤ b ∧ b ≤ n := ⟨lob, by omega⟩
  have hc : 0 ≤ c := by
    by_contra h
    nlinarith
  have hd : 0 ≤ d := by
    by_contra h
    nlinarith
  have he : 0 ≤ e := by
    by_contra h
    nlinarith
  have hab : a + b ≤ 0 := by omega
  have hab1 : -1 ≤ a + b := by
    by_contra h
    have : a + b ≤ -2 := by omega
    nlinarith
  have hab0 : a + b = 0 := by
    by_contra h
    obtain h' : a + b = -1 := by omega
    have : n ≤ b := by
      have : n * a + n * b = -n := by linear_combination n * h'
      linarith
    omega
  have : 0 ≤ a := by
    obtain rfl : e = 0 := by omega
    simpa using h1
  have : 0 ≤ b := by
    have : n * a + n * b = 0 := by linear_combination n * hab0
    linarith
  omega

/-- The general statement behind Example 3.7, with `C` the sum of the coefficients of new
variables: the only solutions are the unit vectors (`C = 0`) and zero (`C = 1`). -/
private theorem solve_setD {n C a b c d e : ℤ} (hn : 3 ≤ n) (hC : 0 ≤ C)
    (hsum : a + b + c + d + e = 1 - C)
    (hpos : (a.toNat : ℤ) + b.toNat + c.toNat + d.toNat + e.toNat ≤ n + 1 - C)
    (h0 : 0 ≤ n * a + (n + 1) * b) (h1 : 0 ≤ a + (n + 1) * e) (h2 : 0 ≤ b + (n + 1) * c)
    (h3 : 0 ≤ a + (n + 1) * d) :
    (C = 0 ∧ ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1))) ∨
      (C = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) := by
  rcases eq_or_lt_of_le hC with rfl | hC1
  · exact .inl ⟨rfl, solve_setD_zero hn (by simpa using hsum) (by simpa using hpos) h0 h1 h2 h3⟩
  · exact .inr (solve_setD_pos hn hC1 hsum hpos h0 h1 h2 h3)

/-- **Example 3.7.** -/
theorem example_3_7 {n : ℕ} (hn : 3 ≤ n) :
    nExt n (setD n) = setD n ∧ vec ![n, 1, n + 2, 1] ∈ nCompletion (n + 1) (setD n) ∧
    nCompletion (n + 1) (setD n) = cosetSpan (setD n) ∩ cone (Fin 4) := by
  have hn2 : 2 ≤ n := by omega
  set N := n + 1
  have hT := setD_subset_cone n
  -- the closure of the completion under the triangular reflections
  have hrefl : ∀ α ∈ nCompletion N (setD n), ∀ β ∈ nCompletion N (setD n),
      ∀ γ ∈ nCompletion N (setD n), α + β - γ ∈ cone (Fin 4) →
        α + β - γ ∈ nCompletion N (setD n) := by
    intro α hα β hβ γ hγ hc
    exact add_sub_mem_of_nExt_eq (show 1 ≤ N by omega) nExt_nCompletion hα hβ hγ hc
  have hsub : setD n ⊆ nCompletion N (setD n) := subset_nCompletion hT
  have hp : vec ![0, n + 1, 1, 0] ∈ nCompletion N (setD n) := by
    refine mem_iUnion.2 ⟨0, nExt_mono le_rfl (subset_insert _ _) ?_⟩
    rw [(example_3_6 hn2).2.2, (example_3_6 hn2).1]
    exact .inr rfl
  have hq : ∀ j : ℕ, vec ![n, 1, j, 1] ∈ nCompletion N (setD n) := by
    intro j
    induction j with
    | zero => exact hsub (by simp [setD, setC])
    | succ j ih =>
      have h : vec ![n, 1, (j + 1 : ℕ), 1] =
          vec ![n, 1, j, 1] + vec ![0, n + 1, 1, 0] - vec ![0, n + 1, 0, 0] := by
        ext i
        rw [Finsupp.sub_apply, Finsupp.add_apply]
        fin_cases i <;> simp [vec_apply]
      rw [h]
      refine hrefl _ ih _ hp _ (hsub (mem_insert _ _)) ?_
      rw [← h]
      exact vec4_mem_cone (by positivity) zero_le_one (by positivity) zero_le_one
  have hβ : vec ![n, 1, n + 2, 1] ∈ nCompletion N (setD n) := mod_cast hq (n + 2)
  have hα : vec ![0, 0, n + 1, 0] ∈ nCompletion N (setD n) := hsub (by simp [setD, setC])
  refine ⟨Subset.antisymm (fun l hl ↦ ?_) (subset_nExt hT), hβ,
    (lemma_3_3 (by omega) hT hα hβ fun i ↦ ?_).1⟩
  · rw [setD_eq n, mem_nExt_range] at hl
    obtain ⟨hc, k, hk, hpos, rfl⟩ := hl
    rw [sum_famD, vec_mem_cone] at hc
    rw [Fin.sum_univ_five] at hk hpos
    rcases solve_setD (n := n) (C := 0) (mod_cast hn) le_rfl (by simpa using hk) (by omega)
      (hc 0) (hc 1) (hc 2) (hc 3) with ⟨-, h⟩ | ⟨h, -⟩
    · rw [sum_famD]
      rcases h with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
        ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ <;> simp [setD, setC, h0, h1, h2, h3, h4]
    · exact absurd h (by norm_num)
  · rw [Finsupp.sub_apply, vec_apply, vec_apply]
    fin_cases i <;> simp; omega

/-! ### Sets of a given dimension that are not restrictions of cosets -/

variable {ι : Type*}

/-! ### Transport to more variables, and the dimension -/

/-- The point of `ℝ^d` given by a frequency. -/
private def toReal {κ : Type*} (α : κ →₀ ℤ) : κ → ℝ := fun i ↦ (α i : ℝ)

/-- A set has dimension `k` if `k` linearly independent vectors of its direction span it. -/
private theorem hasDim_of {κ : Type*} {T : Set (κ →₀ ℤ)} {k : ℕ} (v : Fin k → κ → ℝ)
    (hv : LinearIndependent ℝ v) (hmem : ∀ j, v j ∈ vectorSpan ℝ (toReal '' T))
    (hle : vectorSpan ℝ (toReal '' T) ≤ Submodule.span ℝ (range v)) : HasDim T k := by
  have h : vectorSpan ℝ (toReal '' T) = Submodule.span ℝ (range v) :=
    hle.antisymm (Submodule.span_le.2 (range_subset_iff.2 hmem))
  change Module.rank ℝ (vectorSpan ℝ (toReal '' T)) = k
  have := Module.Finite.span_of_finite ℝ (finite_range v)
  rw [h, ← Module.finrank_eq_rank, finrank_span_eq_card hv, Fintype.card_fin]

/-- The direction of a set of frequencies is spanned by the differences with one of its points. -/
private theorem vectorSpan_le_of {κ : Type*} {T : Set (κ →₀ ℤ)} {a : κ →₀ ℤ} (ha : a ∈ T)
    {V : Submodule ℝ (κ → ℝ)} (h : ∀ x ∈ T, toReal x - toReal a ∈ V) :
    vectorSpan ℝ (toReal '' T) ≤ V := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem toReal ha), Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact h x hx

/-- The difference of two points of `T` is in the direction of `T`. -/
private theorem sub_mem_vectorSpan {κ : Type*} {T : Set (κ →₀ ℤ)} {a b : κ →₀ ℤ} (ha : a ∈ T)
    (hb : b ∈ T) : toReal a - toReal b ∈ vectorSpan ℝ (toReal '' T) :=
  vsub_mem_vectorSpan ℝ (mem_image_of_mem toReal ha) (mem_image_of_mem toReal hb)

section Transport

variable {α β : Type*} (e : α ↪ β)

/-- Adding variables to a frequency is extension by zero of the point of `ℝ^d`. -/
private theorem toReal_embDomain (x : α →₀ ℤ) :
    toReal (x.embDomain e) = Function.ExtendByZero.linearMap ℝ ℝ ⇑e (toReal x) := by
  ext i
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases h : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := h
    rw [e.injective.extend_apply]
    simp [toReal]
  · rw [Function.extend_apply' _ _ _ h]
    simp [toReal, Finsupp.embDomain_of_notMem_range e x i h]

/-- The direction of a set seen in more variables is the image of its direction under the
extension by zero. -/
private theorem vectorSpan_embDomain (T : Set (α →₀ ℤ)) :
    vectorSpan ℝ (toReal '' (Finsupp.embDomain e '' T)) =
      (vectorSpan ℝ (toReal '' T)).map (Function.ExtendByZero.linearMap ℝ ℝ ⇑e) := by
  have h : toReal '' (Finsupp.embDomain e '' T) =
      (Function.ExtendByZero.linearMap ℝ ℝ ⇑e).toAffineMap '' (toReal '' T) := by
    simp only [image_image, toReal_embDomain, LinearMap.coe_toAffineMap]
  rw [h, ← AffineMap.map_vectorSpan, LinearMap.toAffineMap_linear]

/-- The dimension of a set does not change if it is seen in more variables. -/
private theorem hasDim_embDomain {T : Set (α →₀ ℤ)} {k : ℕ} (h : HasDim T k) :
    HasDim (Finsupp.embDomain e '' T) k := by
  have hinj : Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ ⇑e) := fun f g hfg ↦
    Function.extend_injective e.injective (0 : β → ℝ) hfg
  change Module.rank ℝ (vectorSpan ℝ (toReal '' (Finsupp.embDomain e '' T))) = k
  rw [vectorSpan_embDomain]
  have := (Submodule.equivMapOfInjective _ hinj (vectorSpan ℝ (toReal '' T))).lift_rank_eq
  change Module.rank ℝ (vectorSpan ℝ (toReal '' T)) = k at h
  rw [h, Cardinal.lift_natCast, eq_comm, Cardinal.lift_eq_nat_iff] at this
  exact this

/-- A frequency seen in more variables is in the narrow cone if and only if it was in it. -/
private theorem embDomain_mem_cone {x : α →₀ ℤ} : x.embDomain e ∈ cone β ↔ x ∈ cone α := by
  refine ⟨fun h a ↦ by simpa using h (e a), fun h b ↦ ?_⟩
  by_cases hb : b ∈ range e
  · obtain ⟨a, rfl⟩ := hb
    simpa using h a
  · rw [Finsupp.embDomain_of_notMem_range e x b hb]

/-- Adding variables commutes with integer combinations. -/
private theorem sum_zsmul_embDomain {κ : Type*} [Fintype κ] (k : κ → ℤ) (γ : κ → α →₀ ℤ) :
    ∑ i, k i • (γ i).embDomain e = (∑ i, k i • γ i).embDomain e := by
  change _ = Finsupp.embDomain.addMonoidHom e (∑ i, k i • γ i)
  simp only [map_sum, map_zsmul]
  rfl

/-- The image of a family in more variables is the range of the family of the images. -/
private theorem image_embDomain_range {κ : Type*} (γ : κ → α →₀ ℤ) :
    Finsupp.embDomain e '' range γ = range fun i ↦ (γ i).embDomain e :=
  (range_comp _ _).symm

/-- Points of the coset generated by a family stay in it when seen in more variables. -/
private theorem embDomain_mem_cosetSpan {κ : Type*} [Finite κ] {γ : κ → α →₀ ℤ} {x : α →₀ ℤ}
    (h : x ∈ cosetSpan (range γ)) :
    x.embDomain e ∈ cosetSpan (range fun i ↦ (γ i).embDomain e) := by
  have := Fintype.ofFinite κ
  obtain ⟨k, hk, rfl⟩ := mem_cosetSpan_range.1 h
  exact mem_cosetSpan_range.2 ⟨k, hk, (sum_zsmul_embDomain e k γ).symm⟩

/-- The extensions of a finite family commute with adding variables. -/
private theorem nExt_embDomain {κ : Type*} [Finite κ] (γ : κ → α →₀ ℤ) (n : ℕ) :
    nExt n (Finsupp.embDomain e '' range γ) = Finsupp.embDomain e '' nExt n (range γ) := by
  have := Fintype.ofFinite κ
  rw [image_embDomain_range]
  ext l
  simp only [mem_image, mem_nExt_range, sum_zsmul_embDomain]
  constructor
  · rintro ⟨hc, k, hk, hpos, rfl⟩
    exact ⟨_, ⟨(embDomain_mem_cone e).1 hc, k, hk, hpos, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨hc, k, hk, hpos, rfl⟩, rfl⟩
    exact ⟨(embDomain_mem_cone e).2 hc, k, hk, hpos, rfl⟩

include e in
/-- A finite set of frequencies with a point of `Λ(Γ) ∩ ℕ₀^d` missing, seen in more variables. -/
private theorem exists_of_missing {κ : Type*} [Finite κ] {γ : κ → α →₀ ℤ} {k : ℕ}
    (hγ : range γ ⊆ cone α) (hdim : HasDim (range γ) k) {p : α →₀ ℤ}
    (hp : p ∈ cosetSpan (range γ)) (hpc : p ∈ cone α) (hpγ : p ∉ range γ) :
    ∃ Γ ⊆ cone β, HasDim Γ k ∧ (∀ n, nExt n (range γ) = range γ → nExt n Γ = Γ) ∧
      Γ ≠ cosetSpan Γ ∩ cone β := by
  have := Fintype.ofFinite κ
  refine ⟨Finsupp.embDomain e '' range γ, ?_, hasDim_embDomain e hdim,
    fun n h ↦ by rw [nExt_embDomain, h], fun h ↦ hpγ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (embDomain_mem_cone e).2 (hγ hx)
  · have : p.embDomain e ∈ Finsupp.embDomain e '' range γ := by
      rw [h, image_embDomain_range]
      exact ⟨embDomain_mem_cosetSpan e hp, (embDomain_mem_cone e).2 hpc⟩
    exact (Finsupp.embDomain_injective e).mem_set_image.1 this

end Transport

/-! ### The dimensions of the examples -/

/-- `setA` has dimension two. -/
private theorem hasDim_setA : HasDim (range famA) 2 := by
  let v : Fin 2 → Fin 3 → ℝ := ![![3, -3, 0], ![2, -1, -1]]
  have h0 : toReal (famA 0) - toReal (famA 1) = v 0 := by
    ext i
    fin_cases i <;> norm_num [v, famA, toReal, vec_apply]
  have h1 : toReal (famA 0) - toReal (famA 2) = v 1 := by
    ext i
    fin_cases i <;> norm_num [v, famA, toReal, vec_apply]
  refine hasDim_of v ?_ (fun j ↦ ?_) (vectorSpan_le_of (mem_range_self 0) ?_)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 : g 0 * 3 + g 1 * 2 = 0 := by
      simpa [v, Fin.sum_univ_two] using congr_fun hg 0
    have e2 : g 1 = 0 := by simpa [v, Fin.sum_univ_two] using congr_fun hg 2
    exact Fin.forall_fin_two.2 ⟨by linarith, e2⟩
  · fin_cases j
    · exact h0 ▸ sub_mem_vectorSpan (mem_range_self _) (mem_range_self _)
    · exact h1 ▸ sub_mem_vectorSpan (mem_range_self _) (mem_range_self _)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp
    · change toReal (famA 1) - toReal (famA 0) ∈ _
      rw [← neg_sub, h0]
      exact neg_mem (Submodule.subset_span (mem_range_self _))
    · change toReal (famA 2) - toReal (famA 0) ∈ _
      rw [← neg_sub, h1]
      exact neg_mem (Submodule.subset_span (mem_range_self _))

/-- A set whose direction contains all the unit vectors has full dimension. -/
private theorem hasDim_of_single {d : ℕ} {T : Set (Fin d →₀ ℤ)}
    (h : ∀ j, Pi.single j 1 ∈ vectorSpan ℝ (toReal '' T)) : HasDim T d := by
  refine hasDim_of (fun j ↦ Pi.single j 1) (Pi.linearIndependent_single_one _ _) h ?_
  have : Submodule.span ℝ (range fun j : Fin d ↦ (Pi.single j 1 : Fin d → ℝ)) = ⊤ := by
    rw [← (Pi.basisFun ℝ (Fin d)).span_eq]
    congr 2
    ext j : 1
    rw [Pi.basisFun_apply]
  rw [this]
  exact le_top

/-- `setB` has dimension three. -/
private theorem hasDim_setB : HasDim (range famB) 3 := by
  refine hasDim_of_single fun j ↦ ?_
  have hu : ∀ i : Fin 4, toReal (famB i) - toReal (famB 3) ∈ vectorSpan ℝ (toReal '' range famB) :=
    fun i ↦ sub_mem_vectorSpan (mem_range_self _) (mem_range_self _)
  have h : (Pi.single j 1 : Fin 3 → ℝ) = (1 / 4 : ℝ) •
      ((toReal (famB 0) - toReal (famB 3)) + (toReal (famB 1) - toReal (famB 3)) +
        (toReal (famB 2) - toReal (famB 3)) + (toReal (famB j.castSucc) - toReal (famB 3))) := by
    ext i
    fin_cases j <;> fin_cases i <;> norm_num [famB, toReal, vec_apply]
  rw [h]
  exact Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (hu 0) (hu 1)) (hu 2)) (hu _))

/-- `setC n` has dimension three if `n ≥ 3`. -/
private theorem hasDim_setC {n : ℕ} (hn : 3 ≤ n) : HasDim (range (famC n)) 3 := by
  let v : Fin 3 → Fin 4 → ℝ := fun j ↦ toReal (famC n j.succ) - toReal (famC n 0)
  have hmem : ∀ j, v j ∈ vectorSpan ℝ (toReal '' range (famC n)) := fun j ↦
    sub_mem_vectorSpan (mem_range_self _) (mem_range_self _)
  refine hasDim_of v ?_ hmem (vectorSpan_le_of (mem_range_self 0) ?_)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e1 : -g 0 + -g 1 + -g 2 = 0 := by
      simpa [v, famC, toReal, vec_apply, Fin.sum_univ_three] using congr_fun hg 1
    have e2 : g 0 + g 1 * (n + 1) = 0 := by
      simpa [v, famC, toReal, vec_apply, Fin.sum_univ_three] using congr_fun hg 2
    have e3 : -g 0 + -g 1 + g 2 * n = 0 := by
      simpa [v, famC, toReal, vec_apply, Fin.sum_univ_three] using congr_fun hg 3
    have : (3 : ℝ) ≤ n := mod_cast hn
    have hc : g 2 = 0 := by
      have : g 2 * (n + 1) = 0 := by linear_combination e3 - e1
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    have hb : g 1 = 0 := by
      have : g 1 * n = 0 := by linear_combination e2 + e1 + hc
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    exact Fin.forall_fin_succ.2 ⟨by linear_combination -e1 - hb - hc,
      Fin.forall_fin_two.2 ⟨hb, hc⟩⟩
  · rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j => exact Submodule.subset_span (mem_range_self j)

/-- The direction of `setD n` is all of `ℝ^4`. -/
private theorem vectorSpan_setD {n : ℕ} : vectorSpan ℝ (toReal '' range (famD n)) = ⊤ := by
  let v : Fin 4 → Fin 4 → ℝ := fun j ↦ toReal (famD n j.castSucc) - toReal (famD n 4)
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 : g 0 * n + g 1 * (n + 1) = 0 := by
      simpa [v, famD, toReal, vec_apply, Fin.sum_univ_four] using congr_fun hg 0
    have e1 : -(g 0 * n) + g 1 * (-1 + -n) + g 2 * (-1 + -n) + g 3 * (-1 + -n) = 0 := by
      simpa [v, famD, toReal, vec_apply, Fin.sum_univ_four] using congr_fun hg 1
    have e2 : g 1 + g 2 * (n + 1) = 0 := by
      simpa [v, famD, toReal, vec_apply, Fin.sum_univ_four] using congr_fun hg 2
    have e3 : g 0 + g 3 * (n + 1) = 0 := by
      simpa [v, famD, toReal, vec_apply, Fin.sum_univ_four] using congr_fun hg 3
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcd : g 3 = -g 2 := by
      have : (g 2 + g 3) * (n + 1) = 0 := by linear_combination -e1 - e0
      linear_combination (mul_eq_zero.1 this).resolve_right hn0
    have hb : g 1 = -(g 2 * (n + 1)) := by linear_combination e2
    have ha : g 0 = g 2 * (n + 1) := by linear_combination e3 - (n + 1 : ℝ) * hcd
    have hc : g 2 = 0 := by
      have : g 2 * (n + 1) = 0 := by
        rw [ha, hb] at e0
        linear_combination -e0
      exact (mul_eq_zero.1 this).resolve_right hn0
    intro i
    fin_cases i <;> simp [ha, hb, hcd, hc]
  rw [eq_top_iff, ← hv.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact sub_mem_vectorSpan (mem_range_self _) (mem_range_self _)

/-- The point that Examples 3.6 and 3.7 miss is not in `setD n`. -/
private theorem notMem_famD {n : ℕ} (hn : 3 ≤ n) : vec ![0, n + 1, 1, 0] ∉ range (famD n) := by
  rintro ⟨i, hi⟩
  have h0 := DFunLike.congr_fun hi 0
  have h2 := DFunLike.congr_fun hi 2
  have h3 := DFunLike.congr_fun hi 3
  fin_cases i <;> simp [famD, vec_apply] at h0 h2 h3 <;> omega

/-- For `p = 2`: a set of dimension `k ≥ 1` that is not the restriction of a coset. -/
theorem exists_hasDim_ne {k : ℕ} (hk : 1 ≤ k) (e : Fin k ↪ ι) :
    ∃ Γ ⊆ cone ι, HasDim Γ k ∧ Γ ≠ cosetSpan Γ ∩ cone ι := by
  classical
  let γ : Option (Fin k) → Fin k →₀ ℤ := fun o ↦ o.elim 0 fun i ↦ Finsupp.single i 1
  have h0 : (0 : Fin k →₀ ℤ) ∈ range γ := ⟨none, rfl⟩
  have h1 : ∀ i, Finsupp.single i 1 ∈ range γ := fun i ↦ ⟨some i, rfl⟩
  have hγ : range γ ⊆ cone (Fin k) := by
    rintro _ ⟨o, rfl⟩ j
    cases o with
    | none => exact le_rfl
    | some i => exact (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single i (1 : ℤ)) j
  have hdim : HasDim (range γ) k := by
    refine hasDim_of_single fun j ↦ ?_
    have h : (Pi.single j 1 : Fin k → ℝ) = toReal (Finsupp.single j 1) - toReal 0 := by
      ext i
      simp [toReal, Finsupp.single_apply, Pi.single_apply, eq_comm]
    exact h ▸ sub_mem_vectorSpan (h1 j) h0
  let i₀ : Fin k := ⟨0, hk⟩
  have hp : (2 : ℤ) • (Finsupp.single i₀ 1 : Fin k →₀ ℤ) ∈ cosetSpan (range γ) := by
    have := (affineSpan ℤ (range γ)).smul_vsub_vadd_mem 2 (subset_affineSpan ℤ _ (h1 i₀))
      (subset_affineSpan ℤ _ h0) (subset_affineSpan ℤ _ h0)
    rw [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero] at this
    exact this
  obtain ⟨Γ, hΓ, hd, -, hne⟩ := exists_of_missing e hγ hdim hp
    (fun j ↦ by
      rw [Finsupp.smul_apply]
      exact smul_nonneg zero_le_two (hγ (h1 i₀) j))
    (by
      rintro ⟨o, ho⟩
      have := DFunLike.congr_fun ho i₀
      cases o with
      | none => simp [γ] at this
      | some i =>
        simp only [γ, Option.elim_some, Finsupp.smul_apply, Finsupp.single_eq_same,
          Finsupp.single_apply] at this
        split_ifs at this <;> norm_num at this)
  exact ⟨Γ, hΓ, hd, hne⟩

/-- For `p = 4`, `d ≥ 3` and `k = 2`, from Example 3.4. -/
theorem exists_hasDim_two (e : Fin 3 ↪ ι) :
    ∃ Γ ⊆ cone ι, HasDim Γ 2 ∧ nExt 1 Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone ι := by
  have hmiss : vec ![0, 0, 3] ∉ setA := by
    rintro (h | h | h) <;> have := DFunLike.congr_fun h 2 <;> simp [vec_apply] at this
  have hp : vec ![0, 0, 3] ∈ cosetSpan setA ∩ cone (Fin 3) := example_3_4.1 ▸ .inr rfl
  have h1 := example_3_4.2.1
  rw [setA_eq] at hmiss hp h1
  obtain ⟨Γ, hΓ, hd, hn, hne⟩ := exists_of_missing e (setA_eq ▸ setA_subset_cone) hasDim_setA
    hp.1 hp.2 hmiss
  exact ⟨Γ, hΓ, hd, hn 1 h1, hne⟩

/-- For `p = 4` and `d = k = 3`, from Example 3.5. -/
theorem exists_hasDim_three :
    ∃ Γ ⊆ cone (Fin 3), HasDim Γ 3 ∧ nExt 1 Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone (Fin 3) := by
  refine ⟨setB, setB_subset_cone, setB_eq ▸ hasDim_setB, example_3_5.1, fun h ↦ ?_⟩
  have h2 : vec ![2, 2, 2] ∈ setB := h.symm ▸ example_3_5.2.1.1
  rcases h2 with h | h | h | h <;> have := DFunLike.congr_fun h 0 <;> simp [vec_apply] at this

/-! ### The set of Example 3.7 with the unit vectors of new variables -/

/-- The set of Example 3.7 in the first four of `4 + m` variables, together with the unit vectors
of the other `m` variables. -/
private noncomputable def famE (n m : ℕ) : Fin 5 ⊕ Fin m → Fin (4 + m) →₀ ℤ :=
  Sum.elim (fun a ↦ (famD n a).embDomain (Fin.castAddEmb m))
    fun b ↦ Finsupp.single (Fin.natAdd 4 b) 1

/-- An integer combination of the points of `famE`, split into the two kinds of points. -/
private theorem sum_famE (n m : ℕ) (k : Fin 5 ⊕ Fin m → ℤ) :
    ∑ i, k i • famE n m i =
      (∑ a, k (.inl a) • famD n a).embDomain (Fin.castAddEmb m) +
        ∑ b, k (.inr b) • Finsupp.single (Fin.natAdd 4 b) 1 := by
  simp only [Fintype.sum_sum_type, famE, Sum.elim_inl, Sum.elim_inr, sum_zsmul_embDomain]

/-- The new variables are not among the first four. -/
private theorem natAdd_notMem_range (m : ℕ) (b : Fin m) :
    Fin.natAdd 4 b ∉ range (Fin.castAddEmb (n := 4) m) := by
  rintro ⟨a, ha⟩
  have := congr_arg Fin.val ha
  simp at this
  omega

/-- The entry of a combination of the new unit vectors in a new variable. -/
private theorem sum_single_natAdd {m : ℕ} (c : Fin m → ℤ) (b : Fin m) :
    (∑ b', c b' • Finsupp.single (Fin.natAdd 4 b') (1 : ℤ)) (Fin.natAdd 4 b) = c b := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb
    simp [hb]
  · simp

/-- A combination of the new unit vectors vanishes on the first four variables. -/
private theorem sum_single_castAdd {m : ℕ} (c : Fin m → ℤ) (j : Fin 4) :
    (∑ b, c b • Finsupp.single (Fin.natAdd 4 b) (1 : ℤ)) (Fin.castAdd m j) = 0 := by
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have : Fin.natAdd 4 b ≠ Fin.castAdd m j := fun h ↦
    natAdd_notMem_range m b ⟨j, h.symm⟩
  simp [this]

/-- The points of `famE` are in the narrow cone. -/
private theorem famE_subset_cone (n m : ℕ) : range (famE n m) ⊆ cone (Fin (4 + m)) := by
  rintro _ ⟨a | b, rfl⟩
  · exact (embDomain_mem_cone _).2 (setD_subset_cone n (setD_eq n ▸ mem_range_self a))
  · exact fun j ↦
      (Finsupp.single_nonneg.2 zero_le_one : 0 ≤ Finsupp.single (Fin.natAdd 4 b) (1 : ℤ)) j

/-- The set `famE n m` has dimension `4 + m`. -/
private theorem hasDim_famE (n m : ℕ) : HasDim (range (famE n m)) (4 + m) := by
  refine hasDim_of_single fun j ↦ ?_
  set V := vectorSpan ℝ (toReal '' range (famE n m))
  have hfirst : ∀ i : Fin 4, Pi.single (Fin.castAdd m i) 1 ∈ V := by
    intro i
    have hsub : Finsupp.embDomain (Fin.castAddEmb m) '' range (famD n) ⊆ range (famE n m) := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨.inl a, rfl⟩
    refine vectorSpan_mono ℝ (image_mono hsub) ?_
    rw [vectorSpan_embDomain, vectorSpan_setD]
    refine ⟨Pi.single i 1, Submodule.mem_top, ?_⟩
    have h : toReal (Finsupp.single i 1) = Pi.single i 1 := by
      ext a
      simp [toReal, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [← h, ← toReal_embDomain, Finsupp.embDomain_single]
    ext a
    simp [toReal, Finsupp.single_apply, Pi.single_apply, eq_comm]
  induction j using Fin.addCases with
  | left i => exact hfirst i
  | right b =>
    have h : (Pi.single (Fin.natAdd 4 b) 1 : Fin (4 + m) → ℝ) =
        (toReal (famE n m (.inr b)) - toReal (famE n m (.inl 4))) +
          (n + 1 : ℝ) • Pi.single (Fin.castAdd m 1) 1 := by
      have h4 : famE n m (.inl 4) = Finsupp.single (Fin.castAdd m 1) (n + 1 : ℤ) := by
        have : famD n 4 = Finsupp.single 1 (n + 1 : ℤ) := by
          ext a
          fin_cases a <;> simp [famD, vec_apply]
        simp only [famE, Sum.elim_inl, this, Finsupp.embDomain_single]
        rfl
      have h5 : famE n m (.inr b) = Finsupp.single (Fin.natAdd 4 b) 1 := rfl
      ext a
      rw [h4, h5]
      simp only [toReal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply,
        Pi.single_apply, smul_eq_mul, eq_comm (a := a)]
      split_ifs <;> push_cast <;> ring
    rw [h]
    exact add_mem (sub_mem_vectorSpan (mem_range_self _) (mem_range_self _))
      (Submodule.smul_mem _ _ (hfirst 1))

/-- `E_n` does not add points to `famE n m` if `n ≥ 3`. -/
private theorem nExt_famE {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    nExt n (range (famE n m)) = range (famE n m) := by
  refine Subset.antisymm (fun l hl ↦ ?_) (subset_nExt (famE_subset_cone n m))
  rw [mem_nExt_range] at hl
  obtain ⟨hc, k, hk, hpos, rfl⟩ := hl
  rw [sum_famE] at hc ⊢
  have hb : ∀ b, 0 ≤ k (.inr b) := by
    intro b
    have := hc (Fin.natAdd 4 b)
    rwa [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (natAdd_notMem_range m b),
      zero_add, sum_single_natAdd (fun b ↦ k (.inr b))] at this
  have ha : ∑ a, k (.inl a) • famD n a ∈ cone (Fin 4) := by
    intro j
    have := hc (Fin.castAdd m j)
    rw [Finsupp.add_apply, sum_single_castAdd (fun b ↦ k (.inr b)), add_zero] at this
    exact this.trans_eq (Finsupp.embDomain_apply_self (Fin.castAddEmb m) _ j)
  set C := ∑ b, k (.inr b) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun b _ ↦ hb b
  have hCnat : (∑ b, ((k (.inr b)).toNat : ℤ)) = C :=
    Finset.sum_congr rfl fun b _ ↦ Int.toNat_of_nonneg (hb b)
  rw [Fintype.sum_sum_type] at hk hpos
  have hpos' : ∑ a, ((k (.inl a)).toNat : ℤ) ≤ n + 1 - C := by
    have : ∑ a, ((k (.inl a)).toNat : ℤ) + ∑ b, ((k (.inr b)).toNat : ℤ) ≤ n + 1 :=
      mod_cast hpos
    omega
  rw [← hC, Fin.sum_univ_five] at hk
  rw [Fin.sum_univ_five] at hpos'
  rw [sum_famD, vec_mem_cone] at ha
  rcases solve_setD (n := n) (mod_cast hn) hC0 (by omega) hpos' (ha 0) (ha 1) (ha 2) (ha 3)
    with ⟨h, hu⟩ | ⟨h, h0, h1, h2, h3, h4⟩
  · have hz : ∀ b, k (.inr b) = 0 := fun b ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hb b).1 (hC ▸ h) b (Finset.mem_univ b)
    have : ∑ a, k (.inl a) • famD n a ∈ range (famD n) := by
      rw [Fin.sum_univ_five]
      rcases hu with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
        ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ <;> simp [h0, h1, h2, h3, h4]
    obtain ⟨a, ha⟩ := this
    exact ⟨.inl a, by simp [hz, ← ha, famE]⟩
  · obtain ⟨b, hb0⟩ : ∃ b, k (.inr b) ≠ 0 := by
      by_contra hz
      push Not at hz
      simp [hz] at hC
      omega
    have hrest : ∑ b' ∈ Finset.univ.erase b, k (.inr b') = 0 ∧ k (.inr b) = 1 := by
      have h1 := Finset.sum_erase_add Finset.univ (fun b ↦ k (.inr b)) (Finset.mem_univ b)
      have h2 : 0 ≤ ∑ b' ∈ Finset.univ.erase b, k (.inr b') := Finset.sum_nonneg fun b _ ↦ hb b
      have := hb b
      omega
    have hz : ∀ b', b' ≠ b → k (.inr b') = 0 := fun b' h' ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hb b).1 hrest.1 b'
        (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
    refine ⟨.inr b, ?_⟩
    rw [Finset.sum_eq_single b (fun b' _ h' ↦ by rw [hz b' h', zero_smul]) (by simp), hrest.2]
    simp [famE, Fin.sum_univ_five, h0, h1, h2, h3, h4]

/-- The point that the set of Example 3.7 misses, in `4 + m` variables. -/
private theorem missing_famE {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    let p := (vec ![0, n + 1, 1, 0]).embDomain (Fin.castAddEmb m)
    p ∈ cosetSpan (range (famE n m)) ∧ p ∈ cone (Fin (4 + m)) ∧ p ∉ range (famE n m) := by
  have hp : vec ![0, n + 1, 1, 0] ∈ cosetSpan (setC n) ∩ cone (Fin 4) :=
    (example_3_6 (by omega : 2 ≤ n)).1 ▸ .inr rfl
  have hsub : setC n ⊆ range (famD n) := setD_eq n ▸ subset_insert _ _
  refine ⟨?_, (embDomain_mem_cone _).2 hp.2, ?_⟩
  · refine affineSpan_mono ℤ ?_ (embDomain_mem_cosetSpan (Fin.castAddEmb m) (γ := famD n)
      (affineSpan_mono ℤ hsub hp.1))
    rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · rintro ⟨a | b, h⟩
    · exact notMem_famD hn ⟨a, Finsupp.embDomain_injective _ h⟩
    · have := DFunLike.congr_fun h (Fin.natAdd 4 b)
      rw [Finsupp.embDomain_of_notMem_range _ _ _ (natAdd_notMem_range m b)] at this
      simp [famE] at this

/-- For `p = 2(n+1)`, `d ≥ 4` and `k ≥ 3`, from Examples 3.6 and 3.7. If `k ≥ 5`, add to the set of
Example 3.7 the `k - 4` unit vectors of the new variables. -/
theorem exists_hasDim_of_three_le {k : ℕ} (hk : 3 ≤ k) (e : Fin k ↪ ι) (e' : Fin 4 ↪ ι) (n : ℕ) :
    ∃ Γ ⊆ cone ι, HasDim Γ k ∧ nExt n Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone ι := by
  set N := max n 3
  have hN : 3 ≤ N := le_max_right _ _
  -- it suffices to treat the larger index `N`
  suffices ∃ Γ ⊆ cone ι, HasDim Γ k ∧ nExt N Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone ι by
    obtain ⟨Γ, hΓ, hd, hext, hne⟩ := this
    exact ⟨Γ, hΓ, hd, ((nExt_mono (le_max_left _ _) Subset.rfl).trans_eq hext).antisymm
      (subset_nExt hΓ), hne⟩
  obtain rfl | ⟨m, rfl⟩ : k = 3 ∨ ∃ m, k = 4 + m := by
    rcases eq_or_lt_of_le hk with h | h
    · exact .inl h.symm
    · exact .inr ⟨k - 4, by omega⟩
  · have h36 := example_3_6 (by omega : 2 ≤ N)
    have hp : vec ![0, N + 1, 1, 0] ∈ cosetSpan (setC N) ∩ cone (Fin 4) := h36.1 ▸ .inr rfl
    have hmiss : vec ![0, N + 1, 1, 0] ∉ range (famC N) := by
      rintro ⟨i, hi⟩
      refine notMem_famD hN ⟨i.castSucc, Eq.trans ?_ hi⟩
      fin_cases i <;> rfl
    have h1 := h36.2.1
    have hsub := setC_subset_cone N
    rw [setC_eq] at hp h1 hsub
    obtain ⟨Γ, hΓ, hd, hn, hne⟩ := exists_of_missing e' hsub (hasDim_setC hN) hp.1 hp.2 hmiss
    exact ⟨Γ, hΓ, hd, hn N h1, hne⟩
  · obtain ⟨hp, hpc, hpγ⟩ := missing_famE hN m
    obtain ⟨Γ, hΓ, hd, hn, hne⟩ := exists_of_missing e (famE_subset_cone N m)
      (hasDim_famE N m) hp hpc hpγ
    exact ⟨Γ, hΓ, hd, hn N (nExt_famE hN m), hne⟩

end IdempotentHardy
