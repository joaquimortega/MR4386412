/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Extension

/-!
# Examples 3.4, 3.5, 3.6 and 3.7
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

/-- **Example 3.4.** -/
theorem example_3_4 : cosetSpan setA ∩ cone (Fin 3) = setA ∪ {vec ![0, 0, 3]} ∧
    nExt 1 setA = setA ∧ nExt 2 setA = cosetSpan setA ∩ cone (Fin 3) := sorry

/-- **Example 3.5.** -/
theorem example_3_5 : nExt 1 setB = setB ∧ vec ![2, 2, 2] ∈ nExt 2 setB ∧
    nCompletion 2 setB = cosetSpan setB ∩ cone (Fin 3) := sorry

/-- **Example 3.6.** -/
theorem example_3_6 {n : ℕ} (hn : 2 ≤ n) :
    cosetSpan (setC n) ∩ cone (Fin 4) = setC n ∪ {vec ![0, n + 1, 1, 0]} ∧
    nExt n (setC n) = setC n ∧ nExt (n + 1) (setC n) = cosetSpan (setC n) ∩ cone (Fin 4) := sorry

/-- **Example 3.7.** -/
theorem example_3_7 {n : ℕ} (hn : 3 ≤ n) :
    nExt n (setD n) = setD n ∧ vec ![n, 1, n + 2, 1] ∈ nCompletion (n + 1) (setD n) ∧
    nCompletion (n + 1) (setD n) = cosetSpan (setD n) ∩ cone (Fin 4) := sorry

/-! ### Sets of a given dimension that are not restrictions of cosets -/

variable {ι : Type*}

/-- For `p = 2`: a set of dimension `k ≥ 1` that is not the restriction of a coset. -/
theorem exists_hasDim_ne {k : ℕ} (hk : 1 ≤ k) (e : Fin k ↪ ι) :
    ∃ Γ ⊆ cone ι, HasDim Γ k ∧ Γ ≠ cosetSpan Γ ∩ cone ι := sorry

/-- For `p = 4`, `d ≥ 3` and `k = 2`, from Example 3.4. -/
theorem exists_hasDim_two (e : Fin 3 ↪ ι) :
    ∃ Γ ⊆ cone ι, HasDim Γ 2 ∧ nExt 1 Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone ι := sorry

/-- For `p = 4` and `d = k = 3`, from Example 3.5. -/
theorem exists_hasDim_three :
    ∃ Γ ⊆ cone (Fin 3), HasDim Γ 3 ∧ nExt 1 Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone (Fin 3) := sorry

/-- For `p = 2(n+1)`, `d ≥ 4` and `k ≥ 3`, from Examples 3.6 and 3.7. If `k ≥ 5`, add to the set of
Example 3.7 the `k - 4` unit vectors of the new variables. -/
theorem exists_hasDim_of_three_le {k : ℕ} (hk : 3 ≤ k) (e : Fin k ↪ ι) (e' : Fin 4 ↪ ι) (n : ℕ) :
    ∃ Γ ⊆ cone ι, HasDim Γ k ∧ nExt n Γ = Γ ∧ Γ ≠ cosetSpan Γ ∩ cone ι := sorry

end IdempotentHardy
