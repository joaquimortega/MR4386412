/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Extension

/-!
# Sets of codimension zero in `ℕ₀²` and `ℕ₀³`: Lemmas 3.10 and 3.11
-/

open Set

public section

namespace IdempotentHardy

/-- The step of Lemma 3.10. If `u`, `v` are linearly independent vectors with `α`, `α + u`, `α + v`
in a set `Γ` with `E_1(Γ) = Γ`, then either `Γ` contains `α + w` for a nonzero `w` with nonnegative
entries, or there is such a pair with a larger negativity index. -/
theorem exists_negIndex_lt {Γ : Set (Fin 2 →₀ ℤ)} (hΓ : nExt 1 Γ = Γ) {α u v : Fin 2 →₀ ℤ}
    (hα : α ∈ Γ) (hu : α + u ∈ Γ) (hv : α + v ∈ Γ) (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    (∃ w, w ≠ 0 ∧ w ∈ cone (Fin 2) ∧ α + w ∈ Γ) ∨
      ∃ u' v', α + u' ∈ Γ ∧ α + v' ∈ Γ ∧ u' 0 * v' 1 - u' 1 * v' 0 ≠ 0 ∧
        negIndex u v < negIndex u' v' := sorry

/-- **Lemma 3.10.** Let `T` be a set of three affinely independent points of `ℕ₀²`. For every `α` in
`T` there is `β` in `E_1^∞(T)` such that the entries of `β - α` are positive. -/
theorem lemma_3_10 {a : Fin 3 → Fin 2 →₀ ℤ} (ha : ∀ j, a j ∈ cone (Fin 2))
    (h : AffineIndependent ℝ fun j (i : Fin 2) ↦ (a j i : ℝ)) (j : Fin 3) :
    ∃ β ∈ nCompletion 1 (range a), ∀ i, 0 < (β - a j) i := sorry

/-- The `1`-completion of a two-dimensional subset of `ℕ₀²` is `Λ(T) ∩ ℕ₀²`. -/
theorem nCompletion_one_eq_of_hasDim_two {T : Set (Fin 2 →₀ ℤ)} (hT : T ⊆ cone (Fin 2))
    (h : HasDim T 2) : nCompletion 1 T = cosetSpan T ∩ cone (Fin 2) := sorry

/-- The key step of Lemma 3.11: for four points of `ℕ₀³` there is a `2`-extension
`∑ c_j x_j ∈ ℕ₀³`, with `∑ c_j = 1` and `∑ c_j^+ ≤ 3`, in which some coefficient has absolute value
at least two. -/
theorem exists_two_extension (x : Fin 4 → Fin 3 → ℤ) (hx : ∀ j i, 0 ≤ x j i) :
    ∃ c : Fin 4 → ℤ, ∑ j, c j = 1 ∧ ∑ j, (c j).toNat ≤ 3 ∧ (∃ j, 2 ≤ |c j|) ∧
      ∀ i, 0 ≤ ∑ j, c j * x j i := sorry

/-- **Lemma 3.11.** Let `T` be a set of four affinely independent points of `ℕ₀³`. For every `α` in
`T` there is `β` in `E_2^∞(T)` such that the entries of `β - α` are positive. -/
theorem lemma_3_11 {a : Fin 4 → Fin 3 →₀ ℤ} (ha : ∀ j, a j ∈ cone (Fin 3))
    (h : AffineIndependent ℝ fun j (i : Fin 3) ↦ (a j i : ℝ)) (j : Fin 4) :
    ∃ β ∈ nCompletion 2 (range a), ∀ i, 0 < (β - a j) i := sorry

/-- The `2`-completion of a three-dimensional subset of `ℕ₀³` is `Λ(T) ∩ ℕ₀³`. -/
theorem nCompletion_two_eq_of_hasDim_three {T : Set (Fin 3 →₀ ℤ)} (hT : T ⊆ cone (Fin 3))
    (h : HasDim T 3) : nCompletion 2 T = cosetSpan T ∩ cone (Fin 3) := sorry

end IdempotentHardy
