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
-/

open MeasureTheory Set
open scoped ENNReal

public noncomputable section

namespace IdempotentHardy

variable {ι : Type*} [Countable ι] {p : ℝ≥0∞} {Λ : Set (ι →₀ ℤ)}

/-- A contractive projection set for `L^p`, `p ≠ 2`, is closed under linear reflection. -/
theorem IsContractiveLp.two_smul_sub_mem (hp : 1 ≤ p) (hp2 : p ≠ 2) (h : IsContractiveLp p Λ)
    {α β : ι →₀ ℤ} (hα : α ∈ Λ) (hβ : β ∈ Λ) : 2 • β - α ∈ Λ := sorry

/-- A contractive projection set for `L^p`, `p ≠ 2`, that contains `0` is closed under the sum of
independent elements. -/
theorem IsContractiveLp.add_mem_of_linearIndependent (hp : 1 ≤ p) (hp2 : p ≠ 2)
    (h : IsContractiveLp p Λ) (h0 : 0 ∈ Λ) {α β : ι →₀ ℤ} (hα : α ∈ Λ) (hβ : β ∈ Λ)
    (hind : LinearIndependent ℤ ![α, β]) : α + β ∈ Λ := sorry

/-- **Theorem 1.1.** For `1 ≤ p ≤ ∞`, `p ≠ 2`, a nonempty subset `Λ` of `ℤ^d` is a contractive
projection set for `L^p(𝕋^d)` if and only if it is a coset in `ℤ^d`. Here `ι` is any countable set
of variables, so that `𝕋^∞` is included. -/
theorem theorem_1_1 (hp : 1 ≤ p) (hp2 : p ≠ 2) (hΛ : Λ.Nonempty) :
    IsContractiveLp p Λ ↔ IsCoset Λ := sorry

end IdempotentHardy
