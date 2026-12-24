/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.LpSets
public import IdempotentHardy.Top
public import IdempotentHardy.NotEven
public import IdempotentHardy.EvenExponent
public import IdempotentHardy.Planar
public import IdempotentHardy.FullDimension
public import IdempotentHardy.Examples

/-!
# Theorem 1.2: the contractive restriction property
-/

open scoped ENNReal

public section

namespace IdempotentHardy

/-- **Theorem 1.2.** Let `1 ≤ p ≤ ∞` and `1 ≤ k ≤ d`.
(a) If `d = 2` or `k = 1`, then `H^p(𝕋^d)` enjoys the contractive restriction property of dimension
`k` if and only if `p ≠ 2`.
(b) If `d = k = 3`, or `d ≥ 3` and `k = 2`, then it does if and only if `p ≠ 2, 4`.
(c) If `d ≥ 4` and `k ≥ 3`, then it does if and only if `p` is not an even integer. -/
theorem theorem_1_2 {p : ℝ≥0∞} (hp : 1 ≤ p) {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (d = 2 ∨ k = 1 → (ContractiveRestrictionProperty (Fin d) p k ↔ p ≠ 2)) ∧
    ((d = 3 ∧ k = 3) ∨ (3 ≤ d ∧ k = 2) →
      (ContractiveRestrictionProperty (Fin d) p k ↔ p ≠ 2 ∧ p ≠ 4)) ∧
    (4 ≤ d ∧ 3 ≤ k →
      (ContractiveRestrictionProperty (Fin d) p k ↔ ∀ n : ℕ, p ≠ 2 * n)) := sorry

/-- Theorem 1.2 for the infinite-dimensional torus `𝕋^∞` (Section 4.1). -/
theorem theorem_1_2_infinite {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (k = 1 → (ContractiveRestrictionProperty ℕ p k ↔ p ≠ 2)) ∧
    (k = 2 → (ContractiveRestrictionProperty ℕ p k ↔ p ≠ 2 ∧ p ≠ 4)) ∧
    (3 ≤ k → (ContractiveRestrictionProperty ℕ p k ↔ ∀ n : ℕ, p ≠ 2 * n)) := sorry

end IdempotentHardy
