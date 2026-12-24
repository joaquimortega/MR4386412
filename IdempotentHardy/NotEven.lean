/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Duality

/-!
# Theorem 1.2 if `p < ∞` is not an even integer
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

/-- The first coefficient of the power series `F(ε)` of the paper, for independent variables. Here
`m_+ = ∑ m_j^+` and `m_- = ∑ m_j^-`, and the limit of `F(ε) / ε^(m_+ + m_-)` is
`binom(q/2, m_+) binom(q/2 - 1, m_-) (m_+)! (m_-)! / ∏ |m_j|!`. -/
theorem tendsto_integral_div_pow {d : ℕ} (q : ℝ) (m : Fin d →₀ ℤ) :
    let mp := ∑ j, (m j).toNat
    let mm := ∑ j, (-m j).toNat
    Tendsto (fun ε : ℝ ↦ (∫ z : Fin d → Circle,
        ((‖1 + (ε : ℂ) * ∑ j, (z j : ℂ)‖ ^ (q - 2) : ℝ) : ℂ) * (1 + (ε : ℂ) * ∑ j, (z j : ℂ)) *
          conj (mono m z) ∂haarT (Fin d)) / (ε : ℂ) ^ (mp + mm)) (𝓝[>] 0)
      (𝓝 ((Ring.choose (q / 2) mp * Ring.choose (q / 2 - 1) mm *
        ((mp.factorial * mm.factorial : ℕ) / ∏ j, ((m j).natAbs.factorial : ℝ)) : ℝ) : ℂ)) := sorry

/-- For `1 ≤ p < ∞` not an even integer, a contractive projection set for `H^p(𝕋^d)` is the
restriction of a coset. -/
theorem eq_cosetSpan_inter_of_not_even {ι : Type*} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) (heven : ∀ n : ℕ, p ≠ 2 * n) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι)
    (h : IsContractiveHp p Γ) : Γ = cosetSpan Γ ∩ cone ι := sorry

end IdempotentHardy
