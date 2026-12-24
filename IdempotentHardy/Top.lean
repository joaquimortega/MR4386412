/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Average
public import IdempotentHardy.Extension

/-!
# Theorem 1.2 for `p = ∞`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public noncomputable section

namespace IdempotentHardy

/-- **Lemma 2.5.** For `d ≥ 1`, `α ∈ ℤ^d` and every small `ε > 0`,
`‖d + ∑ z_j - ε z^α‖_∞ < ‖d + ∑ z_j‖_∞`. -/
theorem lemma_2_5 {d : ℕ} (hd : 0 < d) (α : Fin d →₀ ℤ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin d → Circle ↦ (d : ℂ) + ∑ j, (z j : ℂ) - ε * mono α z) ∞
        (haarT (Fin d)) <
      eLpNorm (fun z : Fin d → Circle ↦ (d : ℂ) + ∑ j, (z j : ℂ)) ∞ (haarT (Fin d)) := sorry

/-- A contractive projection set for `H^∞(𝕋^d)` is the restriction of a coset. -/
theorem eq_cosetSpan_inter_of_top {ι : Type*} [Countable ι] {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι)
    (h : IsContractiveHp ∞ Γ) : Γ = cosetSpan Γ ∩ cone ι := sorry

end IdempotentHardy
