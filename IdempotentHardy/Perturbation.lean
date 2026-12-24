/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Torus

/-!
# Lemmas 2.3 and 2.4: small perturbations of `1 + ε z` and `1 + ε (z₁ + z₂)`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace IdempotentHardy

variable {p : ℝ≥0∞}

/-- **Lemma 2.3.** With `c_p = 2/p - 1`, for every small `ε > 0`,
`‖c_p ε z̄ + 1 + ε z‖_p < ‖1 + ε z‖_p`. For `p = ∞` the value of `2 / p.toReal` is `0`. -/
theorem lemma_2_3 (hp : 1 ≤ p) (hp2 : p ≠ 2) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin 1 → Circle ↦
        ((2 / p.toReal - 1 : ℝ) : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)) p (haarT (Fin 1)) <
      eLpNorm (fun z : Fin 1 → Circle ↦ 1 + ε * (z 0 : ℂ)) p (haarT (Fin 1)) := sorry

/-- The expansion in the proof of Lemma 2.3. -/
theorem integral_norm_rpow_line {q : ℝ} (hq : 1 ≤ q) (c : ℝ) :
    (fun ε : ℝ ↦ ∫ z : Fin 1 → Circle, ‖(c : ℂ) * ε * conj (z 0 : ℂ) + 1 + ε * (z 0 : ℂ)‖ ^ q
        ∂haarT (Fin 1) - (1 + (q ^ 2 / 4 * (c + 1 - 2 / q) ^ 2 + q - 1) * ε ^ 2))
      =O[𝓝 0] fun ε ↦ ε ^ 3 := sorry

/-- The expansion in the proof of Lemma 2.4. -/
theorem integral_norm_rpow_plane {q : ℝ} (hq : 1 ≤ q) (c : ℝ) :
    (fun ε : ℝ ↦ ∫ z : Fin 2 → Circle,
        ‖1 + ε * ((z 0 : ℂ) + z 1) + (c : ℂ) * ε ^ 2 * (z 0 * z 1)‖ ^ q ∂haarT (Fin 2) -
          (1 + q ^ 2 / 2 * ε ^ 2 +
            q ^ 2 / 4 * ((c + q / 2 - 1) ^ 2 + (q - 2) ^ 2 / 8) * ε ^ 4))
      =O[𝓝 0] fun ε ↦ ε ^ 6 := sorry

/-- **Lemma 2.4**, (2.5). With `c_p = 1 - p/2`, for every small `ε > 0`,
`‖1 + ε (z₁ + z₂) + c_p ε² z₁ z₂‖_p < ‖1 + ε (z₁ + z₂)‖_p`. -/
theorem lemma_2_4 (hp : 1 ≤ p) (hp2 : p ≠ 2) (hpt : p ≠ ∞) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    eLpNorm (fun z : Fin 2 → Circle ↦ 1 + ε * ((z 0 : ℂ) + z 1) +
        ((1 - p.toReal / 2 : ℝ) : ℂ) * ε ^ 2 * (z 0 * z 1)) p (haarT (Fin 2)) <
      eLpNorm (fun z : Fin 2 → Circle ↦ 1 + ε * ((z 0 : ℂ) + z 1)) p (haarT (Fin 2)) := sorry

/-- **Lemma 2.4**, (2.6), with the values `2√2` and `3` of the two norms. -/
theorem lemma_2_4_top :
    eLpNorm (fun z : Fin 2 → Circle ↦ 1 + (z 0 : ℂ) + z 1 - z 0 * z 1) ∞ (haarT (Fin 2)) =
        ENNReal.ofReal (2 * √2) ∧
      eLpNorm (fun z : Fin 2 → Circle ↦ 1 + (z 0 : ℂ) + z 1) ∞ (haarT (Fin 2)) = 3 := sorry

end IdempotentHardy
