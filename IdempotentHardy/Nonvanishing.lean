/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Torus

/-!
# Functions of `H^1` vanish only on null sets

On the circle this is the uniqueness theorem of F. and M. Riesz. On the torus the paper quotes
Rudin's theorem that `log |f|` is integrable; here the set of zeros is shown to be invariant under
the rotations of each variable.
-/

open MeasureTheory Set
open scoped ENNReal

public noncomputable section

namespace IdempotentHardy

/-- An integrable function on the circle without Fourier coefficients of negative index is zero
almost everywhere or different from zero almost everywhere. -/
theorem ae_eq_zero_or_ae_ne_zero_circle {u : Circle → ℂ}
    (hu : Integrable u (Measure.haarMeasure ⊤))
    (h : ∀ n : ℕ, ∫ w, u w * (w : ℂ) ^ (n + 1) ∂Measure.haarMeasure ⊤ = 0) :
    (∀ᵐ w ∂Measure.haarMeasure ⊤, u w = 0) ∨ ∀ᵐ w ∂Measure.haarMeasure ⊤, u w ≠ 0 := sorry

/-- A function of `H^1(𝕋^d)` that is not zero is different from zero almost everywhere. -/
theorem MemHardy.ae_ne_zero {ι : Type*} [Countable ι] {f : (ι → Circle) → ℂ} (hf : MemHardy 1 f)
    (h0 : ¬ f =ᵐ[haarT ι] 0) : ∀ᵐ z ∂haarT ι, f z ≠ 0 := sorry

end IdempotentHardy
