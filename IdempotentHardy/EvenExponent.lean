/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Duality

/-!
# Theorem 1.3: contractive projection sets for `H^{2(n+1)}`
-/

open Set
open scoped ENNReal

public section

namespace IdempotentHardy

/-- **Theorem 1.3.** A subset `Γ` of `ℕ₀^d` is a contractive projection set for `H^{2(n+1)}(𝕋^d)` if
and only if `E_n(Γ) = Γ`. Here `ι` is any countable set of variables. -/
theorem theorem_1_3 {ι : Type*} [Countable ι] (n : ℕ) {Γ : Set (ι →₀ ℤ)} (hΓ : Γ ⊆ cone ι) :
    IsContractiveHp (2 * (n + 1)) Γ ↔ nExt n Γ = Γ := sorry

end IdempotentHardy
