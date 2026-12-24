/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.Extension

/-!
# Two-dimensional sets of frequencies: Lemmas 3.8 and 3.9
-/

open Set

public section

namespace IdempotentHardy

variable {ι : Type*}

/-- The step of Lemma 3.8. A set `Γ` with `E_2(Γ) = Γ` that contains `a`, `b`, `c` contains the
points `(1 + u + v) a - u b - v c` of the narrow cone, for `u, v ≥ 0`. -/
theorem mem_of_nExt_two_eq {Γ : Set (ι →₀ ℤ)} (hΓ : nExt 2 Γ = Γ) (u v : ℕ) {a b c : ι →₀ ℤ}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (h : (1 + u + v) • a - u • b - v • c ∈ cone ι) : (1 + u + v) • a - u • b - v • c ∈ Γ := sorry

/-- **Lemma 3.8.** The `2`-completion of a set `T` of three points of `ℕ₀^d` is `Λ(T) ∩ ℕ₀^d`. The
points need not be affinely independent. -/
theorem lemma_3_8 (a : Fin 3 → ι →₀ ℤ) (ha : ∀ j, a j ∈ cone ι) :
    nCompletion 2 (range a) = cosetSpan (range a) ∩ cone ι := sorry

/-- **Lemma 3.9.** The `2`-completion of a set `T` of dimension two is `Λ(T) ∩ ℕ₀^d`. -/
theorem lemma_3_9 {T : Set (ι →₀ ℤ)} (hT : T ⊆ cone ι) (h : HasDim T 2) :
    nCompletion 2 T = cosetSpan T ∩ cone ι := sorry

end IdempotentHardy
