/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import IdempotentHardy.InfiniteTorus

/-!
# Hardy spaces of Dirichlet series: the Bohr correspondence and Corollary 4.2
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public noncomputable section

namespace IdempotentHardy

/-- The Bohr correspondence is an isometry, `1 ≤ p < ∞`: the Besicovitch means converge to the norm
in `L^p(𝕋^∞)` of the Bohr lift. -/
theorem tendsto_besicovitchMean {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (a : ℕ+ →₀ ℂ) :
    Tendsto (besicovitchMean p.toReal a) atTop
      (𝓝 ((eLpNorm (trigPoly (bohrLift a)) p (haarT ℕ)).toReal ^ p.toReal)) := sorry

/-- The Bohr correspondence is an isometry from the Dirichlet polynomials, with the norm of `ℋ^p`,
to `H^p(𝕋^∞)`, for `1 ≤ p ≤ ∞`. -/
theorem dirichletNorm_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℕ+ →₀ ℂ) :
    dirichletNorm p a = (eLpNorm (trigPoly (bohrLift a)) p (haarT ℕ)).toReal := sorry

/-- The Bohr correspondence maps the Dirichlet polynomials onto the polynomials. -/
theorem range_bohrLift :
    range bohrLift = {c : (ℕ →₀ ℤ) →₀ ℂ | (c.support : Set (ℕ →₀ ℤ)) ⊆ cone ℕ} := sorry

/-- **Corollary 4.2.** For every `n ≥ 1` there is a linear operator on the Dirichlet polynomials
that extends to a bounded operator on `ℋ^p`, `1 ≤ p ≤ ∞`, that is, it is bounded for the norm of
`ℋ^p`, if and only if `p = 2, 4, …, 2(n+1)`. -/
theorem corollary_4_2 {n : ℕ} (hn : 1 ≤ n) : ∃ T : (ℕ+ →₀ ℂ) →ₗ[ℂ] (ℕ+ →₀ ℂ),
    ∀ p : ℝ≥0∞, 1 ≤ p →
      ((∃ C : ℝ, ∀ a, dirichletNorm p (T a) ≤ C * dirichletNorm p a) ↔
        ∃ k ∈ Finset.Icc 1 (n + 1), p = 2 * k) := sorry

end IdempotentHardy
