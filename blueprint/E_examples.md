# E. Examples 3.4–3.7 (`Examples`)
By (3.2) with multiplicities: `l ∈ E_n(Γ)` for a finite `Γ = {γ_1,…,γ_r}` iff `l ∈ ℕ₀^d` and `l = ∑k_iγ_i` with `k ∈ ℤ^r`, `∑k_i = 1`, `∑k_i⁺ ≤ n+1`. (Prove this once, for an injective family.) `l ∈ Λ(Γ)` iff `l = ∑k_iγ_i`, `∑k_i = 1`.
- **3.4** `l = k₁(3,0,0)+k₂(0,3,0)+k₃(1,1,1)`: `k₃ ≥ 0`, `3k₁+k₃ ≥ 0`, `3k₂+k₃ ≥ 0`, sum 1. The solutions are the three points and `(-1,-1,3)`, with value `(0,0,3)`: `∑k⁺ = 3`, a `2`-extension and not a `1`-extension. (Third coordinate `k₃ ≥ 0`; `k₃ = 1-k₁-k₂`; `omega`.)
- **3.5** `k₁,…,k₄`, `4k_i + k₄ ≥ 0`, `∑k⁺ ≤ 2`: `k₄ ≤ 2` gives `k_i ≥ 0`, so `k₄ ≥ -4k_i` …: if `k₄ ≥ 0` all are `≥ 0` and sum 1. If `k₄ ≤ -1`, `k_i ≥ 1` for `i = 1,2,3`, and `∑k⁺ ≥ 3`. `(2,2,2)` has `k = (1,1,1,-2)`. Then Lemma 3.3 with `α = (1,1,1)`, `β = (2,2,2)`.
- **3.6** (p. 1394–1396). `k₁(n,1,0,1)+k₂(n+1,0,1,0)+k₃(0,0,n+1,0)+k₄(0,0,0,n+1)`: `k₁ ≥ 0`; `nk₁+(n+1)k₂ ≥ 0`; `k₂+(n+1)k₃ ≥ 0`; `k₁+(n+1)k₄ ≥ 0`; sum 1. This is the paper's system in other coordinates (`j₁ = k₂`, `j₂ = k₃`, `j₃ = k₄`). Follow its four cases on `j₁`. Solutions: the four points and `(n+1,-n,1,-1)`, value `(0,n+1,1,0)`, with `∑k⁺ = n+2`.
- **3.7** (p. 1396) `k₅(0,n+1,0,0)`. **General statement with new variables** (*): let `n ≥ 3`, `C ≥ 0`, `∑k_i = 1-C`, `∑k⁺ ≤ n+1-C`, and `∑k_iγ_i ≥ 0`. If `C = 0`, `k` is a unit vector. If `C ≥ 1`, then `k = 0` and `C = 1`.
 `C = 0`: `k₅ = 0` is 3.6; `k₅ ≥ 1` and `k₅ ≤ -1` as in the paper. `C ≥ 1`: all `|k_i| ≤ n`; second, third and fourth coordinates: `k₁+(n+1)k₅ ≥ 0`, `k₂+(n+1)k₃ ≥ 0`, `k₁+(n+1)k₄ ≥ 0` give `k₃,k₄,k₅ ≥ 0`, so `k₁+k₂ ≤ 0`; first: `n(k₁+k₂)+k₂ ≥ 0` with `k₂ ≤ n` gives `k₁+k₂ ∈ {-1,0}`; `-1` forces `k₂ = n`, `k₁ = -(n+1)`, but `∑k⁻ ≤ n`.
 So `k₂ = -k₁ ≥ 0`, `k₃=k₄=k₅=0`, `C = 1`, and the second coordinate gives `k₁ ≥ 0`: `k = 0`.
 Completion: `(0,n+1,1,0) ∈ E_{n+1}`, then `n+2` steps `+(0,0,1,0)` from `(n,1,0,1)`; all intermediate points are in the cone. Lemma 3.3 with `α = (0,0,n+1,0)`, `β = (n,1,n+2,1)`.
## Sets of dimension `k`
Embed `Fin 4` (or `Fin 3`, `Fin k`) in `ι` with `Finsupp.embDomain`; the coordinates outside the image are 0. `Γ ≠ Λ(Γ) ∩ ℕ₀^d` because a point of `Λ(Γ) ∩ ℕ₀^d` is missing.
- `exists_hasDim_ne`: `{0} ∪ {e_i : i < k}`; `2e_1` is missing. Dimension: the vector span contains the `k` unit vectors.
- `exists_hasDim_two`: Example 3.4; differences `(3,-3,0)`, `(2,-1,-1)`. `exists_hasDim_three`: Example 3.5; missing `(2,2,2)`.
- `exists_hasDim_of_three_le`: `N = max(n,3)` and `nExt_mono` (the paper does not say what to do for `n ≤ 2`; the sets for larger `n` serve). `k = 3`: Example 3.6 in the coordinates `e'`; missing `(0,N+1,1,0)`. `k ≥ 4`: `setD N` in the first four coordinates of `e` and the unit vectors `e_4,…,e_{k-1}` (**`k-4` points, not `d-k` as printed**). Closed by (*), with `C` the sum of the coefficients of the
 unit vectors, which are the other coordinates of `l`, hence `≥ 0`. Dimension `k`: the five points of `setD N` are affinely independent (determinant `-(N+1)²`) so their affine span is `ℝ⁴ × 0`, which contains `0` and the first four unit vectors; the differences with the other unit vectors give the rest. Missing: `(0,N+1,1,0)`.

## Implementation notes
- The description of `E_n` of a finite family (`mem_nExt_range`, `mem_cosetSpan_range`) does not need the family to be injective: it is stated for any family indexed by a finite type.
- Example 3.7, `C = 0` (`solve_setD_zero`): the cases `k₅ ≥ 1` and `k₅ ≤ -1` were written out as follows. If `k₅ ≥ 1`, then `n(k₁+k₂) ≤ (n+1)(1-k₅) ≤ 0`, the first coordinate and `-n ≤ k₁` give `k₁+k₂ = 0`, hence `k₅ = 1`, and then `k₂ = k₃ = k₄ = 0`. If `k₅ ≤ -1`, then `k₁ = n+1`, `k₅ = -1`,
  `k₂ = k₃ = 0` and `k₄ ≥ -1`, against `∑k = 1`.
- The dimension of the sets is computed once on `Fin d` and transported by `Finsupp.embDomain` (`exists_of_missing`). For `setD` the four differences are shown to be linearly independent directly, without the determinant.
- NOTEBOOK: for `k ≥ 4` the construction adds `k-4` unit vectors, not `d-k` as printed.
