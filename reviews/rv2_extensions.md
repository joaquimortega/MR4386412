# Review rv2: `Defs` (combinatorial part), `Extension`, `Planar`, `FullDimension`, `Examples`

Read: PDF p. 1378–1380, 1387, 1390–1407 (p. 1403, 1404, 1406 also as page images, because the text extraction loses primes and `≠`), `D_extensions.md`, `E_examples.md`, the use in `F_main.md`, `NOTEBOOK.md` items 1–4, 12–18, C.

## Verdicts
| Module | Lean statements | Written proofs |
|---|---|---|
| `Defs` (cone … negIndex) | true to the paper, no problem with `Γ = ∅`, `Γ` infinite, `ι` infinite | – |
| `Extension` | all true; one unused hypothesis (6) | correct except a rounding slip in Lemma 3.2 (3) |
| `Planar` | all true | correct, checked line by line |
| `FullDimension` | all true | correct, checked line by line; key lemma now proved by `omega` (4) |
| `Examples` | all true | correct |
| `NOTEBOOK` 1–4, 12–18 | – | 1, 2, 4, 12–17 confirmed; 3 overstated (2); 18 one wrong entry (7); **the errors in the proof of Lemma 3.9 are missing (1)** |

No blocker. No Lean statement has to change. Two majors, both in the documents.

## Findings

**1. MAJOR (NOTEBOOK, `D_extensions.md`): the printed proof of Lemma 3.9 (p. 1401–1402) is wrong and this is recorded nowhere.** The lemma is true; the blueprint proof is correct. The blueprint uses another descent and gives no reason. These are the places. Write `τ = (1+u+v)α₃ - uα₁ - vα₂` when `α₃ ∈ Δ(α₁,α₂,τ)`.
 - (a) *Main case, `k < m`: "`τ₁ = τ+(α₁-α₂)+k(α₂-α₃)` is in `Δ(α₁,α₂,τ)`" is false.* The coefficient of `α₁` in the coordinates of the triangle is `1 - ku/(1+u+v)`, and `k = ⌊v/(1+u)⌋+2`; it can be negative. Example, in the plane `x+y+z = 20`: `α₁ = (20,0,0)`, `α₂ = (0,20,0)`, `α₃ = (7,11,2)`, `τ = (0,0,20)`; `τ = 10α₃ - (7/2)α₁ - (11/2)α₂ ∉ Λ({α₁,α₂,α₃})`, `m = 11`, `k = 3`, and `τ₁ = (-1,7,14)`, outside the cone.
  Exchanging `α₁` and `α₂` does not help: then `k = 2` and `τ₁ = (6,-2,16)`. For `u ≤ v` half-integers in `[3/2, 81/2]` both choices fail in 467 of 820 cases. So this is the essential step, and it is not a misprint.
 - (b) *Main case, `k = m`: "`β = τ+(m-1)(α₂-α₃)` solves our problem" is false.* `β` has coefficient `-u` at `α₁` and less than one unit of `α₃`, so it is outside the triangle whenever `u > 0`. Example: `α₁ = (16,0,0)`, `α₂ = (0,16,0)`, `α₃ = (3,3,10)`, `τ = (0,0,16)`: `m = k = 2`, `β = (-3,13,6)`; with `α₁ ↔ α₂`, `(13,-3,6)`. (Easy repair: `k = m` forces `u < 1`; if `0 < u < 1`, `Δ(τ,α₂,α₃)` already has smaller area; if `u = 0`, the claim is true.)
 - (c) *The "trivial" case: "for `k = m-1` and `i = 1` or `2` the point `τ-k(α₃-α_i)` is in the closure of `Δ(α₁,α₂,τ)`" is false for a general numbering.* With `τ = λ₁α₁+λ₂α₂+λ₃α₃`, `k ≥ 1`, it holds iff `0 ≤ λ₂ ≤ 1` (`i = 1`) or `0 ≤ λ₁ ≤ 1` (`i = 2`). Example in `ℕ₀⁴`: `α₁ = (0,1,0,5)`, `α₂ = (0,0,3,4)`, `α₃ = (2,0,5,0)`, `τ = (3,2,0,0) = 2α₁-(5/2)α₂+(3/2)α₃`: none of `α₃`, `α₃±(α₂-α₁)` is in the triangle, `m = 2`,
  and the two points are `(1,3,-5,5)`, `(1,2,-2,4)`. *Repair:* number the points so that `λ₃` is the largest coefficient; then the claim is true (proof: if two coefficients are `≤ 0`, `α₃` is in the triangle; if `λ₁ > 0 > λ₂` and `λ₁ > 1`, then `λ₂ = 1-λ₁-λ₃ < -λ₃` and `α₃+α₁-α₂` is in it; otherwise `0 ≤ λ₁ ≤ 1`).
 - Correct in the printed proof: the reduction to `τ`, `α₃` on the same side (some `λ_i > 0`), the case `τ ∈ (α₁,α₂)`, the implicit replacement of `α₃` by `α₃±(α₂-α₁)`, the idea of decreasing the area.
 *Fix.* NOTEBOOK, section A, new item: "**p. 1402, Lemma 3.9.** `τ₁` need not be in `Δ(α₁,α₂,τ)`" with example (a), and (b), (c) in one line each; repair: C.1. In the first lines of the notebook, change the count ("Two auxiliary claims are false"). In `D_extensions.md`, before the proof of Lemma 3.9: "The descent inside the triangle is replaced, because the one of the paper leaves the triangle (NOTEBOOK)".

**2. MAJOR (NOTEBOOK item 3, `D_extensions.md` Planar): the claim against the final part of Lemma 3.8 is too strong.** The numbers are right (`(31,20)`: `I₅ ∩ ℤ = {12}`, `I₆ ∩ ℤ = {15}`, `[31/12] = 2`), and `dist` is the distance of real intervals. But the lemma is about 2-extensions, and with them the steps `j ≤ L = [m/(r+1)]` *always* connect `I_t` with `I_{t+1}`:
 the gap between the integers is `< dist+2 ≤ m/(2(r+1))+2 < (L+1)/2+2 ≤ 2L`, since `L ≥ 2` for `r ≤ m/2-1`; and `ξ+ξ_a+ξ_b-α₁-α₂` with `a, b ≤ L` has the right level. (Checked for all `m < 400`: the gap is `> L` in 8158 cases, never `> 2L`.) So this is an incomplete justification, not a false step "that needs a new argument".
 What does need care is the combination with item 2: the corrected `ξ₂` has step `(m+3)/2 > m/2+1`, outside the range `j ≤ m/2+1` treated in the final part, so the range must be extended (it can: checked for all odd `m < 500`, `n > m/2`).
 *Fix.* Item 3: "the text does not say that a 2-extension with two of the steps is needed; with it the argument works, because …; with the corrected `ξ₂` one needs `j ≤ (m+3)/2`". Keep "the levels are `k ≤ n`" (correct). In `D`, replace "because the one of the paper is wrong as printed" by "because it is shorter, and the printed one needs the corrections of NOTEBOOK 2, 3".

**3. minor (`D_extensions.md`, Lemma 3.2).** For `s < 0`, `k = ⌊s⌋` gives a point *beyond* `η`, not between (`s = -1/2`: `k = -1`), so it is not known to be in the cone. *Fix:* "exchanging `α` and `β` we may assume `s ≥ 0`" (if `s < 0`, `η = β+(1-s)(α-β)`), or round towards `0`.

**4. minor, simplification (`exists_two_extension`).** "Checked by computer for entries up to 12 and 9" can be replaced by a proof: both lists are true over the reals (LP case tree) and `omega` proves both as lemmas on 12 integers in a few seconds in total. Shorter lists suffice:
 - `A, B, C` maximal in coordinates 1, 2, 3, `A₁+B₁+C₁ < 2p₁`, `2p₂ < A₂`: one of the five combinations of the text is good. The hypothesis `2A₃ < p₃` is not used, so the step "`2A-p` is good unless" can be deleted.
 - `A` maximal in 1, 2 and `C` in 3: the first nine combinations suffice; `2A-p`, `2A-q`, `2A-C` can be deleted. None of the nine can be omitted.
 The case division (one, two, three different maximal points) is complete, and the two symmetries used are correct.

**5. minor (`D_extensions.md`, `mem_nExt_iff`).** The fragment "`l + ∑m⁻_α α + Nγ·0…`:" is meaningless; delete it. The rest of the proof is right.

**6. minor (`lemma_3_3`).** `[Finite ι]` is not needed: the partial sums have finite support, so `r` exists for every `ι` (for infinite `ι` the hypothesis `h` is contradictory anyway). *Fix:* delete `[Finite ι]`. The other hypotheses are needed (`n = 0` is false).

**7. minor (NOTEBOOK item 18).** Case 5, "add `v_i` to `v_i`" is not a misprint: `v_i` is replaced by a multiple. Delete it. Missing there: p. 1406, "If eventually `v_{2,3} = v_{3,1}`" → `v_{2,3} ≤ v_{1,3}` (this is what makes `v₁-v₂` of the form `(+,+,+)`).

**8. minor (NOTEBOOK item 15).** It can be sharper: for general points the printed extension is false. Adding `(1,1)`, `(2,0)` in the new coordinates (`k = 6`) gives `2(1,1)-(2,0) = (0,2) ∈ E₁(Γ) \ Γ`. And "affinely independent" does not give dimension `k`: the points must be linearly independent (for `k = 5` the single point `0` is affinely independent and the dimension stays 4).

**9. minor (`E_examples.md`).** The determinant "`±(N+1)²·…≠0`" is exactly `-(N+1)²`.

## What was checked
- **Definitions.** `cosetSpan ∅ = ∅`, `nExt n ∅ = ∅`; the junk value `extDist = 0` outside `Λ(Γ)` does no harm because `nExt` asks for `l ∈ cosetSpan Γ`; the infimum over all base points is the one of the paper. `nCompletion` is `⋃_{k≥1}E_n^k`. `HasDim` is the real affine dimension (`HasDim ∅ 0` is true, only `k ≥ 1` is used). `negIndex` is only for pairs; enough, since Lemma 3.11 no longer uses it.
- **`Extension`.** (3.2) both directions, with `n = 0`. `exists_isCoset_inter_iff` needs `Γ.Nonempty` (`ι` empty). `eq_cosetSpan_inter_iff_iUnion`, `nCompletion_subset` need no hypothesis. `not_affineIndependent_generates`: also for `a = b`.
- **Lemma 3.8 (new proof).** All identities and signs of `mem_of_nExt_two_eq` (`u = v`; `u' = u-v-1`, `u'+v = u-1`) and of the reduction `c' = a₁+a₂-a₃`; dependent and repeated points are allowed.
- **Lemma 3.9 (new proof).** (*) follows from minimality and is inherited by the new triangles, since `|D|` and the coset do not change; the step `u ≥ v+1` lowers `⌊u+v⌋` by at least 1; for `|u-v| < 1` the coefficients `s-2`, `s-2u`, `s-2v` are `≥ 0` because `u,v ≥ 1`; `τ'` is a 2-extension. `ι` may be infinite.
 Brute force: `E_2^∞(T) = Λ(T) ∩ ℕ₀^d` for 2451 sets of three points and 1684 of four or five, `d = 3, 4`: no exception.
- **Lemma 3.10.** The step for all `u, v ∈ [-5,5]²` independent (13808 pairs) with the smallest `α`: no exception.
- **Lemma 3.11 (new proof).** The `4×4` determinant is multiplied by `c_j` because `∑c = 1`; `|D|` unbounded gives `Γ` infinite; Dickson (`WellQuasiOrderedLE (Fin 3 → ℕ)` is found by instance search; `Pi.isPWO` does not exist); `Γ_Z` is 1-closed; `#Z = 0, 1, 2` all covered; the conclusion holds for every `α ∈ T`.
- **Examples.** Enumeration of (3.2): 3.4; 3.5; 3.6 for `n = 2,…,6` (false for `n = 1`); 3.7 for `n = 3, 4, 5` (`n = 2`: exactly `(6,0,0,0)`, as in item 14); unit vectors added for `n = 3, 4`. The statement (*) of `E_examples.md` was checked by hand, `C = 0` and `C ≥ 1`.
- **Notebook.** Item 1: the counterexample and both repairs are correct. Item 2: `(7,4)` is right; the printed Case 3 fails for 1306 pairs with `m < 200`, the corrected one for none, and in all 1306 the corrected `ξ₂` is the only one that works. Item 4: index `-8` before and after. Items 12, 13, 14, 16, 17: confirmed.
