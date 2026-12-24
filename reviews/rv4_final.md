# Final referee rv4: corrected paper, notebook, red PDF, challenge file

Severity: **must fix** (a false statement remains), **should fix** (gap, wrong reference, item of the notebook not carried out), **remark**. Journal pages; TeX lines of `fixed/idempotent_multipliers_fixed.tex`.

**Verdict.** The new proofs (`p = ∞`, `p` not even, Lemmas 3.8, 3.9, 3.11, sets of dimension `k`) are correct. One false step is left in the corrected paper, in Lemma 3.10 (finding 1); the lemma is true, and blueprint and Lean do it correctly. The 65 statements are faithful; no must-fix finding in Lean.

## A. Corrected paper and notebook

**1. MUST FIX. Proof of Lemma 3.10 (p. 1403), "In the first case…"; NOTEBOOK 16.** The text says: if `v₁-v₂` is `α`-admissible, then `ind(v₂, v₁-v₂) > ind(v₁,v₂)`. False, also after the correction of item 16.
 - `α = (1,3)`, `v₁ = (1,-1)`, `v₂ = (2,-3)`: `v₁-v₂ = (-1,2)` is admissible (`α+v₁-v₂ = (0,5)`), but `ind(v₁,v₂) = -3` and `ind(v₂,v₁-v₂) = -4`. When both differences are admissible one has to choose the right one.
 - Even with the right choice the index need not increase if `v₁-v₂` is `(+,+)`: `v₁ = (5,-1)`, `v₂ = (2,-3)`, both indices are `-3`. Then one is done.

 `blueprint/D_extensions.md` (`exists_negIndex_lt`) has the correct argument (`a ≥ c`, two cases). Replacement for the first two sentences of the paragraph:
 ```tex
 In the first case, we may assume that the first entry of $v_1$ is at least as large as that of $v_2$. Then $v_1-v_2$ is $\alpha$-admissible, since its second entry is larger than that of $v_1$. If it is of the form $(+,+)$, then we are done. Otherwise its second entry is negative, and we observe that $\ind(v_2, v_1-v_2)>\ind(v_1,v_2)$.
 ```
 NOTEBOOK 16, add: "and `v₁`, `v₂` must be numbered so that `v_{1,1} ≥ v_{2,1}`: for `α = (1,3)`, `v₁ = (1,-1)`, `v₂ = (2,-3)`, `v₁-v₂` is admissible and the index decreases from `-3` to `-4`. If `v₁-v₂` is `(+,+)` the index may stay the same, but then one is done." It is more than a misprint; mention Lemma 3.10 in the first paragraph of the notebook too.

**2. SHOULD FIX. Example 3.7, case `k₅ ≥ 1` (p. 1396; not in NOTEBOOK).** "The fourth coordinate is currently equal to `-k₁`" is wrong: it is `k₁+(n+1)k₄ = k₁`. With `-k₁ = k₂ ≥ 0` there would be no contradiction, so the printed sentence does not give `k₁ = 0`. Replace by
 ```tex
 The fourth coordinate is currently equal to $k_1=-k_2\leq0$, which means that $k_1=0$ and hence $k_2=0$.
 ```
 In the same example "points in `ℕ₀^d`" → `\mathbb{N}_0^4`.

**3. SHOULD FIX. Proof of Theorem 1.4 (p. 1408; not in NOTEBOOK).** "By Theorem 1.3, we know that `Γ_n` is a contractive projection set for `H^p(𝕋⁴)` if and only if `p = 2,4,…,2(n+1)`": Theorem 1.3 is only about even `p`. For the other `p`, `p = ∞` included, one needs Theorem 1.2 (c) (`dim Γ_n = 3` and `Γ_n` is not the restriction of a coset). Replace by
 ```tex
 By Theorem~\ref{thm:shapirogeometric} and Example~\ref{ex:d4} if $p$ is an even integer, and by Theorem~\ref{thm:TdprojHp} (c) otherwise, we know that
 ```
 Also, `T_{m,n}f = 0` for large `m` uses that `0 ∉ Γ_n`. Add: "since in this case `T_{m,n}f = 0` for every sufficiently large `m`, because `0` is not in `Γ_n`".

**4. SHOULD FIX. Theorem 1.4 and Corollary 4.2, `p = ∞` (NOTEBOOK 20 not fully carried out).** The notebook says that "densely defined" is weak-* also for `ℋ^∞`. In the TeX this is only in a parenthesis on the first page ("here and below") and in the proof of Theorem 1.4; Corollary 4.2 says nothing. Add in both statements, after "for every `1 ≤ p ≤ ∞`":
 ```tex
 (in the weak-$\ast$ sense if $p=\infty$)
 ```

**5. SHOULD FIX. Lemma 2.5 (NOTEBOOK 9, last clause, not in the TeX).** In the three suprema before (2.12) and in (2.12) the condition `|1+z_j| ≥ 2(1-ε)` has no quantifier; for one `j` only, the estimate of `ϑ` fails. Replace "and we are done. Suppose therefore that" by
 ```tex
 and we are done. Suppose therefore that, with the condition $|1+z_j|\geq 2(1-\varepsilon)$ required for every $j=1,2,\ldots,d$ here and in what follows,
 ```

**6. SHOULD FIX. Lemma 3.3 (p. 1393; not in NOTEBOOK).** It needs `n ≥ 1`, and the paper allows `n = 0` in `E_n`: for `T = {0,1} ⊆ ℕ₀`, `E_0^∞(T) = T ≠ ℕ₀`. Lean has `hn : 1 ≤ n`. Replace "Let `T` be a subset of `ℕ₀^d`." by
 ```tex
 Let $n\geq1$ and let $T$ be a subset of $\mathbb N^d_0$.
 ```
 Add to NOTEBOOK B.

**7. SHOULD FIX. Lemma 3.1, `p = 1` (NOTEBOOK 10, second clause, not in the TeX).** `log|f| ∈ L¹` is false for `f = 0`. Replace "because the functions `f` that we consider are in `H¹(𝕋^d)`" by
 ```tex
 because we may assume that $f\neq0$ (otherwise there is nothing to prove) and the functions $f$ that we consider are in $H^1(\mathbb T^d)$
 ```

**8. Remark. Introduction, p. 1378 (not in NOTEBOOK).** "a difficult open problem to describe the sets `Λ` that yield bounded operators on `L^p` when `p ≠ 1,2`": `p = ∞` must be excluded too, since by duality it is the case `p = 1`. → `$p\neq 1,2,\infty$`.

**9. Remark. New proof of Lemma 3.11, Case 3.** "The three last inequalities show" → "The two last inequalities show": the fifth combination uses `b₁+p₁ > a₁+2c₁` and `b₃+p₃ > 2a₃+c₃`; the second entry uses only `a₂,c₂ ≤ b₂`. Also, `w` is defined and then `β := α+(y-x)`; write `β := α+w`.

**10. Remark. Formula (3.2)** is stated for finite `Γ` and is now used for the infinite set `E_2^∞(T)`. Replace "Suppose that `Γ = {γ_1,…,γ_k}`" by "Suppose that `{γ_1,…,γ_k}` is a finite subset of `Γ`; … if and only if there are such a subset and functions …", or add after (3.2): "For infinite `Γ` the same holds with a finite subset of `Γ` that depends on `λ`."

**11. Remark. Proof of Theorem 1.3.** (3.1) is required for every `f` in `H^p` with frequencies in `Γ`, but the proof treats finite `Γ₀`. Add: "By the proof of Lemma 3.1 it is enough to consider polynomials `f`."

**12. Remark. Misprints not in the notebook.** p. 1380 "Two of our examples …, has an interesting application" → "have"; p. 1385 "Proof Theorem 1.1" → "Proof of Theorem 1.1"; p. 1389 "when `p` not even integer" → "when `p` is not an even integer"; p. 1392 "subject to condition" → "subject to the condition"; p. 1396 "We retain the first four entries as above the points" → "We retain the first four entries of the points as above"; p. 1408 "into a infinite cartesian product" → "an infinite".

**13. Remark. Overview 3.1.** "Both constructions are quite intricate in the case of `2`-extensions" describes the old proofs. "Both constructions are more delicate in the case of `2`-extensions" is safe.

**14. Remark. NOTEBOOK, order.** Item 27 is between 4 and 5. Either renumber (with the tags of `CHANGES.md`) or say that numbers follow the date of discovery.

The other items of the notebook that I recomputed are right: 1, 2 (`(7,4)`), 3 (`(31,20)`), 4 (indices), 5, 6, 8, 9, 12–15, 19–23, 25, 27 (all the points).

## B. Red PDF (27 pages, all seen)

**15. SHOULD FIX. p. 19, "[Figure 3.2 is deleted.]"** The journal numbers the figures 1–4, so there is no Figure 3.2 in print, and the deleted figure of Lemma 3.8 is not mentioned. → "[Figures 3 and 4 of the printed paper are deleted.]"

**16. Remark. p. 17, line "Note that here we have used an `(n+1)`-extension…"** sticks out 11pt into the right margin (readable); p. 9, "It is therefore possible…", 4pt; clean PDF, "Then `P_Γg₁ = g₂`…", 7pt. A `\allowbreak` or `\sloppy` for the paragraph solves them.

No formula is cut, no broken reference, red text readable. The struck-out formula of p. 2 is dense but legible.

## C. `IdempotentHardyChallenge.lean` and README

All the definitions and the 65 statements were compared with the paper. No vacuous statement, no missing hypothesis, no superfluous restriction. Theorems 1.1–1.4, Lemmas 2.3–2.5, 3.1–3.3, 3.8–3.11, Examples 2.1, 2.2, 3.4–3.7 and Corollary 4.2 are all there; only Problem 4.1 (open) is missing. Differences with the paper, all harmless: `n ≥ 1` in Lemma 3.3 (necessary, finding 6); three arbitrary points in Lemma 3.8 (stronger); `negIndex` for two vectors (said in the docstring); Theorem 1.4 and Corollary 4.2 are "if and only if", as in the abstract, with density in separate theorems.

**17. SHOULD FIX (docstring). `exists_blockWeight_large`.** "The lower bound in (4.1)": (4.1) is the equality `‖T_{m,n}‖ = ‖P_{Γ_n}‖^m`; the bound proved is the last display of the proof, which has no number. → "The lower bound for the norm of `T_n` at the end of the proof of Theorem 1.4 (it contains the inequality `≥` of (4.1)): if `Γ` …".

**18. Remark (docstrings).** `lemma_3_3`: say "for `n ≥ 1`; it is false for `n = 0`". `exists_contractive_iff`: the statement only gives the existence of a set; write "There is a set `Γ ∌ 0` that is a contractive projection set if and only if `p = 2, 4, …, 2(n+1)`: the one of Example 3.4 for `n = 1` and of Example 3.6 for `n ≥ 2`." `cosetSpan_nExt` and `nExt_nCompletion` have none: "`Λ(E_n(Γ)) = Λ(Γ)`", "`E_n(E_n^∞(T)) = E_n^∞(T)`".

**19. SHOULD FIX. README.** (a) `@FILES@` and `@LINES@` are not filled in; (b) `blueprint/QUALITY_PASS.md` is linked and does not exist. Both before publication.

**20. Remark. README table.** All names exist in the files given. The row "(1.1), (3.2)" has nothing for (1.1): add `exists_isRep_of_mem`. Suggested rows: "(2.1) | `isContractiveLp_translate_iff` | `Sufficiency.lean`", "(2.10) is false | `not_affineIndependent_generates` | `Extension.lean`".

## What I checked
- Every argument of the corrected TeX, line by line; the identities of the new proofs by hand.
- By script (`scratch/rv4/a.py`, `b.py`, `c.py`): all the points of Figure 1; Example 3.6 for `n = 2, 3, 4` and Example 3.7 for `n = 2, 3`; the extended set of dimension 5 and 6 (`n = 3`); the descent of Lemma 3.8 on 75208 random cases; the existence of the combination (3.15) on 20000 random quadruples; the expansions of Lemmas 2.3, 2.4; Lemma 2.5 for `d = 2`; the claim of Lemma 3.10 (it fails in 3739 cases of a small box, never if `v_{1,1} ≥ v_{2,1}` and `v₁-v₂` has mixed signs).
- The printed text of the places of the findings, in the journal PDF. The list of 65 names against `comparator/config.json` and the table of README. The existing `comparator/last_run.log` ends with "Your solution is okay!".

## What I did not check
- Lean proofs, builds, and the comparator (not run by me); I ran nothing in Lean.
- The quoted literature (Rudin, Andô, Douglas, Shapiro, Helson, Cohen, Harper, the results on composition operators and Dirichlet series).
- The new proof of Lemma 3.9 was checked by hand only, not by script.
- The journal PDF was compared with `base.tex` only at the places above, not in full.
