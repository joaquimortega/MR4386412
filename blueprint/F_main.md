# F. Main results (`Main`, `InfiniteTorus`, `Dirichlet`)
## Theorem 1.2
`Γ ⊆ ℕ₀^d` of dimension `k ≥ 1` is not empty, so the property is `Γ = Λ(Γ) ∩ ℕ₀^d` (`exists_isCoset_inter_iff`). Let `Γ` be a contractive projection set.
- `p = ∞`: `eq_cosetSpan_inter_of_top`. `p < ∞` not even: `eq_cosetSpan_inter_of_not_even`. `p = 2(n+1)`: `E_n(Γ) = Γ` (Theorem 1.3); so `E_m^∞(Γ) = Γ` for `m ≤ n`.
- `k = 1`, `n ≥ 1`: Lemma 3.2. `d = k = 2`, `n ≥ 1`: `nCompletion_one_eq_of_hasDim_two`. `k = 2`, `n ≥ 2`: Lemma 3.9. `d = k = 3`, `n ≥ 2`: `nCompletion_two_eq_of_hasDim_three`.
- Necessity: `p = 2`: `exists_hasDim_ne`. `p = 4`: `exists_hasDim_two`, `exists_hasDim_three`. `p = 2(n+1)`, `d ≥ 4`, `k ≥ 3`: `exists_hasDim_of_three_le`. All with Theorem 1.3.
Prove one lemma for a general countable `ι` and embeddings; both theorems are instances.
## Theorem 1.4 (p. 1408)
- `exists_contractive_iff`: `n = 1`: `setA`; `n ≥ 2`: `setC n`. For `p = 2(n'+1)`: `E_{n'}(Γ) = Γ` iff `n' ≤ n` (examples and `nExt_mono`). Other `p`: `Γ` is not the restriction of a coset.
- Boundedness for `p = 2k`, `k ≤ n+1`. `S_m = blockSet Γ m ∩ ℕ₀^(∞)` satisfies `E_{k-1}(S_m) = S_m`: by (3.2) block by block. By Theorem 1.3 for `𝕋^∞`, `P_{S_m}` is a contraction (the paper takes (4.1) with `‖P_Γ‖ = 1`; this way one avoids Fubini for an operator that acts on some of the variables). A polynomial `c` has finitely many frequencies, and each is in finitely many `S_m` (`0 ∉ Γ`, `m` large), so `T_n c` is a finite sum `∑m^{-2}P_{S_m}c`, of norm `≤ (π²/6)‖c‖` (`hasSum_zeta_two`). `exists_multiplier_of_trigPoly` with `S = cone` gives the extension.
- Unboundedness (`exists_blockWeight_large`). By `isContractiveHp_iff_trigPoly` there is a polynomial `q` on `𝕋^r` with `‖P_Γq‖ > ‖q‖ > 0`; `1+δ` = the quotient. `Q(z) = ∏_{j ∈ B_m} q(z_{block j})`, `B_m` the `m` blocks of `blockSet Γ m`. `T_nQ = m^{-2}∏(P_Γq)(z_{block j})`: a frequency of `Q` is `0` on the blocks outside `B_m`, and `0 ∉ Γ`, so it is not in `S_{m'}`, `m' ≠ m`.
 `‖∏_j F(z_{block j})‖_p = ‖F‖_p^m`: the image of `haarT ℕ` under `z ↦ (block_j z)_j` is `Measure.pi fun _ ↦ haarT (Fin r)`: `measurePreserving_monoMap` for the family `(j,i) ↦ single (r*j+i) 1`, `haarT_eq_pi`, `Measure.infinitePi_map_curry` with `infinitePi_eq_pi`; then `integral_fintype_prod_eq_pow` for `|F|^p`. For `p = ∞`: `‖F‖_∞` is attained (compactness), `enorm_le_eLpNorm_top`. `r ≥ 1`, because for `r = 0` and `0 ∉ Γ`, `Γ = ∅` is contractive.
- `theorem_1_4`: `w = blockWeight Γ`; `(1+δ)^m/m² → ∞`.
- Density. `p < ∞`: `exists_trigPoly_tendsto`. For `p = ∞` the polynomials, and also the functions of finitely many variables, are not dense in norm (NOTEBOOK); `dense_trigPoly_top`: `exists_trigPoly_tendsto` with `p = ∞` for the bound and `p = 1` for the convergence; `tendstoInMeasure_of_tendsto_eLpNorm`, `TendstoInMeasure.exists_seq_tendsto_ae`.
## Dirichlet series (p. 1409–1410)
- Flow `φ_t = (p_j^{-it})_j ∈ 𝕋^∞`; `(Bf)(φ_t) = f(it)`. For continuous `F` on `𝕋^∞`: `(1/2T)∫_{-T}^T F(φ_t)dt → ∫F dm`: for `F = z^α`, `α ≠ 0`, `∑α_j log p_j ≠ 0` (unique factorization) and the integral of `e^{-iat}` is bounded; then linearity and `exists_trigPoly_near` (the argument with the Weierstrass theorem quoted on p. 1409). Take `F = |Bf|^p`.
- `p = ∞`: `sup_{Re s>0}|f(s)| ≤ ‖Bf‖_∞`: `n^{-s}` is a completely multiplicative function with values `|·| ≤ 1` at the primes, and a polynomial is bounded on the closed polydisc by its supremum on the torus (`MR2811605/BohnenblustHille/BohrCorrespondence.lean`, `Polydisc.lean`). `≥`: by the previous item the flow is dense (a nonempty open set has positive measure), and `f(it) = lim f(σ+it)`.
- `range_bohrLift`: `primeIndex` is a bijection of `ℕ+` onto the cone.
- **Corollary 4.2**: `T a (n) = w(α(n)) a(n)`; `bohrLift (T a) = multiplier w (bohrLift a)`; Theorem 1.4 and `dirichletNorm_eq`.
## Implementation notes
- Theorem 1.2: the lemmas are for a general countable `ι` with embeddings `Fin k ↪ ι`, `Fin 4 ↪ ι`; both theorems are instances.
- Theorem 1.4, independence of the blocks: instead of `measurePreserving_monoMap`, `haarT_eq_pi` and currying, the map `z ↦ (block_j z)_j` is a continuous surjective group homomorphism, so it maps the Haar measure to the Haar measure, which is the product measure.
- Theorem 1.4, `r ≥ 1` is not needed separately: the hypothesis that `Γ` is not contractive suffices.
- `p = ∞` in `dirichletNorm_eq`: `sup ≤ ‖Bf‖_∞` uses the maximum principle on the polydisc (the key step of `supNorm_le_of_forall_torus`, adapted from MR2811605 `Polydisc.lean`) for an `MvPolynomial`. For `≥`, instead of the density of the flow, the equidistribution is applied to `max(|Bf| - S, 0)`, which vanishes on the flow; hence it vanishes a.e.
