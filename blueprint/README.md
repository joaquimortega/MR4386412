# Blueprint: Idempotent Fourier multipliers acting contractively on `H^p` spaces (MR4386412)

Source: `literature/10.1007_s00039-021-00586-0.pdf` (authoritative). The TeX (arXiv 2103.16186v2) was compared with it in full: same mathematics, misprints included; only the front matter, the citation style and the numbering of the figures differ.

| Document | Lean modules (`IdempotentHardy/`) | Part of the paper |
|---|---|---|
| `A_torus.md` | `Defs`, `Torus`, `Average` | notation, (2.2) in general form, polynomials are enough |
| `B_lp.md` | `Sufficiency`, `Perturbation`, `LpSets` | Section 2.1: Theorem 1.1, Lemmas 2.3, 2.4, Examples 2.1, 2.2 |
| `C_duality.md` | `Top`, `CircleUniqueness` (vendored from MR4198688), `Nonvanishing`, `Duality`, `NotEven`, `EvenExponent` | Lemma 2.5, `p = ∞`, Lemma 3.1, `p` not even, Theorem 1.3 |
| `D_extensions.md` | `Extension`, `Planar`, `FullDimension` | (1.1), (3.2), Lemmas 3.2, 3.3, 3.8–3.11 |
| `E_examples.md` | `Examples` | Examples 3.4–3.7 |
| `F_main.md` | `Main`, `InfiniteTorus`, `Dirichlet` | Theorems 1.2, 1.4, Section 4, Corollary 4.2 |

```
Defs → Torus → Average → Sufficiency → LpSets          Defs → Extension → Planar, FullDimension, Examples
       Torus → Perturbation → LpSets                    Average, Extension → Top
       Torus → Nonvanishing                             Sufficiency, Nonvanishing, Extension → Duality → NotEven, EvenExponent
Planar, FullDimension, Examples, NotEven, EvenExponent, Top → Main
Examples, NotEven, EvenExponent, Top → InfiniteTorus → Dirichlet
```

**Conventions.** The torus is `ι → Circle` with `ι` countable: `ι = Fin d` is `𝕋^d`, `ι = ℕ` is `𝕋^∞`. So the results "for `d = ∞`" of Section 4.1 are the same theorems. Frequencies are `ι →₀ ℤ`. `P_Λ` is described by its action on functions
(`IsContractiveLp`, `IsContractiveHp`); `isContractive…_iff_operator` and `…_iff_trigPoly` say that this is the same as a bounded operator of norm `≤ 1` and as a contraction on the polynomials. The empty set is excluded in Theorem 1.1, as in the paper.

**Quoted results proved here:** the duality of `ℤ^d/Λ` and `Λ^⊥` (for what is used), Shapiro's characterization of orthogonality, `f ≠ 0` a.e. for `f ∈ H^1` (instead of `log|f| ∈ L^1`), density of polynomials, the Bohr correspondence for Dirichlet polynomials.
No result of the literature is a hypothesis.

**Not formalized** (mentioned in the paper and not used): the theorems of Helson, Rudin and Cohen on bounded projections of `L^1`; in Examples 2.1 and 2.2, the description of the annihilators and the remark that these are all the contractive projection sets for `L^p(𝕋)` (only the formulas for the projections are proved); the alternative proof of Theorem 1.1 with Andô's theorem and Riesz–Thorin; Douglas' theorem; Bayart–Mastyło; the equality in (4.1) (only `≥` and the
contractive case are used); the Bohr correspondence as an isomorphism of the completed spaces (it is proved for the Dirichlet polynomials, on which `ℋ^p` is built); the description of the contractive sets of `ℋ^p`, which the paper omits; the discussion of the local embedding problem; Problem 4.1 (open); sets of infinite dimension in `𝕋^∞` (Theorem 1.2 for `d = ∞` is proved for every finite `k`); the formula of p. 1410 for the projection on `{Ω(n) = m}`; the isomorphism `(ℚ₊,×) ≅ ℤ^(∞)` (only `ℕ → ℕ₀^(∞)`, in `range_bohrLift`).
