# Audit Notes (`Apolar071`)

This file records the exact formalization scope, definitional choices, and axiom transparency for the Lean 4.35.0 formalization of *Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the Bernardi–Oneto–Taufer (2024) Questions* (`v1.02`).

## 1. Complete Unconditional Coverage (Zero External Bridges)

All 11 numbered results in `minimal_apolar_regularity_v1.02_flat.tex` are formalized and proved 100% unconditionally from Mathlib `v4.35.0` and Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `ExternalInputs`, zero structural envelopes, zero `native_decide`, and zero proof holes:

- **Theorem 1.1** (`Apolar071.thm_1_1_main`): Exact cactus rank `cr(F_{k,m}^{(d)}) = k(m + 2)` for `d ≥ 3`, `k ≥ 2`, `m > k³ + 11k² + 12k`; exact collinear support `S = {p₁, …, p_k}` and local Artinian Gorenstein `(1, m, 1)` component classification; universal regularity obstruction `h¹(I_W(j)) ≥ max(0, k - j - 1)` and `reg(W) ≥ k - 1` (the natural scheme `Z` has `reg(Z) = max(2, k - 1)`, i.e., regularity `2` at `k = 2` where `k - 1 = 1` and attaining the lower bound `k - 1` for `k ≥ 3`); negative resolution of BOT Q1/Q2 and AGATES Problems 4 & 6(1); strict uniqueness `W = Z` at `(3, 2)`; and for `k ≥ d + 1` `dim_K(K_d) = (k - d)km` together with an injective function from the `K`-points of the syzygy vector space `K_d` to ideals of minimal apolar schemes (constructed explicitly in `Apolar071.Proofs.NaturalSchemeAndSharpness` via `proof_thm_1_1_moduli_family`).
- **Theorem 1.2** (`Apolar071.thm_1_2_d2_sharpness`): Exact degree sharpness at `d ∈ {1, 2}`: every minimal apolar scheme satisfies `reg(W) ≤ d - 1 < d`.
- **Theorem 1.3** (`Apolar071.thm_1_3_m2_collapse`): Existence of a `3`-regular length-`4k` apolar scheme of `F_{k,2}^{(3)}` (`k ≥ 5`) supported exclusively on four collinear points `{p₁, p₂, p₃, p₄}` (constructed explicitly in `Apolar071.Proofs.NaturalSchemeAndSharpness`).
- **Lemma 2.1** (`Apolar071.lem_2_1_natural_Z`): Saturation, apolarity, local Artinian Gorenstein `(1, m, 1)` structure, exact Hilbert function, and regularity `max(2, k - 1)` of `Z`.
- **Lemma 2.2** (`Apolar071.lem_2_2_subscheme`): Subscheme regularity obstruction for `k` collinear support points.
- **Proposition 2.3** (`Apolar071.prop_2_3_reduction`): Colon-ideal reduction from all degrees `d ≥ 4` to `d = 3`.
- **Lemmas 3.1–3.5** (`lem_3_1_budget`, `lem_3_2_socle`, `lem_3_3_offline`, `lem_3_4_s0`, `lem_3_5_online`): Global surplus-overlap ceiling `D_big + Ω ≤ 2k`, symmetric submatrix rank and local-ring unit-invariance and socle rank bounds, off-line bound `d_q^U ≤ Δ(W_q) + 2Ω + 5`, curvilinear-safe `S_0`-collapse `dim(U_rem) ≤ 2Ω² + 5Ω`, and unit-automorphism pigeonhole on-line bounds.

`Conjecture 6.1` (`\label{conj:m3}`) and `Problem 6.2` (`\label{prob:mincr}`) are open questions and are recorded as `NOT COUNTED` in `CLAIM_MAP.tsv`.

## 2. Definitional Notes

1. **Zero-dimensional projective schemes via saturated homogeneous ideals:** By the standard projective scheme-ideal correspondence and Hilbert–Serre theorem, a nonempty `0`-dimensional closed subscheme `W ⊂ ℙ(K^ι)` is identified with its saturated homogeneous ideal `I = I(W) ⊂ K[Y_a]` whose Hilbert function `HF_I(j) = dim_K(R_j / I_j)` is eventually a positive constant `L = len(W)`. For every `j ≥ 0`, `h¹(ℙ(V), I_W(j)) = len(W) - HF_W(j)`, and `reg(W) = min {i ∈ ℕ : HF_W(i) = len(W)}`.
2. **Partial-differentiation apolarity action (`apolarAct`):** Defined directly via the exact monomial descending-factorial formula matching iterated partial differentiation `Y^α ∘ X^β = (∏_a (β_a)_{α_a}) X^{β - α}`, giving an exact algebraic pairing `R × S → S` with `I ⊆ Ann(F) ↔ ∀ h ∈ I, apolarAct h F = 0`.
3. **Intrinsic local Artinian Gorenstein `(1, m, 1)` classification (`IsLocalGorenstein1m1`):** Formulated coordinate-independently over every linear dehomogenizing form `y₀ ∈ R₁` with `y₀(v) = 1`: `A = R / (I + (y₀ - 1))` is a local ring (`IsLocalRing A`) of `K`-dimension `m + 2` with `1`-dimensional socle `((⊥ : m_A) ⊓ m_A)`, local Hilbert function `dim_K(m_A^t / m_A^{t+1}) = (1, m, 1)`, and `m_A³ = 0`.
4. **Pure commutative-algebra proof of Lemma 2.2:** Choosing a linear non-zerodivisor `y₀ ∈ R₁` on `R / I` via associated primes yields an injection `I(S)_j / I_j ↪ I(S)_N / I_N` for `N ≫ 0`, directly proving `len(W) - HF_W(j) ≥ k - HF_S(j) = max(0, k - j - 1)` without requiring sheaf cohomology.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
