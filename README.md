# Minimal Apolar Schemes Have Unbounded Regularity — Lean 4 Formalization

Author: Dave Goel
ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

Complete, 100% unconditional Lean `v4.35.0` formalization of *Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the Bernardi–Oneto–Taufer (2024) Questions* (`v1.02`, Zenodo Concept DOI `10.5281/zenodo.24923878`, `v1.02` DOI `10.5281/zenodo.24923879`, Hexagon `2612.00669`).

## Headline Palomar Targets (`lean/RegistryChallenge.lean`)

Three standalone, pure-Mathlib research theorems verified from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero custom axioms and zero external bridges:

1. `Apolar071Registry.thm_1_1_main` (**Theorem 1.1**): Complete negative resolution of Bernardi–Oneto–Taufer Questions 1 and 2 (and AGATES Problem 4 and Problem 6, first question) for every degree `d ≥ 3`: for `k ≥ 2` and `m > k³ + 11k² + 12k`, `cr(F_{k,m}^{(d)}) = k(m + 2)`, every minimal apolar scheme has exact collinear support `S = {p₁, …, p_k}` with local Artinian Gorenstein `(1, m, 1)` components of length `m + 2`, universal regularity obstruction `h¹(I_W(j)) ≥ max(0, k - j - 1)` and `reg(W) ≥ k - 1` (the natural scheme `Z` has `reg(Z) = max(2, k - 1)` — namely regularity `2` at `k = 2`, where the lower bound `k - 1` is `1`, and attaining the lower bound `k - 1` for all `k ≥ 3`, failing `d`-regularity whenever `k ≥ d + 2`), strict uniqueness `W = Z` at `(3, 2)`, and for every `k ≥ d + 1` `dim_K(K_d) = (k - d)km` together with an injective function from the `K`-points of the syzygy vector space `K_d` to ideals of minimal apolar schemes (constructed explicitly in `Apolar071.Proofs.NaturalSchemeAndSharpness`).
2. `Apolar071Registry.thm_1_2_d2_sharpness` (**Theorem 1.2**): Exact degree sharpness at `d ∈ {1, 2}`: every minimal apolar scheme of a nonzero linear or quadratic form satisfies `reg(W) ≤ d - 1 < d`.
3. `Apolar071Registry.thm_1_3_m2_collapse` (**Theorem 1.3**): Block-rank necessity at `m = 2, d = 3` (`k ≥ 5`): existence of a `3`-regular length-`4k` apolar scheme of `F_{k,2}^{(3)}` supported exclusively on four collinear points `{p₁, p₂, p₃, p₄}` (constructed explicitly in `Apolar071.Proofs.NaturalSchemeAndSharpness`).

All supporting lemmas and propositions of the paper — Lemmas 2.1, 2.2, 3.1, 3.2, 3.3, 3.4, 3.5 and Proposition 2.3 (`11/11` numbered paper results) — are proved unconditionally in `lean/Apolar071/`.

## Quick Start

```bash
cd lean
bash scripts/check.sh          # full build, source scan, and CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 3 headline theorems
```

See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
