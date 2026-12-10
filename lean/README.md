# Lean 4 Formalization (`Apolar071`)

Complete, 100% unconditional Lean `v4.35.0` formalization of *Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the Bernardi–Oneto–Taufer (2024) Questions* (`v1.02`, Dave Goel) — proving all **11/11** numbered results from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external bridges.

## Headline Palomar Targets (`lean/RegistryChallenge.lean`)

1. `Apolar071Registry.thm_1_1_main` (**Theorem 1.1**): Complete negative resolution of Bernardi–Oneto–Taufer Questions 1 and 2 (and AGATES Problems 4 & 6(1)) for all `d ≥ 3`: exact cactus rank `k(m + 2)`, exact collinear support `S` and local Artinian Gorenstein `(1, m, 1)` classification, universal regularity obstruction `reg(W) ≥ k - 1` (with the natural scheme `Z` having `reg(Z) = max(2, k - 1)`: regularity `2` at `k = 2` and attaining the lower bound `k - 1` for `k ≥ 3`), strict uniqueness at `(3, 2)`, and for `k ≥ d + 1` `dim_K(K_d) = (k - d)km` together with an injective function from the `K`-points of the syzygy vector space `K_d` to ideals of minimal apolar schemes (constructed explicitly in `Apolar071.Proofs.NaturalSchemeAndSharpness`).
2. `Apolar071Registry.thm_1_2_d2_sharpness` (**Theorem 1.2**): Exact degree sharpness at `d ∈ {1, 2}` (`reg(W) ≤ d - 1 < d`).
3. `Apolar071Registry.thm_1_3_m2_collapse` (**Theorem 1.3**): Block-rank necessity at `m = 2, d = 3` (`k ≥ 5`): existence of a `3`-regular length-`4k` apolar scheme supported on four collinear points `{p₁, p₂, p₃, p₄}` (constructed explicitly in `Apolar071.Proofs.NaturalSchemeAndSharpness`).

All supporting results (Lemmas 2.1, 2.2, 3.1, 3.2, 3.3, 3.4, 3.5 and Proposition 2.3) are proved unconditionally in `lean/Apolar071/`.

## Quick Verification

```bash
cd lean
bash scripts/check.sh          # full build + source scan + CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 3 headline theorems
bash scripts/kernel_replay.sh  # whole-library export replay across 6 checker invocations (leanchecker & leanchecker-paranoid share Lean's default kernel)
```

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guided tour, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the paper-to-Lean index, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for scope and definitional notes.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
