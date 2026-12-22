# Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the Bernardi–Oneto–Taufer (2024) Questions

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v3
**Permanent record:** https://mathpreprints.org/CHKGA.SGWCJ
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25531200
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.24923878
**Hexagon preprint:** https://hexagonmath.org/2612.00669
**Timestamp proofs:** https://github.com/david44hello/paper_minimal-apolar-regularity/tree/main/timestamps

[Read the v3 paper](paper/minimal_apolar_regularity_v3.pdf) · [v3 LaTeX source](tex/minimal_apolar_regularity_v3.tex)

## Abstract

Two central questions in apolarity theory and symmetric tensor decomposition — posed by Bernardi, Oneto, and Taufer (*J. Math. Pures Appl.*, 2024) and featured in Gesmundo's AGATES *Geometry of Tensors* problem list (2023) — ask whether every 0-dimensional scheme realizing the cactus rank of a homogeneous polynomial of degree d must be d-regular, or at least satisfy a uniform regularity upper bound depending only on d and independent of the number of variables. We answer both questions in the negative, simultaneously settling Problem 4 and the first question of Problem 6 in the AGATES problem list. In fact, in every degree d >= 3, minimal apolar schemes have unbounded regularity as the number of variables grows, and explicit forms admit no d-regular minimal apolar scheme at all, ruling out any degree-only truncation cutoff for symbolic cactus-decomposition algorithms. Explicitly, we construct a family of degree-d forms whose exact cactus rank we determine and whose every minimal apolar scheme is supported on a prescribed set of collinear points with local Artinian Gorenstein components of socle degree 2. We contrast strict uniqueness in the smallest two-point cubic case with an explicit positive-dimensional affine moduli family once the number of collinear points exceeds d. Finally, we prove exact sharpness in degree — every minimal apolar scheme of a nonzero linear or quadratic form is (d-1)-regular — and show that in degree 3 our construction genuinely requires quadratic summands of rank at least 3, since for k >= 5, rank-2 summands admit a 3-regular apolar scheme on four collinear points. All proofs are elementary, self-contained, and computer-free.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_minimal-apolar-regularity/tree/v2.03/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-10-000061` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000061&version=1 registers 3 selected statements, Theorems 1.1, 1.2, and 1.3, on tag https://github.com/david44hello/paper_minimal-apolar-regularity/tree/v2.03/lean ). All 11 checked statements (covering Theorems 1.1, 1.2, and 1.3 and supporting results, where over an algebraically closed field of characteristic zero the family in Theorem 1.1 gives distinct ideals for distinct parameter values, Theorem 1.2 concerns nonzero forms, and for k >= 5 Theorem 1.3 gives a length-4k apolar scheme on four points with regularity at most three without asserting minimality) are proved using only Lean's three standard axioms. Theorems 1.1, 1.2, and 1.3 are proved unconditionally. Some supporting results have hypotheses of their own, and Lean proves these where Theorem 1.1 uses them. The consequences for the first question of Problem 6 in the AGATES problem list and for algorithms are drawn in the paper and are not formalized in Lean.

## License

- **Manuscript and LaTeX source (`paper/`, `tex/`):** All rights reserved.
- **Lean 4 formalization (`lean/` on tag `v2.03`):** Licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:11:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:44:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
