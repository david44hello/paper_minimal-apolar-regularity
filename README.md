# Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the Bernardi–Oneto–Taufer (2024) Questions

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v2, 24 pages, 4 figures):** [`paper/minimal_apolar_regularity_v2.pdf`](paper/minimal_apolar_regularity_v2.pdf) · [`tex/minimal_apolar_regularity_v2.tex`](tex/minimal_apolar_regularity_v2.tex)
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.24923878 (v2: https://doi.org/10.5281/zenodo.25468332 ; v1.02: https://doi.org/10.5281/zenodo.24923879 )
**Hexagon Math:** https://hexagonmath.org/2612.00669 (`hexagon:2612.00669`)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_minimal-apolar-regularity/tree/main/timestamps)

## Summary

Answers Questions 1 and 2 of Bernardi, Oneto, and Taufer (*J. Math. Pures Appl.* 188 (2024), 446–469) and Problem 4 and the first question of Problem 6 in Gesmundo's AGATES *Geometry of Tensors* problem list (2023) in the negative. These results are verified in Lean.

## Lean 4 Verification & Palomar Registration

- **Full Lean 4 comparison (`v2.03`, 11 statements, unconditional):** [`lean/`](https://github.com/david44hello/paper_minimal-apolar-regularity/tree/v2.03/lean) — verified in Lean 4 using only Lean's three standard axioms (zero custom axioms), checked standalone with `lake comparator` using `nanoda` 0.4.32 across all 11 paper statements.
- **Palomar registration (`3` selected statements):** [PALOMAR-2026-12-10-000061 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000061&version=1) — covers Theorems 1.1, 1.2, and 1.3 (distinct from the full 11-statement comparison). Over an algebraically closed field of characteristic zero, the family in Theorem 1.1 gives distinct ideals for distinct parameter values; Theorem 1.2 concerns nonzero forms; for $k \ge 5$, Theorem 1.3 gives a length-$`4k`$ apolar scheme on four points with regularity at most three, without asserting minimality.

## Rights

- `paper/` and `tex/`: All rights reserved.
- `lean/` (tag `v2.03`): Apache License 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 02:11:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
