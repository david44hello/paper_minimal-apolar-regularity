# What to Read (`Apolar071`)

A concise reader's map of the complete, 100% unconditional Lean 4 formalization of *Minimal Apolar Schemes Have Unbounded Regularity: Negative Answers to the Bernardi–Oneto–Taufer (2024) Questions* (`v1.02`).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 3-theorem challenge (pure term-mode, zero library imports, `3` open `sorry` placeholders: Theorems 1.1, 1.2, 1.3) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved standalone solution matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Quick public `#check` and `#print axioms` verification for the 3 headline theorems |
| [`Apolar071/Paper/Statements.lean`](Apolar071/Paper/Statements.lean) | All 11 numbered paper results (`0` `sorry`, zero external bridges) |
| [`../comparator/Challenge.lean`](../comparator/Challenge.lean) | Full 11-declaration minimal-mode comparator challenge |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and verified background DOIs/arXiv IDs |

## 2. Core Definitions (`Apolar071/Defs/`)

- [`Apolar071/Defs/Apolarity.lean`](Apolar071/Defs/Apolarity.lean): Partial-differentiation apolarity action `apolarAct`, apolarity predicate `IsApolar`, homogeneous and saturated ideals (`IsHomogeneousIdeal`, `IsSaturated`), Hilbert function `hilbertFn`, nonempty `0`-dimensional projective schemes `IsZeroDimScheme`, length `schemeLen`, cohomology `h1IdealSheaf`, regularity `schemeReg`, cactus rank `cactusRank`, minimal apolar schemes `IsMinimalApolar`, projective support `InSupport`, local components `IsLocalSchemeAt`, local Artinian Gorenstein `(1, m, 1)` classification `IsLocalGorenstein1m1`, and essential linear space `essentialSpace`.
- [`Apolar071/Defs/Counterexample.lean`](Apolar071/Defs/Counterexample.lean): Variable index `VarIdx k m`, pairwise non-proportional linear forms `PairwiseNonProp`, counterexample family `formF`, natural scheme ideals `naturalIdealZr` and `naturalIdealZ`, syzygy vector space `syzygySpace`, `U`-projection `projU`, Hessian pencil matrix `hessianUMatrix`, and cubic decomposition invariants `CubicDecomp`, `decompOmega`, `decompDbig`, `privateAnn`, and `decompUbig`.

## 3. Proof Architecture (`Apolar071/Proofs/`)

- [`Apolar071/Proofs/CoreAlgebraicLemmas.lean`](Apolar071/Proofs/CoreAlgebraicLemmas.lean) → Lemma 3.2(1)–(2): symmetric submatrix rank bound and local-ring unit-invariance of `ker(B_λ|_m)`.
- [`Apolar071/Proofs/NaturalSchemeAndSharpness.lean`](Apolar071/Proofs/NaturalSchemeAndSharpness.lean) → Lemma 2.1 (`lem_2_1_natural_Z`), Theorem 1.2 (`thm_1_2_d2_sharpness`), Theorem 1.3 (`thm_1_3_m2_collapse`), and the injective parametrization by the points of the `(k - d)km`-dimensional syzygy space for Theorem 1.1(5).
- [`Apolar071/Proofs/ArtinianDualityAndReduction.lean`](Apolar071/Proofs/ArtinianDualityAndReduction.lean) → Apolarity calculus, linear non-zerodivisor existence via associated primes, exact degree-`≤ 3` Artinian duality, Lemma 2.2 (`lem_2_2_subscheme`), and Proposition 2.3 (`prop_2_3_reduction`).
- [`Apolar071/Proofs/LocalRingAndPrimaryDecomp.lean`](Apolar071/Proofs/LocalRingAndPrimaryDecomp.lean) → Local-ring and socle properties of local `0`-dimensional schemes, Artinian primary decomposition, and construction of `CubicDecomp` for any apolar scheme of `F_{k,m}^{(3)}`.
- [`Apolar071/Proofs/CubicLemmas.lean`](Apolar071/Proofs/CubicLemmas.lean) → Core proofs of Lemmas 3.1, 3.2(3), 3.3, 3.4, and 3.5: global surplus-overlap ceiling, socle rank bounds, private-annihilator off-line bound, curvilinear-safe `S_0`-collapse, and unit-automorphism pigeonhole on-line bounds.
- [`Apolar071/Proofs/CubicCoreAndMain.lean`](Apolar071/Proofs/CubicCoreAndMain.lean) → Public lemma exports (`lem_3_1_budget`–`lem_3_5_online`) and full proof of Theorem 1.1 (`thm_1_1_main`): support-forcing, exact cactus rank, off-line elimination, block diagonalization and local `(1, m, 1)` classification, strict uniqueness at `(3, 2)`, Proposition 2.3 transfer to `d ≥ 4`, and syzygy-space parametrization wiring.

## 4. Zero External Bridges

Every result in the paper — all 11 numbered theorems, propositions, and lemmas — is proved 100% unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib `v4.35.0`, with zero custom axioms and zero external literature hypotheses. See [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for definitional notes.

## 5. How This Release Was Checked

- **Cold build & axiom audit:** `bash scripts/check.sh` on Lean `v4.35.0` (`2,096` jobs, `9m49s`, `2.62 GB` peak RSS, `0` errors, `0` warnings, `AUDIT.md` exact match); `lake env lean PrintAxioms.lean` confirms all 3 headline Palomar theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and a 14-declaration axiom probe (`11` `Apolar071.*` + `3` `Apolar071Registry.*`) reports `14/14` standard-only with `0` errors.
- **Whole-library kernel replay (`7/7` checker invocations):** `scripts/kernel_replay.sh` (`26,571` exported records, `314/314` safe names, `0` unsafe/partial skipped, export SHA-256 `302071e9...`) accepted by `leanchecker --from-export` and `leanchecker-paranoid --from-export` (both invoking Lean's default kernel), `lean4lean --import` (`26,568`), toolchain `nanoda` (`27,871`), `con-leche --verified` (`26,571`), `con-ron --verified` (`26,571`), plus standalone `nanoda 0.4.32` (`27,871` declarations, `0` errors).
- **Sandboxed `lake comparator` (`7/7`):** Both the 3-theorem standalone pair (`RegistryChallenge` vs `RegistrySolution`, `lean/comparator.json`) and the full 11-declaration pair (`comparator/Challenge.lean` vs `Apolar071`, `comparator/comparator.json`) passed in standard mode, external `nanoda 0.4.32` mode, and `--paranoid` mode (all 6 kernels), alongside a mutated-definition negative control on `formF` rejected with exit `1`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
