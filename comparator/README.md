# Comparator Inputs for `Apolar071`

This folder contains the full 11-declaration minimal-mode comparator challenge (`Challenge.lean`,
covering all 11 numbered paper results in `v1.02`), its configuration (`comparator.json`), and a
flat-overlay `lakefile.toml` designed for sandboxed `lake comparator` execution (copy
`lean/Apolar071.lean`, `lean/Apolar071/`, `lean/lean-toolchain`, `lean/lake-manifest.json`, and
`comparator/*` into one flat directory, then run `lake comparator` against `comparator.json`).

The standalone Mathlib-only Palomar comparator configuration (`RegistryChallenge` vs
`RegistrySolution`, 3 headline pure-Mathlib theorems) lives directly in `lean/comparator.json`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
