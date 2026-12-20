# Erdős's 1974 distance-product volume problem resolved: the ball is always the unique maximizer in d ≥ 2

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version (Focused Preprint):** v3 (December 20, 2026; Lean wording standardized, mathematics and Lean source unchanged from v2.50 / tag `v1.94`)  
**First Public Release:** v1.42 (November 19, 2026 ET / November 20, 2026, 05:03 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24378921](https://doi.org/10.5281/zenodo.24378921)  
**Preprint (Zenodo, v3):** [https://doi.org/10.5281/zenodo.25460964](https://doi.org/10.5281/zenodo.25460964)  
**Preprint (Zenodo, v2.50):** [https://doi.org/10.5281/zenodo.24794951](https://doi.org/10.5281/zenodo.24794951) · **arXiv:** [2612.02528](https://arxiv.org/abs/2612.02528)  
**Expanded Version (with further results):** [https://hexagonmath.org/2611.00701](https://hexagonmath.org/2611.00701) ([https://doi.org/10.5281/zenodo.24378911](https://doi.org/10.5281/zenodo.24378911))  
**Lean 4 Formalization (tag `v1.94`):** [https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean](https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean)  
**Palomar Registration (4 targets on `v1.94`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_erdos-1974-distance-product/tree/main/timestamps](https://github.com/david44hello/paper_erdos-1974-distance-product/tree/main/timestamps)

## Summary

We consider the set of all points of R^d whose distances to n given points have product at most one. Erdős (1974) asks how large its volume can be. We show that in every dimension d >= 3, and for every integer n >= 1, this volume is at most that of the unit ball, with equality if and only if all n given points coincide (settling a weighted generalization as well, and ruling out the two-point counterexample in dimension 3 reported by Erdős in 1976). Our second theorem gives a sharp stability estimate in dimension 3: if such a set falls short of the maximal volume by a small fraction D, it still contains a ball of radius at least 1 - D - o(D) as D -> 0, uniformly in the number, weights, and positions of the points, with sharp coefficient 1.

## Lean 4 Formalization

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-29-000144 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1) for the two volume proofs, the stability bound, and its sharpness.

- **Lean source (tag `v1.94`, unchanged on `main`):** [tree/v1.94/lean](https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean)
- **Scope details:** All 170 selected declarations on tag `v1.94` passed standalone `nanoda 0.4.32` and Lean. Theorem 1.1 uses six capacity and equilibrium facts or eight flux and geometric measure facts. Theorem 2.1 uses seven potential theory facts for both limits. Sharpness needs no such hypotheses. Five open unconditional formulations lie outside the comparison. The proof guide in [`lean/`](lean/) lists all inputs.

## Contents

- `paper/Goel_Erdos_1974_maximum_volume_v3.pdf` — Focused preprint (v3, 12 pages; mathematics unchanged from v2.50).
- `paper/tex/` — Complete LaTeX source (`Goel_Erdos_1974_maximum_volume_v3.tex`, `inradius.tex`, `proof_guide_release.tex`, and `figures/`).
- `lean/` — Lean 4 formalization with explicit mathematical hypotheses where indicated (byte-identical to tag `v1.94`). Its `README.md` explains what is proved, what it takes as given, and how to verify it.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (byte-identical to tag `v1.94`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (62 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 19:36:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
