# Erdős's 1974 distance-product volume problem resolved: the ball is always the unique maximizer in d ≥ 2

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v5  
**Permanent record:** https://mathpreprints.org/JBPEZ.ISRJV  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24378921](https://doi.org/10.5281/zenodo.24378921)  
**Preprint (Zenodo, v5):** [https://doi.org/10.5281/zenodo.25549381](https://doi.org/10.5281/zenodo.25549381)  
**Preprint (Zenodo, v4):** [https://doi.org/10.5281/zenodo.25533772](https://doi.org/10.5281/zenodo.25533772)  
**Preprint (Zenodo, v3):** [https://doi.org/10.5281/zenodo.25460964](https://doi.org/10.5281/zenodo.25460964)  
**Preprint (Zenodo, v2.50):** [https://doi.org/10.5281/zenodo.24794951](https://doi.org/10.5281/zenodo.24794951) · **arXiv:** [2612.02528](https://arxiv.org/abs/2612.02528)  
**Expanded version (with further results), v4:** [https://hexagonmath.org/2611.00701](https://hexagonmath.org/2611.00701) · [https://mathpreprints.org/CKMQB.DHLCR](https://mathpreprints.org/CKMQB.DHLCR) · [https://doi.org/10.5281/zenodo.25549694](https://doi.org/10.5281/zenodo.25549694)  
**Lean 4 Formalization (tag `v1.94`):** [https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean](https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean)  
**Palomar Registration (4 targets on `v1.94`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_erdos-1974-distance-product/tree/main/timestamps](https://github.com/david44hello/paper_erdos-1974-distance-product/tree/main/timestamps)

## Summary

We consider the set of all points of R^d whose distances to n given points have product at most one. Erdős (1974) asks how large its volume can be. We show that in every dimension d >= 3, and for every integer n >= 1, this volume is at most that of the unit ball, with equality if and only if all n given points coincide (settling a weighted generalization as well, and ruling out the two-point counterexample in dimension 3 reported by Erdős in 1976). Our second theorem gives a sharp stability estimate in dimension 3: if such a set falls short of the maximal volume by a small fraction D, it still contains a ball of radius at least 1 - D - o(D) as D -> 0, uniformly in the number, weights, and positions of the points, with sharp coefficient 1.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000144` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1 registers 4 selected statements, for the two proofs of Theorem 1.1, the upper bound in Theorem 2.1, and its sharpness, on tag https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean ). 123 of 170 checked statements are proved unconditionally (including the sharpness in Theorem 2.1, and single proof steps stated from earlier steps), and 47 (including Theorem 1.1 and the upper bound in Theorem 2.1) are proved from cited facts (among them, for the first proof of Theorem 1.1 eight facts on flux, level surfaces, and isoperimetry, for its second proof six and for Theorem 2.1 seven facts on capacity and equilibrium measures, and for three statements on two marks Pólya's planar theorem, all with sources in the proof guide) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Of these 47 statements, one takes the upper bound in Theorem 2.1 as its input.

## Contents

- `paper/Goel_Erdos_1974_maximum_volume_v5.pdf` — Focused preprint (v5, 12 pages).
- `paper/tex/` — Complete LaTeX source (`Goel_Erdos_1974_maximum_volume_v5.tex`, `inradius.tex`, `proof_guide_release.tex`, and `figures/`).
- `paper/expanded/` — Expanded version (v4, 20 pages): `Goel_Erdos_1974_volume_expanded_v4.pdf` and its LaTeX source `Goel_Erdos_1974_volume_expanded_v4.tex`. The Lean statements cover its Sections 1 and 2, not Sections 3 and 4.
- `lean/` — Lean 4 formalization with explicit mathematical hypotheses where indicated (byte-identical to tag `v1.94`). Its `README.md` explains what is proved, what it takes as given, and how to verify it.
- `comparator/` — Independent Lean challenge statements and comparator configuration checking `lean/` (byte-identical to tag `v1.94`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v3/SHA256SUMS.txt) (62 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 19:36:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:09:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:28:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:10:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
