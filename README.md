# Erdős's 1974 distance-product volume problem resolved: the ball is always the unique maximizer in d ≥ 2

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v7` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/JBPEZ.ISRJV  
**Preprint (Zenodo, v7):** https://doi.org/10.5281/zenodo.25610588  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24378921  
**Hexagon Math:** https://hexagonmath.org/2611.00700

## Abstract

We consider the set of all points of $\mathbb{R}^d$ whose distances to $n$ given points have product at most one. Erdős (1974) asks how large its volume can be. We show that in every dimension $d \ge 3$, and for every integer $n \ge 1$, this volume is at most that of the unit ball. Equality holds only and exactly when all $n$ given points coincide. This completely answers Erdős's question; in the plane, the same statement is Pólya's theorem of 1928. In fact we settle a more general problem, with weighted points. Our theorem also shows that the two-point counterexample in dimension three, reported by Erdős in 1976 and repeated in 2018 and 2026, cannot exist. Our second theorem is a stability estimate in dimension three: if such a set falls short of the maximal volume by a small fraction $D$, it still contains a ball of radius at least $1 - D - o(D)$ as $D$ tends to zero, uniformly in the number, weights and positions of the points. The coefficient one is sharp.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-11-29-000144 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1 registers 4 selected statements, for the two proofs of Theorem 1.1, the upper bound in Theorem 2.1, and its sharpness, on tag https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v1.94/lean ). 123 of 170 checked statements are proved unconditionally (including the sharpness in Theorem 2.1, and single proof steps stated from earlier steps), and 47 (including Theorem 1.1 and the upper bound in Theorem 2.1) are proved from cited facts (among them, for the first proof of Theorem 1.1 eight facts on flux, level surfaces, and isoperimetry, for its second proof six and for Theorem 2.1 seven facts on capacity and equilibrium measures, and for three statements on two marks Pólya's planar theorem, all with sources in the proof guide) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Of these 47 statements, one takes the upper bound in Theorem 2.1 as its input.

Theorem numbers as in version 7 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_erdos-1974-distance-product/

## Contents

- `paper/Goel_Erdos_1974_maximum_volume_v7.pdf`: the paper (v7, 13 pages).
- `paper/Goel_Erdos_1974_maximum_volume_v7.tex`: its LaTeX source.
- `paper/figures/before_after.pdf, paper/figures/inscribed_ball_width.pdf, paper/figures/deficit_ratio.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `paper/expanded/Goel_Erdos_1974_volume_expanded_v4.pdf`, `paper/expanded/Goel_Erdos_1974_volume_expanded_v4.tex`: our paper *Expanded Version of "Erdős's 1974 distance-product volume problem resolved: the ball is always the unique maximizer in d ≥ 2"* (v4), https://mathpreprints.org/CKMQB.DHLCR, https://doi.org/10.5281/zenodo.24378911, https://hexagonmath.org/2611.00701.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v3/SHA256SUMS.txt) (62 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 19:36:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980976** (`2026-12-20 20:06:08 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:09:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:28:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:30:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)
- **`v7`** — [`timestamps/v7/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v7/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/v7/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 19:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981467** (`2026-12-24 20:08:08 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_erdos-1974-distance-product/blob/main/timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:10:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
