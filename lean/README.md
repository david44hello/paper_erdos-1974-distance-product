<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-11-29-000144](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000144&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered November 29, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_erdos-1974-distance-product/
<!-- LIVE-LINKS-END -->

# Erdős’s 1974 distance-product volume problem

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_erdos-1974-distance-product).

## How to verify

Install Git, Python 3 and elan, the Lean toolchain manager. From the `lean/` directory of a Git checkout, run:

```sh
./scripts/check.sh
```

This checks the real-limsup control, builds the proof and regenerates the audit. The final line reads `5 OPEN, 130 PROVED, 46 PROVED GIVEN`. These counts include supporting lemmas. One Lean process used about 7.5 GB of memory with Mathlib already cached.

The volume and stability bounds use named analytic facts about capacity, equilibrium measures or level surfaces. The sharpness lower bound is proved with no named facts, at every positive threshold. For the statements, assumptions and open claims, see [What to read](WHAT_TO_READ.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
