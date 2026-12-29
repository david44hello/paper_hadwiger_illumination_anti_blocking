<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of all 16 compared theorems. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_anti_blocking/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Every Anti-Blocking Convex Body Satisfies Hadwiger's (1957) Illumination Conjecture

Dave Goel

[Paper, version 1](https://doi.org/10.5281/zenodo.25766531) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking).

## What the proofs cover

All five main theorems, Table 1 and both corollaries are proved. The conjecture for **all** convex bodies remains open.

Comparator matched 16 proved declarations against their stated Lean types. All 16 are unconditional, with zero conditional results, zero cited or custom axioms and no assumed computer checks. The assumptions in each theorem describe the objects it applies to.

- **Theorem 1.1 and Table 1** (`thm_1_1`) classify combinatorial cubes with illumination number above `2^(d−1)` for `d ≥ 2`. The four graph families give the exact counts. Realization of every loopless graph gives all the values in the table.
- **Theorem 1.2** (`thm_1_2`) proves all four parts for normalized anti-blocking bodies in positive dimension. A missing corner gives a strict, sharp saving. The [guide](WHAT_TO_READ.md) explains how scaling gives the result in the title.
- **Theorem 1.3** (`thm_1_3`) gives the product bound and transfers the conjecture, including equality, when the restricted normals satisfy (1.2).
- **Theorem 1.4** (`thm_1_4_1`, `thm_1_4_2`, `thm_1_4_3`, `thm_1_4_3_shear`) treats vertex projections, binary coordinates, affine widths and the shear to a box. The corner formula allows zero widths at corners. The shear uses a full-dimensional parallelotope fiber and the hypotheses on the polytope and projection.
- **Theorem 1.5** (`thm_1_5_1`, `thm_1_5_2`, `thm_1_5_3`) gives bounds for varying anti-blocking fibers, including a sharp saving for a common missing corner. Any polytope counterexample of least dimension must stay bounded after deletion of any one facet inequality.
- **Corollaries 4.4 and 5.3** (`cor_4_4_1`, `cor_4_4_2`, `cor_4_4_3`, `cor_5_3`) apply the bounds to sums, non-opposing directions, zonotopes and iterated interval bundles.
- **Lemmas 2.2 and 3.1** (`lem_2_2`, `lem_3_1`) give the exact directed subset and sign covering criteria.

The [statements](CubeIllumination/Paper/Statements.lean) also include proved entries for Lemmas 2.1, 4.1–4.3, 5.1–5.2 and 6.1. The [axiom probe](PrintAxioms.lean) covers all 23 entries. The guide distinguishes the seven supporting entries from the 16 comparisons and identifies steps inside the proofs.

## How to verify

Install Lean 4 with [elan](https://github.com/leanprover/elan) and make sure Python 3, Bash and `sha256sum` are available. The project pins Lean and Mathlib to `v4.37.1`. From this `lean/` directory run

```sh
lake exe cache get
scripts/check.sh
lake env lean PrintAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

The check script should end with `PASS Build, source scan and mapped declaration audit.` The probe prints the 23 types and their axiom dependencies. Comparator should finish with `Your solution is okay!`

## Rights and credit

Copyright (C) Dave Goel 2026–now. All rights reserved for the new material. See [LICENSE](../LICENSE).

The gap-angle argument in [the planar proof](CubeIllumination/Sec4Planar.lean) adapts [Following the Light](https://github.com/metavert-io/following-the-light) by Metavert LLC, Copyright (c) 2026 Metavert LLC. See [NOTICE](NOTICE) and the [MIT License](third_party/MIT-Metavert.txt).
