# Every Anti-Blocking Convex Body Satisfies Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/STJXW.GXHGD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25766531  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25766530

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in $\mathbb{R}^d$ can be illuminated by at most $2^d$ directions, and that only parallelotopes need all $2^d$. We prove it, in every dimension, for all anti-blocking convex bodies. These are the convex bodies in the nonnegative orthant that contain with each point $x$ every point $y$ with $0\le y\le x$. They need not be polytopes. Scale such a body so that it lies in the unit cube and touches all its facets. If it is not the whole cube, then at most $2^d-2^{d-k}$ directions are needed, where $k$ is the least number of ones in a cube vertex outside the body, and this bound is sharp. We also reduce the illumination of anti-blocking bodies to a covering condition on sets of coordinates, and we determine when the cube vertices in the body alone fix the illumination number. The second subject is combinatorial cubes, that is, polytopes with the face lattice of a cube. They have $2^d$ vertices, and for them the conjecture is known. We prove that there are gaps below $2^d$: a combinatorial cube that needs more than $2^{d-1}$ directions needs exactly $2^{d-1}+2^j$ for some $j$ with $0\le j\le d-1$. All these values occur, and we classify the combinatorial cubes that attain them by means of directed graphs. Finally, under conditions on the normal vectors or on the fibers, we bound the illumination number of a convex body in terms of that of a projection, and we deduce the conjecture for the body, with its equality case, from the conjecture for bodies of lower dimension. It follows that if the conjecture fails for some polytope, then every such polytope of least dimension stays bounded when any one of its facet inequalities is deleted. The conjecture for all convex bodies remains open.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/tree/main/lean

The Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization in `lean/` proves all five main theorems of version 1 (`Theorems 1.1–1.5`, including `Table 1`), both corollaries (`Corollaries 4.4` and `5.3`), and `Lemmas 2.2` and `3.1` unconditionally across `16` compared declarations checked with Lean 4, `lake comparator` against `RegistryChallenge.lean`, and `nanoda` (`0.4.32`), with no custom axioms and no external results assumed (plus `7` supporting proved entries for `Lemmas 2.1`, `4.1–4.3`, `5.1–5.2`, and `6.1`). The illumination conjecture for all convex bodies remains open. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, proof guide, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_anti_blocking/

## Contents

- `paper/hadwiger_illumination_anti_blocking_v1.pdf`: the paper (v1, 20 pages).
- `paper/hadwiger_illumination_anti_blocking_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved for the new material. See [`LICENSE`](LICENSE). The gap-angle argument in `lean/CubeIllumination/Sec4Planar.lean` adapts [Following the Light](https://github.com/metavert-io/following-the-light) by Metavert LLC under the [MIT License](lean/third_party/MIT-Metavert.txt); see [`lean/NOTICE`](lean/NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 19:41:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (28 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 20:13:44 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 20:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
