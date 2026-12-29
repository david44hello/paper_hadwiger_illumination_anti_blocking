# Every Anti-Blocking Convex Body Satisfies Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/STJXW.GXHGD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25766531  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25766530

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in $\mathbb{R}^d$ can be illuminated by at most $2^d$ directions, and that only parallelotopes need all $2^d$. We prove it, in every dimension, for all anti-blocking convex bodies. These are the convex bodies in the nonnegative orthant that contain with each point $x$ every point $y$ with $0\le y\le x$. They need not be polytopes. Scale such a body so that it lies in the unit cube and touches all its facets. If it is not the whole cube, then at most $2^d-2^{d-k}$ directions are needed, where $k$ is the least number of ones in a cube vertex outside the body, and this bound is sharp. We also reduce the illumination of anti-blocking bodies to a covering condition on sets of coordinates, and we determine when the cube vertices in the body alone fix the illumination number. The second subject is combinatorial cubes, that is, polytopes with the face lattice of a cube. They have $2^d$ vertices, and for them the conjecture is known. We prove that there are gaps below $2^d$: a combinatorial cube that needs more than $2^{d-1}$ directions needs exactly $2^{d-1}+2^j$ for some $j$ with $0\le j\le d-1$. All these values occur, and we classify the combinatorial cubes that attain them by means of directed graphs. Finally, under conditions on the normal vectors or on the fibers, we bound the illumination number of a convex body in terms of that of a projection, and we deduce the conjecture for the body, with its equality case, from the conjecture for bodies of lower dimension. It follows that if the conjecture fails for some polytope, then every such polytope of least dimension stays bounded when any one of its facet inequalities is deleted. The conjecture for all convex bodies remains open.

## Contents

- `paper/hadwiger_illumination_anti_blocking_v1.pdf`: the paper (v1, 20 pages).
- `paper/hadwiger_illumination_anti_blocking_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 19:41:02 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 19:41 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
