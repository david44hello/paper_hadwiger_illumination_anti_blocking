# Reading the Lean proofs

[Every Anti-Blocking Convex Body Satisfies Hadwiger's (1957) Illumination Conjecture](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/blob/v1/paper/hadwiger_illumination_anti_blocking_v1.pdf) · Dave Goel · Version 1

Start with [the statements](CubeIllumination/Paper/Statements.lean). A theorem with several parts can have several Lean declarations. The [claim map](CLAIM_MAP.tsv) gives one row per declaration. Its `paper_lines` column gives line numbers in the [published TeX](https://github.com/david44hello/paper_hadwiger_illumination_anti_blocking/blob/v1/paper/hadwiger_illumination_anti_blocking_v1.tex). The notes point to shared hypotheses. Line 313 ends the box bound and begins the shear statement.

All 23 entries are proved using only Lean's three standard axioms. The 16 selected in [comparator.json](comparator.json) cover Theorems 1.1–1.5, Table 1, both corollaries and Lemmas 2.2 and 3.1. The other seven entries are supporting lemmas. No proof assumes a result from the literature or a separate computation.

## From the statements to the paper

**Anti-blocking bodies.** [Theorem 1.2](CubeIllumination/Paper/Statements.lean#L84) starts with a normalized body. To get the title result, divide each coordinate by its maximum on the body. Compactness gives the maxima. Each is positive because the body has interior in the nonnegative orthant. This invertible scaling preserves downward closure. [Affine invariance](CubeIllumination/Basic.lean#L481) preserves the illumination number and the parallelotope condition.

If a binary corner is missing, one of least size is also minimal under inclusion. With that size `k`, the count is at most `2^d − 2^(d−k)`, strictly below `2^d`. Otherwise the normalized body is the cube and needs all `2^d` directions. Undoing the scaling gives precisely a coordinate box. [Every parallelotope](CubeIllumination/Basic.lean#L808) needs that many directions. This proves the equality case too. The scaling argument explains the consequence of the normalized statement in lines 225–228.

For example, take the present sets to be all subsets that omit at least one of 1 and 2. The two maximal members have singleton complements, both present. Part (4) therefore fixes the illumination number at the number of present corners for every normalized realization. The sign criterion in Lemma 3.1 uses finitely many possible sign sets but tests **every point** of the body.

**Combinatorial cubes.** [Theorem 1.1](CubeIllumination/Paper/Statements.lean#L44) gives the classification in both directions and realizes every loopless graph. For `d ≥ 2`, the [four counts](CubeIllumination/Defs.lean#L215) above half the cube bound all have form `2^(d−1) + 2^j`.

| Nontrivial part of the graph | Exponent j |
| --- | --- |
| None | d − 1 |
| Star with s leaves, 1 ≤ s ≤ d − 1 | d − 1 − s |
| Directed three-cycle, d ≥ 3 | d − 3 |
| Two disjoint edges, d ≥ 4 | d − 4 |

For every `0 ≤ j < d−1`, take a star with `d−1−j` leaves and leave the unused vertices isolated. This realizes every smaller exponent. The spectrum in lines 156–157 follows from the counts and realization. Neither this enumeration nor the scaling argument adds another Comparator target.

**Projections.** In [Theorem 1.3](CubeIllumination/Paper/Statements.lean#L130), one point of the kernel body must work for all restricted normals at a given boundary point. In Corollary 4.4(1) the sum is a convex body. The projection kills the first summand, so the projected second summand has full dimension. Part (2) includes the plane, where the list of directions to remove is empty.

In [Theorem 1.4](CubeIllumination/Paper/Statements.lean#L150), a two-dimensional polytope counts as its own two-face. The independent linear parts in part (2) admit a right inverse. The fiber formula subtracts the affine offset. Part (3) starts afresh with any convex base. Each width must be nonnegative and positive somewhere. Over a cube, `maxCornerInc` is the paper's `a_*(q)`, the greatest number of widths increasing along a **single** strictly inward vector at the corner. The final shear statement has its own hypotheses.

**Varying fibers.** [Theorem 1.5](CubeIllumination/Paper/Statements.lean#L252) permits collapsed fibers. In part (2) the choice of patch and admissible set can depend on the point. The saving uses one fixed set of coordinates across all fibers in which those coordinates have positive maxima. In part (3), if deleting one inequality makes a polytope unbounded, the [proof in Section 6](CubeIllumination/Sec6VaryingFibers.lean#L2030) uses coordinates in which the projection is the corresponding facet and the fibers are intervals beginning at zero. Part (1) then transfers the assertion from that facet. Minimality supplies the lower-dimensional assertion. The conclusion is a necessary condition for a counterexample.

## Equation references in the code

Version 1 numbers equations by section. Some Lean comments use the consecutive numbers in the first column. The numbers of theorem parts are unchanged.

| Earlier equation | Version 1 | Subject |
| --- | --- | --- |
| 1 | 1.1 | Cube normal form with opposite facets |
| 2 | 1.2 | Restricted normal cones |
| 3 | 1.3 | Product bound |
| 4 | 1.4 | Bound for a list of directions |
| 5 | 1.5 | Exact corner sum |
| 6 | 2.1 | Directed subset cover |
| 7 | 3.1 | Sign criterion |
| 8 | 4.1 | Non-opposing direction |
| 9 | 6.1 | Admissibility in a fiber |

The sufficient test in [Section 3](CubeIllumination/Sec3AntiBlocking.lean#L633) refers to the sign criterion (3.1), also where its comment says `(3)`.

## Where the arguments are proved

- [Definitions](CubeIllumination/Defs.lean) give the common vocabulary. [Basic facts](CubeIllumination/Basic.lean) include finite illuminating covers, the minimum, the normal-cone test, affine invariance and cube illumination.
- [Section 2, geometry](CubeIllumination/Sec2Polytope.lean) proves the matching and common-vertex arguments inside the proof of Lemma 2.1. Its public entry states the resulting dichotomy. [Section 2, graphs](CubeIllumination/Sec2Digraph.lean) proves the covering bounds, classification and realization.
- [Section 3](CubeIllumination/Sec3AntiBlocking.lean) proves the polar and sign criteria, corner bounds, sharpness and complement test.
- [Section 4](CubeIllumination/Sec4Lifting.lean) proves the tilt and rigidity results, including the segment construction inside Lemma 4.2, the orthant bound and the three applications. The [planar case](CubeIllumination/Sec4Planar.lean) adapts the gap-angle argument from [Following the Light](https://github.com/metavert-io/following-the-light) by Metavert LLC. See [NOTICE](NOTICE) and the [MIT License](third_party/MIT-Metavert.txt).
- [Section 5, fans](CubeIllumination/Sec5ZonotopeAndFan.lean) contains the zonotope construction, projection results and shear. The Lemma 5.1 entry writes each generator as a difference of two points on an edge. The construction chooses endpoints. [Section 5, boxes](CubeIllumination/Sec5Boxes.lean) includes the corner formula, iterated interval bundles and the examples over the unit interval. Width `q` gives a triangle needing three directions. Width `1` gives a square needing four.
- [Section 6](CubeIllumination/Sec6VaryingFibers.lean) proves the varying-list lift, box rigidity, sharp missing-corner bound and facet-deletion result.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## What the checks establish

The [verification commands](README.md#how-to-verify) use Lean and Mathlib `v4.37.1`. Mathlib is the sole direct Lake dependency.

1. [The check script](scripts/check.sh) checks the frozen hashes, scans sources, builds the library and solution, and audits the axiom dependencies of all mapped declarations. [PrintAxioms.lean](PrintAxioms.lean) prints the types and dependencies.
2. [The challenge](RegistryChallenge.lean) repeats the definitions and leaves 16 proof bodies open for comparison. [The solution](RegistrySolution.lean) imports the proved statements. Comparator checks their agreement as Lean declarations. Matching them to the written paper requires reading the statements and definitions.
3. The comparator configuration enables nanoda, which checks exported proof terms independently. The full library export also passed standalone checks with nanoda 0.4.31 and 0.4.32.
