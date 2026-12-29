-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Hom.Basic

/-!
# Core Definitions for Illumination of Combinatorial Cubes, Anti-Blocking Bodies, and Projected Convex Bodies

All definitions referenced in the main theorem statements of the paper live in this single file:
- Convex bodies (`IsConvexBody`), ray illumination (`Illuminates`, `IlluminatesSet`, `minLights`,
  `illuminationNumber`), outward normal cones (`normalCone`), unit cubes (`unitCube`),
  parallelotopes (`IsParallelotope`), the ordinary Hadwiger assertion (`OrdinaryHadwiger`),
  and antipodal pairs (`AreAntipodal`).
- Polytopes (`IsPolytope`), exposed faces (`IsExposedFace`), affine dimension (`affineDim`),
  facets (`IsFacet`), edges (`IsEdge`), 2-faces (`IsTwoFace`), triangular 2-faces
  (`IsTriangularTwoFace`, `HasNoTriangularTwoFaces`), central symmetry (`IsCentrallySymmetric`),
  and non-parallelogram quadrilaterals (`IsNonParallelogramQuad`).
- Combinatorial `d`-cubes (`IsCombinatorialCube`), affine normal form (`cubeNormalBody`,
  `HasCubeNormalForm`), directed-graph adjacency and subset covering (`arrowOf`, `adjOf`,
  `dirSubsetCovers`, `minDirSubsetCover`), and the four Table 1 families (`Table1Family`,
  `MatchesTable1`, `table1Count`).
- Anti-blocking convex bodies (`IsAntiBlocking`, `IsNormalizedAntiBlocking`), binary corner
  families (`indicatorVec`, `presentCorners`, `minMissingCorners`, `maxMembers`),
  polar set and polar gauge (`polarSet`, `polarGauge`), and coordinate masking (`zeroOut`,
  `keepOnly`, `posSupport`).
- Subspace-normal product-cover lifting (`SubspaceNormalLift`), non-opposing directions
  (`NonOpposingDir`), zonotopes (`zonotopeFrom`), and pairwise nonparallel families
  (`PairwiseNonparallel`).
- Vertex-preserving projections (`fiberInKer`, `normalFan`, `vertexNormalCones`),
  affine-width boxes (`affineWidthBox`, `incCount`, `maxCornerInc`), and iterated
  affine-interval bundles (`IteratedAffineBundle`).
- Varying anti-blocking fibers (`HasAntiBlockingFibers`, `fiber`, `IsAdmissibleSign`),
  and irredundant facet representations (`IsIrredundantFacetRep`, `deleteFacet`).
-/

open Set Finset
open scoped BigOperators Classical

@[expose] public section

namespace CubeIllumination

universe u

section CoreGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact convex body in a real normed space `E`: compact, convex, with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A nonzero vector `v` illuminates (serves) a point `x` in `K` if `x + ε • v ∈ interior K`
for some `ε > 0`. Every nonzero vector illuminates every interior point of `K`. -/
def Illuminates (K : Set E) (v x : E) : Prop :=
  v ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ interior K

/-- A finite set of directions `D` illuminates every point of `X` in `K`. -/
def IlluminatesSet (K : Set E) (D : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ v ∈ D, Illuminates K v x

/-- Minimum number of nonzero directions illuminating all points of `X` in `K`. -/
noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset E, D.card ≤ n ∧ IlluminatesSet K D X}

/-- The illumination number `I(K)` of a convex body `K`: least cardinality of a finite set
of nonzero directions illuminating `frontier K`. -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

/-- The closed convex cone `N_K(x)` of outward supporting linear functionals at `x ∈ K`,
including the zero functional. -/
def normalCone (K : Set E) (x : E) : Set (E →ₗ[ℝ] ℝ) :=
  {ℓ | ∀ y ∈ K, ℓ y ≤ ℓ x}

/-- Two points `x, y ∈ K` are antipodal if some linear functional attains its minimum on `K`
at `x` and its strictly larger maximum on `K` at `y`. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ x < ℓ y ∧ ∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y

/-- Two distinct points `x, y` are compatible in `K` if a single direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ v : E, Illuminates K v x ∧ Illuminates K v y

/-- The standard unit cube `[0, 1]^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A full-dimensional parallelotope in a finite-dimensional real normed space `E`:
an invertible affine image of `[0, 1]^d` where `d = dim E`. -/
def IsParallelotope [FiniteDimensional ℝ E] (K : Set E) : Prop :=
  ∃ e : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵃ[ℝ] E,
    e '' unitCube (Module.finrank ℝ E) = K

/-- The ordinary Hadwiger assertion for a compact convex body `K` in `E` (`d = dim E`):
`I(K) ≤ 2^d`, with equality if and only if `K` is a parallelotope. -/
def OrdinaryHadwiger [FiniteDimensional ℝ E] (K : Set E) : Prop :=
  illuminationNumber K ≤ 2 ^ Module.finrank ℝ E ∧
    (illuminationNumber K = 2 ^ Module.finrank ℝ E ↔ IsParallelotope K)

/-- A real polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- Affine dimension of a set `K ⊆ E`: the `ℝ`-dimension of `vectorSpan ℝ K`. -/
noncomputable def affineDim (K : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ K)

/-- An exposed face of `K` (including `∅` via `φ = 1` and `K` via `φ = 0`).
For a polytope, every face is an exposed face. -/
def IsExposedFace (K F : Set E) : Prop :=
  F ⊆ K ∧ ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ F = {x ∈ K | φ x = 0}

/-- A nonempty exposed face of `K` of affine dimension `j`. -/
def IsFaceOfDim (K F : Set E) (j : ℕ) : Prop :=
  IsExposedFace K F ∧ F.Nonempty ∧ affineDim F = j

/-- A facet of `K`: a proper nonempty exposed face of codimension `1`. -/
def IsFacet (K F : Set E) : Prop :=
  IsExposedFace K F ∧ F.Nonempty ∧ F ≠ K ∧ affineDim F + 1 = affineDim K

/-- An edge of `K`: a 1-dimensional exposed face. -/
def IsEdge (K e : Set E) : Prop :=
  IsFaceOfDim K e 1

/-- A 2-face of `K`: a 2-dimensional exposed face. -/
def IsTwoFace (K F : Set E) : Prop :=
  IsFaceOfDim K F 2

/-- A triangular 2-face of `K`: a 2-face with exactly 3 extreme points. -/
def IsTriangularTwoFace (K F : Set E) : Prop :=
  IsTwoFace K F ∧ (F.extremePoints ℝ).ncard = 3

/-- A polytope has no triangular 2-faces. -/
def HasNoTriangularTwoFaces (K : Set E) : Prop :=
  ∀ F, ¬ IsTriangularTwoFace K F

/-- A set `F ⊆ E` is centrally symmetric around some center `c ∈ E`. -/
def IsCentrallySymmetric (F : Set E) : Prop :=
  ∃ c : E, ∀ x : E, x ∈ F ↔ (2 : ℝ) • c - x ∈ F

/-- A non-parallelogram convex quadrilateral in `ℝ²`. -/
def IsNonParallelogramQuad (Q : Set (Fin 2 → ℝ)) : Prop :=
  IsPolytope Q ∧ IsConvexBody Q ∧ (Q.extremePoints ℝ).ncard = 4 ∧ ¬ IsParallelotope Q

end CoreGeometry

section CombinatorialCubes

/-- A real combinatorial `d`-cube: a full-dimensional `d`-polytope in `ℝ^d` whose face lattice
is order-isomorphic to that of `[0, 1]^d`. -/
def IsCombinatorialCube {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  IsPolytope P ∧ IsConvexBody P ∧
    Nonempty ({F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F})

/-- The polyhedron defined by the nonnegative normal form `(1)`:
`x_i ≥ 0` and `x_i + ∑_{j ≠ i} c_{ij} x_j ≤ 1` for all `i : Fin d`. -/
def cubeNormalBody {d : ℕ} (c : Fin d → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i + ∑ j ∈ Finset.univ.erase i, c i j * x j ≤ 1)}

/-- The lower facet `{x ∈ P | x_i = 0}` of `cubeNormalBody c`. -/
def cubeLowerFacet {d : ℕ} (c : Fin d → Fin d → ℝ) (i : Fin d) : Set (Fin d → ℝ) :=
  {x ∈ cubeNormalBody c | x i = 0}

/-- The upper facet `{x ∈ P | x_i + ∑_{j ≠ i} c_{ij} x_j = 1}` of `cubeNormalBody c`. -/
def cubeUpperFacet {d : ℕ} (c : Fin d → Fin d → ℝ) (i : Fin d) : Set (Fin d → ℝ) :=
  {x ∈ cubeNormalBody c | x i + ∑ j ∈ Finset.univ.erase i, c i j * x j = 1}

/-- `P` admits the affine normal-form description `(1)` with nonnegative `c` (`c_{ii} = 0`)
in which the two displayed facets for each index `i` are opposite (disjoint) facets. -/
def HasCubeNormalForm {d : ℕ} (P : Set (Fin d → ℝ)) (c : Fin d → Fin d → ℝ) : Prop :=
  (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j) ∧
    ∃ Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ),
      Φ '' P = cubeNormalBody c ∧
      ∀ i,
        IsFacet (cubeNormalBody c) (cubeLowerFacet c i) ∧
        IsFacet (cubeNormalBody c) (cubeUpperFacet c i) ∧
        Disjoint (cubeLowerFacet c i) (cubeUpperFacet c i)

/-- The directed edge relation `i → j` induced by `c`: `i ≠ j` and `c i j > 0`. -/
def arrowOf {d : ℕ} (c : Fin d → Fin d → ℝ) (i j : Fin d) : Prop :=
  i ≠ j ∧ 0 < c i j

/-- The underlying undirected adjacency relation of a digraph `R`. -/
def adjOf {d : ℕ} (R : Fin d → Fin d → Prop) (i j : Fin d) : Prop :=
  R i j ∨ R j i

/-- Directed subset covering: `T` covers `S` if `T ⊆ S` and every `i ∈ S \ T` has an arrow
`i → j` into some `j ∈ T`. -/
def dirSubsetCovers {d : ℕ} (R : Fin d → Fin d → Prop) (T S : Finset (Fin d)) : Prop :=
  T ⊆ S ∧ ∀ i ∈ S \ T, ∃ j ∈ T, R i j

/-- Minimum number of subsets `T ⊆ [d]` whose directed covering classes cover `2^[d]`. -/
noncomputable def minDirSubsetCover {d : ℕ} (R : Fin d → Fin d → Prop) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset (Finset (Fin d)), F.card ≤ n ∧
    ∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers R T S}

/-- The four graph families of Table 1 in Theorem 1.1. -/
inductive Table1Family : Type where
  | none : Table1Family
  | star (s : ℕ) : Table1Family
  | dirCycle3 : Table1Family
  | twoDisjointEdges : Table1Family
  deriving DecidableEq

/-- Exact illumination count for each Table 1 family in dimension `d`. -/
def table1Count (d : ℕ) : Table1Family → ℕ
  | .none => 2 ^ d
  | .star s => 2 ^ (d - 1) + 2 ^ (d - (s + 1))
  | .dirCycle3 => 5 * 2 ^ (d - 3)
  | .twoDisjointEdges => 9 * 2 ^ (d - 4)

/-- A loopless digraph `R` on `Fin d` belongs to Table 1 family `fam`. -/
def MatchesTable1 {d : ℕ} (R : Fin d → Fin d → Prop) : Table1Family → Prop
  | .none => ∀ i j, ¬ R i j
  | .star s => 1 ≤ s ∧ ∃ (u : Fin d) (L : Finset (Fin d)),
      u ∉ L ∧ L.card = s ∧
      ∀ i j, adjOf R i j ↔ (i = u ∧ j ∈ L) ∨ (j = u ∧ i ∈ L)
  | .dirCycle3 => ∃ a b c : Fin d, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      ∀ i j, R i j ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = c) ∨ (i = c ∧ j = a)
  | .twoDisjointEdges => ∃ a b u v : Fin d,
      a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v ∧
      ∀ i j, adjOf R i j ↔
        (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u)

/-- Number of independent sets in the underlying undirected graph `adjOf R`. -/
noncomputable def indepSetCount {d : ℕ} (R : Fin d → Fin d → Prop) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin d) =>
    ∀ i ∈ S, ∀ j ∈ S, ¬ adjOf R i j).card

/-- `R` admits an acyclic single-arrow orientation: a linear ordering `ord : Fin d ≃ Fin d`
such that every undirected edge `{i, j}` has an arrow in `R` pointing from the smaller to
the larger endpoint (equivalently, every nonempty subset has a sink in an existing-arrow
orientation). -/
def HasAcyclicOrientation {d : ℕ} (R : Fin d → Fin d → Prop) : Prop :=
  ∃ ord : Fin d ≃ Fin d, ∀ i j : Fin d, adjOf R i j → ord i < ord j → R i j

end CombinatorialCubes

section AntiBlocking

/-- An anti-blocking convex body in `ℝ^d`: a compact convex body in `ℝ_{≥ 0}^d`
that is coordinatewise downward closed. -/
def IsAntiBlocking {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  IsConvexBody K ∧ (∀ x ∈ K, ∀ i, 0 ≤ x i) ∧
    ∀ x ∈ K, ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ K

/-- A normalized anti-blocking convex body: anti-blocking with `max_{x ∈ K} x_i = 1`
for every coordinate `i : Fin d`. -/
def IsNormalizedAntiBlocking {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  IsAntiBlocking K ∧ ∀ i : Fin d, IsGreatest ((fun x : Fin d → ℝ => x i) '' K) 1

/-- Indicator vector `1_S ∈ {0, 1}^d` of a subset `S ⊆ Fin d`. -/
def indicatorVec {d : ℕ} (S : Finset (Fin d)) : Fin d → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- The downward-closed family `C` of present binary corners of `K`. -/
noncomputable def presentCorners {d : ℕ} (K : Set (Fin d → ℝ)) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun S => indicatorVec S ∈ K

/-- The antichain `H` of inclusion-minimal missing binary corners of `K`. -/
noncomputable def minMissingCorners {d : ℕ} (K : Set (Fin d → ℝ)) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun A => A ∉ presentCorners K ∧ ∀ B ⊂ A, B ∈ presentCorners K

/-- Inclusion-maximal members of a finite set family `C`. -/
noncomputable def maxMembers {d : ℕ} (C : Finset (Finset (Fin d))) : Finset (Finset (Fin d)) :=
  C.filter fun A => ∀ B ∈ C, A ⊆ B → B = A

/-- The nonnegative polar set `A_K = {a ∈ ℝ_{≥ 0}^d : a · z ≤ 1 for all z ∈ K}`. -/
def polarSet {d : ℕ} (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ ∀ z ∈ K, dotProduct a z ≤ 1}

/-- The polar gauge `γ(y) = sup_{a ∈ A_K} a · y` on `ℝ_{≥ 0}^d`. -/
noncomputable def polarGauge {d : ℕ} (K : Set (Fin d → ℝ)) (y : Fin d → ℝ) : ℝ :=
  sSup ((fun a => dotProduct a y) '' polarSet K)

/-- `zeroOut x T` equals `x_{[d] \ T}`: sets entries in `T` to `0` and keeps entries outside `T`. -/
def zeroOut {d : ℕ} (x : Fin d → ℝ) (T : Finset (Fin d)) : Fin d → ℝ :=
  fun i => if i ∈ T then 0 else x i

/-- `keepOnly x T` equals `x_T`: keeps entries in `T` and sets entries outside `T` to `0`. -/
def keepOnly {d : ℕ} (x : Fin d → ℝ) (T : Finset (Fin d)) : Fin d → ℝ :=
  fun i => if i ∈ T then x i else 0

/-- Positive coordinate support `S(x) = {i : x_i > 0}`. -/
noncomputable def posSupport {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < x i

/-- Sign-covering relation `(7)` for an anti-blocking body `K`: `T ⊆ S(x)` and
`γ(x_{[d] \ T}) < 1`. -/
def abSignServes {d : ℕ} (K : Set (Fin d → ℝ)) (T : Finset (Fin d)) (x : Fin d → ℝ) : Prop :=
  T ⊆ posSupport x ∧ polarGauge K (zeroOut x T) < 1

/-- Minimum number of sign sets `T ⊆ Fin d` serving every `x ∈ K` in the sense of `(7)`. -/
noncomputable def minABSignCover {d : ℕ} (K : Set (Fin d → ℝ)) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset (Finset (Fin d)), F.card ≤ n ∧
    ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x}

end AntiBlocking

section SubspaceLifting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subspace-normal containment condition `(2)` of Theorem 1.3:
for every `x ∈ ∂K`, there exists `a ∈ A` such that `{n|_W : n ∈ N_K(x)} ⊆ N_A(a)`. -/
def SubspaceNormalLift (K : Set E) (W : Submodule ℝ E) (A : Set W) : Prop :=
  ∀ x ∈ frontier K, ∃ a ∈ A, ∀ n ∈ normalCone K x, n.comp W.subtype ∈ normalCone A a

/-- The closed tangent cone of `K` at `x`: closure of `{w | ∃ δ > 0, x + δ • w ∈ K}`. -/
def closedTangentCone (K : Set E) (x : E) : Set E :=
  closure {w : E | ∃ δ : ℝ, 0 < δ ∧ x + δ • w ∈ K}

/-- Non-opposing direction condition `(8)` of Lemma 4.2:
`e ≠ 0` and at no `x ∈ ∂K` do two functionals in `N_K(x)` take strictly opposite signs on `e`. -/
def NonOpposingDir (K : Set E) (e : E) : Prop :=
  e ≠ 0 ∧ ∀ x ∈ frontier K, ∀ n₁ ∈ normalCone K x, ∀ n₂ ∈ normalCone K x,
    ¬ (0 < n₁ e ∧ n₂ e < 0)

/-- Successive non-opposing quotient reduction down to dimension 2 (Corollary 4.4(2)):
either `dim E = 2`, or there exists a non-opposing direction `e` on `K` such that the quotient
of `K` along `ℝ ∙ e` admits a successive non-opposing reduction to dimension 2. -/
inductive HasSuccessiveNonOpposingToDim2 :
    ∀ (_m : ℕ) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      Set V → Prop where
  | base {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (hdim : Module.finrank ℝ V = 2) {K : Set V} (hK : IsConvexBody K) :
      HasSuccessiveNonOpposingToDim2 0 K
  | step {m : ℕ} {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {K : Set V} (hK : IsConvexBody K)
      {e : V} (he : NonOpposingDir K e)
      (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π)
      (hker : LinearMap.ker π = Submodule.span ℝ {e})
      (hnext : HasSuccessiveNonOpposingToDim2 m (π '' K)) :
      HasSuccessiveNonOpposingToDim2 (m + 1) K

/-- The Minkowski sum `∑_{j=1}^m [0, v_j]` of segments from `0` to `v_j`. -/
def zonotopeFrom {m : ℕ} (v : Fin m → E) : Set E :=
  {x | ∃ t : Fin m → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ j, t j • v j}

/-- A family of nonzero vectors `v : Fin m → E` is pairwise nonparallel. -/
def PairwiseNonparallel {m : ℕ} (v : Fin m → E) : Prop :=
  (∀ j, v j ≠ 0) ∧ ∀ i j, i ≠ j → ¬ ∃ c : ℝ, v i = c • v j

end SubspaceLifting

section ProjectedBodiesAndBoxes

/-- Fiber of `K ⊆ E` over `q ∈ F` inside `ker π`, given a linear right-inverse splitting `σ`
of `π : E →ₗ[ℝ] F`. -/
def fiberInKer {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (K : Set E) (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E) (q : F) : Set (LinearMap.ker π) :=
  {u | σ q + u.1 ∈ K}

/-- The set of all outward normal cones `{N_F(x) : x ∈ F}` of a set `F`. -/
def normalFan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Set E) : Set (Set (E →ₗ[ℝ] ℝ)) :=
  (fun x => normalCone F x) '' F

/-- The set of vertex normal cones `{N_F(v) : v ∈ vert(F)}` of a set `F`. -/
def vertexNormalCones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Set E) : Set (Set (E →ₗ[ℝ] ℝ)) :=
  (fun v => normalCone F v) '' (F.extremePoints ℝ)

/-- Affine-width box `K = {(q, x) ∈ Q × ℝ^r : 0 ≤ x_i ≤ f_i(q) for all i}` of Theorem 1.4(3). -/
def affineWidthBox {k r : ℕ} (Q : Set (Fin k → ℝ))
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Set ((Fin k → ℝ) × (Fin r → ℝ)) :=
  {p | p.1 ∈ Q ∧ ∀ i : Fin r, 0 ≤ p.2 i ∧ p.2 i ≤ f i p.1}

/-- Number `a(v) = #{i : df_i(v) > 0}` of widths strictly increasing along `v`. -/
noncomputable def incCount {k r : ℕ} (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ) (v : Fin k → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin r => 0 < (f i).linear v).card

/-- Maximum `a(q) = max {a(v) : v points strictly into [0, 1]^k at q}` at a corner `q ∈ {0, 1}^k`. -/
noncomputable def maxCornerInc {k r : ℕ} (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (q : Fin k → ℝ) : ℕ :=
  sSup {m : ℕ | ∃ v : Fin k → ℝ, Illuminates (unitCube k) v q ∧ incCount f v = m}

/-- One step of an affine-interval bundle: `{(y, t) ∈ K × ℝ : 0 ≤ t ≤ f(y)}`. -/
def affineIntervalBundle {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (f : E →ᵃ[ℝ] ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ K ∧ 0 ≤ p.2 ∧ p.2 ≤ f p.1}

/-- Recursive `m`-step iterated affine-interval bundle family over `ℝ^{k_0}` (Corollary 5.3). -/
inductive IteratedAffineBundle : ∀ {d : ℕ}, Set (Fin d → ℝ) → Prop where
  | base {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {K₀ : Set (Fin k₀ → ℝ)}
      (hK₀ : IsConvexBody K₀) (hH₀ : OrdinaryHadwiger K₀) :
      IteratedAffineBundle K₀
  | step {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IteratedAffineBundle K)
      (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hf_nn : ∀ y ∈ K, 0 ≤ f y) (hf_nz : ∃ y ∈ K, 0 < f y)
      (e : ((Fin d → ℝ) × ℝ) ≃ᵃ[ℝ] (Fin (d + 1) → ℝ)) :
      IteratedAffineBundle (e '' affineIntervalBundle K f)

end ProjectedBodiesAndBoxes

section VaryingFibers

/-- Fiber `F_q = {x ∈ ℝ^r : (q, x) ∈ K}` over `q ∈ ℝ^k`. -/
def fiber {k r : ℕ} (K : Set ((Fin k → ℝ) × (Fin r → ℝ))) (q : Fin k → ℝ) : Set (Fin r → ℝ) :=
  {x | (q, x) ∈ K}

/-- Every fiber of `K ⊆ ℝ^k × ℝ^r` lies in `ℝ_{≥ 0}^r` and is coordinatewise downward closed. -/
def HasAntiBlockingFibers {k r : ℕ} (K : Set ((Fin k → ℝ) × (Fin r → ℝ))) : Prop :=
  ∀ q x, (q, x) ∈ K →
    (∀ i, 0 ≤ x i) ∧ ∀ y : Fin r → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → (q, y) ∈ K

/-- Admissibility condition `(9)` of Section 6: `T ⊆ {i : x_i > 0}` and
`(1 + s)(x - x_T) ∈ F_q` for some `s > 0`. -/
def IsAdmissibleSign {k r : ℕ} (K : Set ((Fin k → ℝ) × (Fin r → ℝ)))
    (q : Fin k → ℝ) (x : Fin r → ℝ) (T : Finset (Fin r)) : Prop :=
  T ⊆ posSupport x ∧ ∃ s : ℝ, 0 < s ∧ (1 + s) • zeroOut x T ∈ fiber K q

/-- An irredundant facet inequality representation `P = {z : n_j z ≤ b_j}` of a polytope `P`:
every `n_j ≠ 0` and deleting any single inequality `j₀` strictly enlarges the polyhedron. -/
def IsIrredundantFacetRep {d m : ℕ} (P : Set (Fin d → ℝ))
    (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ) : Prop :=
  (∀ j, n j ≠ 0) ∧
    P = {z | ∀ j, n j z ≤ b j} ∧
    ∀ j₀, ∃ z, (∀ j, j ≠ j₀ → n j z ≤ b j) ∧ b j₀ < n j₀ z

/-- The polyhedron obtained from `{z : ∀ j, n_j z ≤ b_j}` by deleting inequality `j₀`. -/
def deleteFacet {d m : ℕ} (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ) (j₀ : Fin m) :
    Set (Fin d → ℝ) :=
  {z | ∀ j, j ≠ j₀ → n j z ≤ b j}

end VaryingFibers

end CubeIllumination
