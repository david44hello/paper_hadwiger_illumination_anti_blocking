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

open scoped Pointwise

namespace CubeIllumination.Paper

/-- Theorem 1.1 & Table 1: For every `d ≥ 2`,
(1) every combinatorial `d`-cube `P` with `I(P) > 2^(d - 1)` admits an affine normal form `(1)`
    whose digraph belongs to a Table 1 family `fam` with `I(P) = table1Count d fam`;
(2) conversely, for any combinatorial `d`-cube `P` with normal form `c`, `I(P) > 2^(d - 1)`
    if and only if `arrowOf c` belongs to Table 1, with exact value `table1Count d fam`;
(3) every loopless digraph `R` on `Fin d` (in particular every Table 1 entry) is realized by a
    combinatorial `d`-cube in normal form `(1)`;
(4) every non-parallelotope combinatorial `d`-cube `P` satisfies `I(P) ≤ 3 * 2^(d - 2)`, with
    equality iff `P` is affinely equivalent to `Q₂ × [0, 1]^(d - 2)` for a non-parallelogram
    convex quadrilateral `Q₂`; and if `d ≥ 3`, every non-parallelotope combinatorial `d`-cube
    with `I(P) ≠ 3 * 2^(d - 2)` satisfies `I(P) ≤ 5 * 2^(d - 3)`, and `5 * 2^(d - 3)` is attained. -/
theorem thm_1_1 {d : ℕ} (hd : 2 ≤ d) :
    (∀ P : Set (Fin d → ℝ), IsCombinatorialCube P → 2 ^ (d - 1) < illuminationNumber P →
      ∃ (c : Fin d → Fin d → ℝ) (fam : Table1Family),
        HasCubeNormalForm P c ∧ MatchesTable1 (arrowOf c) fam ∧
        illuminationNumber P = table1Count d fam) ∧
    (∀ (P : Set (Fin d → ℝ)) (c : Fin d → Fin d → ℝ),
      IsCombinatorialCube P → HasCubeNormalForm P c →
      (2 ^ (d - 1) < illuminationNumber P ↔ ∃ fam : Table1Family, MatchesTable1 (arrowOf c) fam) ∧
      (∀ fam : Table1Family, MatchesTable1 (arrowOf c) fam →
        illuminationNumber P = table1Count d fam)) ∧
    (∀ (R : Fin d → Fin d → Prop), (∀ i, ¬ R i i) →
      ∃ (P : Set (Fin d → ℝ)) (c : Fin d → Fin d → ℝ),
        IsCombinatorialCube P ∧ HasCubeNormalForm P c ∧
        ∀ i j, arrowOf c i j ↔ R i j) ∧
    (∀ P : Set (Fin d → ℝ), IsCombinatorialCube P → ¬ IsParallelotope P →
      illuminationNumber P ≤ 3 * 2 ^ (d - 2)) ∧
    (∀ P : Set (Fin d → ℝ), IsCombinatorialCube P →
      (illuminationNumber P = 3 * 2 ^ (d - 2) ↔
        ∃ (Q₂ : Set (Fin 2 → ℝ)) (Φ : ((Fin 2 → ℝ) × (Fin (d - 2) → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ)),
          IsNonParallelogramQuad Q₂ ∧ Φ '' (Q₂ ×ˢ unitCube (d - 2)) = P)) ∧
    (3 ≤ d →
      (∀ P : Set (Fin d → ℝ), IsCombinatorialCube P →
        ¬ IsParallelotope P → illuminationNumber P ≠ 3 * 2 ^ (d - 2) →
        illuminationNumber P ≤ 5 * 2 ^ (d - 3)) ∧
      ∃ P : Set (Fin d → ℝ), IsCombinatorialCube P ∧ illuminationNumber P = 5 * 2 ^ (d - 3)) := by sorry

/-- Theorem 1.2: For every `d ≥ 1` and every normalized anti-blocking convex body `K ⊆ [0, 1]^d`
(with `H = minMissingCorners K` and `C = presentCorners K`):
(1) if `H = ∅`, then `K = [0, 1]^d` and `I(K) = 2^d`; if `H` is nonempty with minimum member size
    `k = min_{A ∈ H} |A|`, then `2 ≤ k`, `|C| ≤ I(K) ≤ 2^d - 2^(d - k)` with equality on the right
    iff `|H| = 1`, `I(K) ≤ (2^d + |C|) / 2`, and `2^d - 2^(d - k)` is attained for every `2 ≤ k ≤ d`;
(2) if `H` contains at least two pairs (`|A| = 2`), then `8 * I(K) ≤ 5 * 2^d`, and if `d ≥ 3`
    there exists such a `K` attaining `I(K) = 5 * 2^(d - 3)`;
(3) `I(K) = |C|` whenever every `A ∈ H` has an element `i ∈ A` with `B ∩ A ≠ {i}` for all `B ∈ H`,
    and in particular whenever `H` is nonempty with `|H| ≤ min_{A ∈ H} |A|`;
(4) for every downward-closed family `C ⊆ 2^(Fin d)` containing `∅` and all singletons `{i}`,
    some normalized anti-blocking `K` has `presentCorners K = C` and `I(K) = |C|`, every such `K`
    satisfies `|C| ≤ I(K)`, and every such `K` satisfies `I(K) = |C|` iff `Aᶜ ∈ C` for every
    maximal member `A ∈ maxMembers C`. -/
theorem thm_1_2 {d : ℕ} (hd : 1 ≤ d) :
    ((∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
      (minMissingCorners K = ∅ → K = unitCube d ∧ illuminationNumber K = 2 ^ d) ∧
      (∀ (hne : (minMissingCorners K).Nonempty),
        let k := (minMissingCorners K).inf' hne Finset.card
        2 ≤ k ∧
        (presentCorners K).card ≤ illuminationNumber K ∧
        illuminationNumber K ≤ 2 ^ d - 2 ^ (d - k) ∧
        (illuminationNumber K = 2 ^ d - 2 ^ (d - k) ↔ (minMissingCorners K).card = 1) ∧
        illuminationNumber K ≤ (2 ^ d + (presentCorners K).card) / 2)) ∧
     (∀ k : ℕ, 2 ≤ k → k ≤ d →
      ∃ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K ∧
        ∃ hne : (minMissingCorners K).Nonempty,
          (minMissingCorners K).inf' hne Finset.card = k ∧
          illuminationNumber K = 2 ^ d - 2 ^ (d - k))) ∧
    ((∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
      2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card →
      8 * illuminationNumber K ≤ 5 * 2 ^ d) ∧
     (3 ≤ d →
      ∃ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K ∧
        2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card ∧
        illuminationNumber K = 5 * 2 ^ (d - 3))) ∧
    (∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
      ((∀ A ∈ minMissingCorners K, ∃ i ∈ A, ∀ B ∈ minMissingCorners K, B ∩ A ≠ {i}) →
        illuminationNumber K = (presentCorners K).card) ∧
      (∀ hne : (minMissingCorners K).Nonempty,
        (minMissingCorners K).card ≤ (minMissingCorners K).inf' hne Finset.card →
        illuminationNumber K = (presentCorners K).card)) ∧
    (∀ C : Finset (Finset (Fin d)),
      (∀ S ∈ C, ∀ T, T ⊆ S → T ∈ C) →
      (∅ : Finset (Fin d)) ∈ C →
      (∀ i : Fin d, ({i} : Finset (Fin d)) ∈ C) →
      (∃ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K ∧
        presentCorners K = C ∧ illuminationNumber K = C.card) ∧
      (∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
        presentCorners K = C → C.card ≤ illuminationNumber K) ∧
      ((∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
          presentCorners K = C → illuminationNumber K = C.card) ↔
        (∀ A ∈ maxMembers C, Aᶜ ∈ C))) := by sorry

/-- Theorem 1.3: For finite-dimensional real normed spaces `E, F`, a convex body `K ⊆ E`, a
surjective linear map `π : E →ₗ[ℝ] F` with `0 < dim(ker π)` and `0 < dim F`, and a convex body
`A ⊆ ker π` satisfying `SubspaceNormalLift K (ker π) A`: with `Q = π '' K`,
`I(K) ≤ I(A ×ˢ Q) ≤ I(A) * I(Q)` and `OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K`. -/
theorem thm_1_3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K)
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hWpos : 0 < Module.finrank ℝ (LinearMap.ker π))
    (hFpos : 0 < Module.finrank ℝ F)
    {A : Set (LinearMap.ker π)} (hA : IsConvexBody A)
    (hlift : SubspaceNormalLift K (LinearMap.ker π) A) :
    let Q : Set F := π '' K
    illuminationNumber K ≤ illuminationNumber (A ×ˢ Q) ∧
    illuminationNumber (A ×ˢ Q) ≤ illuminationNumber A * illuminationNumber Q ∧
    (OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K) := by sorry

/-- Theorem 1.4(1): For `1 ≤ k < d`, a polytope convex body `K ⊆ ℝ^d` with no triangular 2-faces,
and linear maps `π : ℝ^d →ₗ[ℝ] ℝ^k`, `σ : ℝ^k →ₗ[ℝ] ℝ^d` with `π ∘ σ = id` such that `π` sends
every vertex of `K` to a vertex of `Q = π '' K`: `Q` is a polytope convex body with no triangular
2-faces, all vertex fibers `fiberInKer K π σ q` share the same normal fan, vertex normal cones,
and direction space in `ker π`, and if some vertex fiber `A` has `affineDim A = d - k`, then
`I(K) ≤ I(Q ×ˢ A) ≤ I(Q) * I(A)` and `OrdinaryHadwiger Q → OrdinaryHadwiger A → OrdinaryHadwiger K`. -/
theorem thm_1_4_1 {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ) :
    let Q := π '' K
    IsPolytope Q ∧ IsConvexBody Q ∧ HasNoTriangularTwoFaces Q ∧
    (∀ q₁ ∈ Q.extremePoints ℝ, ∀ q₂ ∈ Q.extremePoints ℝ,
      normalFan (fiberInKer K π σ q₁) = normalFan (fiberInKer K π σ q₂) ∧
      vertexNormalCones (fiberInKer K π σ q₁) = vertexNormalCones (fiberInKer K π σ q₂) ∧
      vectorSpan ℝ (fiberInKer K π σ q₁) = vectorSpan ℝ (fiberInKer K π σ q₂)) ∧
    (∀ q₀ ∈ Q.extremePoints ℝ,
      affineDim (fiberInKer K π σ q₀) = d - k →
      let A := fiberInKer K π σ q₀
      illuminationNumber K ≤ illuminationNumber (Q ×ˢ A) ∧
      illuminationNumber (Q ×ˢ A) ≤ illuminationNumber Q * illuminationNumber A ∧
      (OrdinaryHadwiger Q → OrdinaryHadwiger A → OrdinaryHadwiger K)) := by sorry

/-- Theorem 1.4(2): For `1 ≤ k < d`, a polytope convex body `K ⊆ ℝ^d` with no triangular 2-faces,
`k` affine functions `φ : Fin k → (Fin d → ℝ) →ᵃ[ℝ] ℝ` with linearly independent linear parts
taking values in `{0, 1}` on every vertex of `K`, and a right-inverse splitting `σ` of
`(AffineMap.pi φ).linear`: `π_aff '' K = [0, 1]^k`, every corner fiber has affine dimension `d - k`
and is a convex body, every linear support function of the fibers is affine on `[0, 1]^k`,
`OrdinaryHadwiger` transfers from any corner fiber to `K`, and if `d - k ≤ 2` and `K` is not a
parallelotope then `I(K) ≤ 3 * 2^(d - 2)`. -/
theorem thm_1_4_2 {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (φ : Fin k → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hlin : LinearIndependent ℝ (fun i => (φ i).linear))
    (hbin : ∀ v ∈ K.extremePoints ℝ, ∀ i : Fin k, φ i v = 0 ∨ φ i v = 1)
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : (AffineMap.pi φ).linear.comp σ = LinearMap.id) :
    let π_aff : (Fin d → ℝ) →ᵃ[ℝ] (Fin k → ℝ) := AffineMap.pi φ
    let π := π_aff.linear
    let F : (Fin k → ℝ) → Set (LinearMap.ker π) := fun q => {u | σ (q - π_aff 0) + u.1 ∈ K}
    π_aff '' K = unitCube k ∧
    (∀ q ∈ (unitCube k).extremePoints ℝ, affineDim (F q) = d - k ∧ IsConvexBody (F q)) ∧
    (∀ lam : (LinearMap.ker π) →ₗ[ℝ] ℝ, ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      ∀ q ∈ unitCube k, IsGreatest (lam '' F q) (s q)) ∧
    (∀ q₀ ∈ (unitCube k).extremePoints ℝ, OrdinaryHadwiger (F q₀) → OrdinaryHadwiger K) ∧
    (d - k ≤ 2 → ¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (d - 2)) := by sorry

/-- Theorem 1.4(3): For `k ≥ 1`, `r ≥ 1`, a convex body `Q ⊆ ℝ^k`, and affine functions
`f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ` that are nonnegative on `Q` and each strictly positive somewhere
on `Q`: `K = affineWidthBox Q f` is a convex body, every finite illuminating set `D` for `∂Q`
satisfies `I(K) ≤ ∑_{v ∈ D} 2^(r - incCount f v) ≤ 2^r * |D|`, `I(K) ≤ 2^r * I(Q)`,
`OrdinaryHadwiger Q → OrdinaryHadwiger K`, and when `Q = [0, 1]^k`,
`I(K) = ∑_{q ∈ {0, 1}^k} 2^(r - maxCornerInc f q)`, `K` is a parallelotope if every `f_i` is
constant, and otherwise `I(K) ≤ 3 * 2^(k + r - 2)` and `K` is not a parallelotope. -/
theorem thm_1_4_3 {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {Q : Set (Fin k → ℝ)} (hQ : IsConvexBody Q)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf_nn : ∀ i, ∀ q ∈ Q, 0 ≤ f i q)
    (hf_nz : ∀ i, ∃ q ∈ Q, 0 < f i q) :
    let K := affineWidthBox Q f
    IsConvexBody K ∧
    (∀ D : Finset (Fin k → ℝ), IlluminatesSet Q D (frontier Q) →
      illuminationNumber K ≤ ∑ v ∈ D, 2 ^ (r - incCount f v) ∧
      ∑ v ∈ D, 2 ^ (r - incCount f v) ≤ 2 ^ r * D.card) ∧
    illuminationNumber K ≤ 2 ^ r * illuminationNumber Q ∧
    (OrdinaryHadwiger Q → OrdinaryHadwiger K) ∧
    (Q = unitCube k →
      illuminationNumber K =
        ∑ q : Fin k → Bool, 2 ^ (r - maxCornerInc f (fun j => if q j then 1 else 0)) ∧
      ((∀ i, (f i).linear = 0) → IsParallelotope K) ∧
      (¬ (∀ i, (f i).linear = 0) →
        illuminationNumber K ≤ 3 * 2 ^ (k + r - 2) ∧ ¬ IsParallelotope K)) := by sorry

/-- Theorem 1.4(3, box shear): For `1 ≤ k < d`, a polytope convex body `K ⊆ ℝ^d` with no
triangular 2-faces, linear maps `π : ℝ^d →ₗ[ℝ] ℝ^k` and `σ : ℝ^k →ₗ[ℝ] ℝ^d` with `π ∘ σ = id`
such that `π '' K = [0, 1]^k` and `π` maps every vertex of `K` to a corner of `[0, 1]^k`, and a
corner `q₀ ∈ vert([0, 1]^k)` whose fiber `fiberInKer K π σ q₀` is a parallelotope: `K` is affinely
equivalent to `affineWidthBox [0, 1]^k f` for strictly positive affine widths `f_i > 0` on
`[0, 1]^k` and satisfies the exact corner sum formula for `I(K)`. -/
theorem thm_1_4_3_shear {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hQ : π '' K = unitCube k)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ)
    {q₀ : Fin k → ℝ} (hq₀ : q₀ ∈ (unitCube k).extremePoints ℝ)
    (hpar : IsParallelotope (fiberInKer K π σ q₀)) :
    ∃ (f : Fin (d - k) → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
      (Φ : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ)),
      (∀ i, ∀ q ∈ unitCube k, 0 < f i q) ∧
      Φ '' affineWidthBox (unitCube k) f = K ∧
      illuminationNumber K =
        ∑ q : Fin k → Bool,
          2 ^ ((d - k) - maxCornerInc f (fun j => if q j then 1 else 0)) := by sorry

/-- Theorem 1.5(1): For `k ≥ 1`, `r ≥ 1`, and a convex body `K ⊆ ℝ^k × ℝ^r` with anti-blocking
fibers and projection `Q = Prod.fst '' K`: `I(K) ≤ 2^r * I(Q)`, `OrdinaryHadwiger Q → OrdinaryHadwiger K`,
and if `Q` is a parallelotope and `I(K) = 2^(k + r)` then `K = Q ×ˢ ∏_i [0, L_i]` for some `L_i > 0`. -/
theorem thm_1_5_1 {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hK : IsConvexBody K)
    (hab : HasAntiBlockingFibers K) :
    let Q := Prod.fst '' K
    illuminationNumber K ≤ 2 ^ r * illuminationNumber Q ∧
    (OrdinaryHadwiger Q → OrdinaryHadwiger K) ∧
    (IsParallelotope Q → illuminationNumber K = 2 ^ (k + r) →
      ∃ L : Fin r → ℝ, (∀ i, 0 < L i) ∧
        K = Q ×ˢ {x : Fin r → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) (L i)}) := by sorry

/-- Theorem 1.5(2): For `k ≥ 1` and `r ≥ 1`:
(a) for every convex body `K ⊆ ℝ^k × ℝ^r` with anti-blocking fibers, compact `X ⊆ K`, compact
    cover `Qj` of `Prod.fst '' X` illuminated in `Q = Prod.fst '' K` by `vj`, and finite sign lists
    `Lj` admissible on `X` via `IsAdmissibleSign`, `minLights K X ≤ ∑ j, (Lj j).card`;
(b) if `A ⊆ Fin r` has `|A| ≥ 2` and in every fiber `F_q` (`q ∈ Q`) whose coordinate maxima `m_i`
    on `A` are all strictly positive the corner `∑_{i ∈ A} m_i e_i` is missing from `F_q`, then
    `I(K) ≤ (2^r - 2^(r - |A|)) * I(Q)`;
(c) for every `2 ≤ a ≤ r`, there exist `K` and `A` (`|A| = a`) satisfying these hypotheses with
    equality `I(K) = (2^r - 2^(r - a)) * I(Q)`. -/
theorem thm_1_5_2 {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (∀ (K : Set ((Fin k → ℝ) × (Fin r → ℝ))), IsConvexBody K → HasAntiBlockingFibers K →
      let Q := Prod.fst '' K
      ∀ (X : Set ((Fin k → ℝ) × (Fin r → ℝ))), X ⊆ K → IsCompact X →
        ∀ (N : ℕ) (Qj : Fin N → Set (Fin k → ℝ)) (vj : Fin N → Fin k → ℝ)
          (Lj : Fin N → Finset (Finset (Fin r))),
          (∀ j, Qj j ⊆ Q ∧ IsCompact (Qj j)) →
          (Prod.fst '' X ⊆ ⋃ j, Qj j) →
          (∀ j, ∀ q ∈ Qj j, Illuminates Q (vj j) q) →
          (∀ p ∈ X, ∃ j, p.1 ∈ Qj j ∧ ∃ T ∈ Lj j, IsAdmissibleSign K p.1 p.2 T) →
          minLights K X ≤ ∑ j, (Lj j).card) ∧
    (∀ (K : Set ((Fin k → ℝ) × (Fin r → ℝ))), IsConvexBody K → HasAntiBlockingFibers K →
      ∀ A : Finset (Fin r), 2 ≤ A.card →
        (∀ q ∈ Prod.fst '' K,
          let m : Fin r → ℝ := fun i => sSup ((fun x : Fin r → ℝ => x i) '' fiber K q)
          (∀ i ∈ A, 0 < m i) →
          (fun i => if i ∈ A then m i else 0) ∉ fiber K q) →
        illuminationNumber K ≤ (2 ^ r - 2 ^ (r - A.card)) * illuminationNumber (Prod.fst '' K)) ∧
    (∀ a : ℕ, 2 ≤ a → a ≤ r →
      ∃ (K : Set ((Fin k → ℝ) × (Fin r → ℝ))) (A : Finset (Fin r)),
        IsConvexBody K ∧ HasAntiBlockingFibers K ∧ A.card = a ∧
        (∀ q ∈ Prod.fst '' K,
          let m : Fin r → ℝ := fun i => sSup ((fun x : Fin r → ℝ => x i) '' fiber K q)
          (∀ i ∈ A, 0 < m i) →
          (fun i => if i ∈ A then m i else 0) ∉ fiber K q) ∧
        illuminationNumber K = (2 ^ r - 2 ^ (r - a)) * illuminationNumber (Prod.fst '' K)) := by sorry

/-- Theorem 1.5(3): For `d ≥ 2`:
(a) for every polytope convex body `P ⊆ ℝ^d` with irredundant facet representation `(n, b)`,
    every single-facet deletion `deleteFacet n b j₀` is bounded iff every nonzero `v ∈ ℝ^d`
    satisfies `0 < n j v` for at least two facets `j`;
(b) assuming every `(d - 1)`-dimensional polytope convex body satisfies `OrdinaryHadwiger`, every
    `d`-dimensional polytope convex body failing `OrdinaryHadwiger` with irredundant facet
    representation `(n, b)` satisfies both boundedness of all single-facet deletions and the
    two-positive-normals condition for every nonzero `v`. -/
theorem thm_1_5_3 {d : ℕ} (hd : 2 ≤ d) :
    (∀ (P : Set (Fin d → ℝ)) (m : ℕ) (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      IsPolytope P → IsConvexBody P → IsIrredundantFacetRep P n b →
      ((∀ j₀ : Fin m, Bornology.IsBounded (deleteFacet n b j₀)) ↔
        ∀ v : Fin d → ℝ, v ≠ 0 → 2 ≤ (Finset.univ.filter fun j : Fin m => 0 < n j v).card)) ∧
    ((∀ F : Set (Fin (d - 1) → ℝ), IsPolytope F → IsConvexBody F → OrdinaryHadwiger F) →
      ∀ (P : Set (Fin d → ℝ)) (m : ℕ) (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
        IsPolytope P → IsConvexBody P → ¬ OrdinaryHadwiger P → IsIrredundantFacetRep P n b →
        (∀ j₀ : Fin m, Bornology.IsBounded (deleteFacet n b j₀)) ∧
        (∀ v : Fin d → ℝ, v ≠ 0 → 2 ≤ (Finset.univ.filter fun j : Fin m => 0 < n j v).card)) := by sorry

/-- Corollary 4.4(1): For finite-dimensional real normed spaces `E, F`, surjective `π : E →ₗ[ℝ] F`
with `0 < dim(ker π)` and `0 < dim F`, a convex body `A ⊆ ker π`, and compact convex nonempty
`B ⊆ E` such that `K = A + B` is a convex body: `SubspaceNormalLift K (ker π) A`,
`I(K) ≤ I(A ×ˢ π '' B) ≤ I(A) * I(π '' B)`, and
`OrdinaryHadwiger A → OrdinaryHadwiger (π '' B) → OrdinaryHadwiger K`. -/
theorem cor_4_4_1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hWpos : 0 < Module.finrank ℝ (LinearMap.ker π))
    (hFpos : 0 < Module.finrank ℝ F)
    {A : Set (LinearMap.ker π)} (hA : IsConvexBody A)
    {B : Set E} (hBcomp : IsCompact B) (hBconv : Convex ℝ B) (hBne : B.Nonempty)
    (hK : IsConvexBody (((LinearMap.ker π).subtype '' A) + B)) :
    let K := ((LinearMap.ker π).subtype '' A) + B
    let Q := π '' B
    SubspaceNormalLift K (LinearMap.ker π) A ∧
    illuminationNumber K ≤ illuminationNumber (A ×ˢ Q) ∧
    illuminationNumber (A ×ˢ Q) ≤ illuminationNumber A * illuminationNumber Q ∧
    (OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K) := by sorry

/-- Corollary 4.4(2): For any finite-dimensional real normed space `E` and convex body `K ⊆ E`:
(a) any nonzero `e` such that at every `x ∈ ∂K` either a positive/negative chord or a ray in the
    closed tangent cone lies along `±e` satisfies `NonOpposingDir K e`;
(b) if `K` is a polytope, checking positive/negative chords at vertices `K.extremePoints ℝ`
    suffices for `NonOpposingDir K e`;
(c) if `HasSuccessiveNonOpposingToDim2 m K` holds for some `m : ℕ`, then `OrdinaryHadwiger K`;
(d) if `2 ≤ dim E` and `K` admits `dim E - 2` linearly independent `NonOpposingDir` directions,
    then `OrdinaryHadwiger K`. -/
theorem cor_4_4_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) :
    (∀ e : E, e ≠ 0 →
      (∀ x ∈ frontier K,
        (∃ δ : ℝ, 0 < δ ∧ x + δ • e ∈ K) ∨ (∃ δ : ℝ, 0 < δ ∧ x - δ • e ∈ K) ∨
        e ∈ closedTangentCone K x ∨ (-e) ∈ closedTangentCone K x) →
      NonOpposingDir K e) ∧
    (IsPolytope K → ∀ e : E, e ≠ 0 →
      (∀ v ∈ K.extremePoints ℝ,
        (∃ δ : ℝ, 0 < δ ∧ v + δ • e ∈ K) ∨ (∃ δ : ℝ, 0 < δ ∧ v - δ • e ∈ K)) →
      NonOpposingDir K e) ∧
    (∀ (m : ℕ), HasSuccessiveNonOpposingToDim2 m K → OrdinaryHadwiger K) ∧
    (∀ (_hdim : 2 ≤ Module.finrank ℝ E)
      (e : Fin (Module.finrank ℝ E - 2) → E),
      LinearIndependent ℝ e →
      (∀ i, NonOpposingDir K (e i)) →
      OrdinaryHadwiger K) := by sorry

/-- Corollary 4.4(3): For finite-dimensional real normed spaces `E, F`, a convex body `K ⊆ E`,
surjective `π : E →ₗ[ℝ] F` with `0 < dim(ker π)` and `0 < dim F`, and `m > dim(ker π)` pairwise
nonparallel vectors `v : Fin m → ker π` spanning `ker π` whose ambient images satisfy
`NonOpposingDir K`: `A = zonotopeFrom v` is a non-parallelotope convex body satisfying
`SubspaceNormalLift K (ker π) A`, `I(K) ≤ (2^(dim ker π) - 1) * I(π '' K)`, and
`I(π '' K) ≤ 2^(dim F) → I(K) < 2^(dim E)`. -/
theorem cor_4_4_3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K)
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hWpos : 0 < Module.finrank ℝ (LinearMap.ker π))
    (hFpos : 0 < Module.finrank ℝ F)
    {m : ℕ} (hm : Module.finrank ℝ (LinearMap.ker π) < m)
    (v : Fin m → LinearMap.ker π) (hnp : PairwiseNonparallel v)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (hnonopp : ∀ j, NonOpposingDir K ((LinearMap.ker π).subtype (v j))) :
    let Q := π '' K
    let A := zonotopeFrom v
    IsConvexBody A ∧ ¬ IsParallelotope A ∧
    SubspaceNormalLift K (LinearMap.ker π) A ∧
    illuminationNumber K ≤ (2 ^ Module.finrank ℝ (LinearMap.ker π) - 1) * illuminationNumber Q ∧
    (illuminationNumber Q ≤ 2 ^ Module.finrank ℝ F →
      illuminationNumber K < 2 ^ Module.finrank ℝ E) := by sorry

/-- Corollary 5.3: For any `d : ℕ` and `K ⊆ ℝ^d` built by `IteratedAffineBundle K` (starting from
a convex body of dimension `≥ 1` satisfying `OrdinaryHadwiger` and iterating affine-interval
bundles with widths nonnegative on the previous body and positive somewhere, up to affine
equivalence): `K` is a convex body satisfying `OrdinaryHadwiger K`. -/
theorem cor_5_3 {d : ℕ} {K : Set (Fin d → ℝ)} (h : IteratedAffineBundle K) :
    IsConvexBody K ∧ OrdinaryHadwiger K := by sorry

/-- Lemma 2.2: For `d ≥ 2` and a combinatorial `d`-cube `P ⊆ ℝ^d` with normal form `(1)` given by `c`:
(1) `I(P) = minDirSubsetCover (arrowOf c)` and deleting arrows only increases `minDirSubsetCover`;
(2) every independent set `S` is covered only by `T = S`, so
    `indepSetCount (arrowOf c) ≤ minDirSubsetCover (arrowOf c)`;
(3) if `arrowOf c` admits an acyclic orientation, `minDirSubsetCover (arrowOf c) = indepSetCount (arrowOf c)`. -/
theorem lem_2_2 {d : ℕ} (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} (hP : IsCombinatorialCube P)
    {c : Fin d → Fin d → ℝ} (hc : HasCubeNormalForm P c) :
    illuminationNumber P = minDirSubsetCover (arrowOf c) ∧
    (∀ R₁ : Fin d → Fin d → Prop, (∀ i j, R₁ i j → arrowOf c i j) →
      minDirSubsetCover (arrowOf c) ≤ minDirSubsetCover R₁) ∧
    (∀ S T : Finset (Fin d), (∀ i ∈ S, ∀ j ∈ S, ¬ adjOf (arrowOf c) i j) →
      dirSubsetCovers (arrowOf c) T S → T = S) ∧
    indepSetCount (arrowOf c) ≤ minDirSubsetCover (arrowOf c) ∧
    (HasAcyclicOrientation (arrowOf c) →
      minDirSubsetCover (arrowOf c) = indepSetCount (arrowOf c)) := by sorry

/-- Lemma 3.1: For `d ≥ 1` and a normalized anti-blocking convex body `K ⊆ [0, 1]^d`:
for nonnegative `y`, `y ∈ K ↔ polarGauge K y ≤ 1`; for any `y`,
`y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1`;
`I(K) = minABSignCover K`; and `|presentCorners K| ≤ I(K)`. -/
theorem lem_3_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsNormalizedAntiBlocking K) :
    (∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i) → (y ∈ K ↔ polarGauge K y ≤ 1)) ∧
    (∀ y : Fin d → ℝ, y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1) ∧
    illuminationNumber K = minABSignCover K ∧
    (presentCorners K).card ≤ illuminationNumber K := by sorry

end CubeIllumination.Paper
