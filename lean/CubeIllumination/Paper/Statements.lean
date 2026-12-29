-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Sec2Polytope
public import CubeIllumination.Sec3AntiBlocking
public import CubeIllumination.Sec4Planar
public import CubeIllumination.Sec4Lifting
public import CubeIllumination.Sec5Boxes
public import CubeIllumination.Sec5ZonotopeAndFan
public import CubeIllumination.Sec6VaryingFibers

/-!
# Paper Statements — Complete Claim-Map Entry Points

Provides one top-level declaration per numbered theorem, corollary, and lemma of the paper:
- `thm_1_1` — Theorem 1.1 & Table 1 (combinatorial `d`-cubes above `2^(d - 1)`).
- `thm_1_2` — Theorem 1.2 (anti-blocking bodies and binary corners, all 4 parts).
- `thm_1_3` — Theorem 1.3 (subspace-normal product-cover lifting and Hadwiger transfer).
- `thm_1_4_1`, `thm_1_4_2`, `thm_1_4_3`, `thm_1_4_3_shear` — Theorem 1.4.
- `thm_1_5_1`, `thm_1_5_2`, `thm_1_5_3` — Theorem 1.5.
- `cor_4_4_1`, `cor_4_4_2`, `cor_4_4_3` — Corollary 4.4.
- `cor_5_3` — Corollary 5.3 (iterated affine-interval bundles).
- `lem_2_1`, `lem_2_2`, `lem_3_1`, `lem_4_1`, `lem_4_2`, `lem_4_3`, `lem_5_1`, `lem_5_2`, `lem_6_1`.
-/

open Set Finset
open scoped Pointwise BigOperators Classical

@[expose] public section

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
      ∃ P : Set (Fin d → ℝ), IsCombinatorialCube P ∧ illuminationNumber P = 5 * 2 ^ (d - 3)) :=
  theorem_1_1_combinatorial_cubes hd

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
        (∀ A ∈ maxMembers C, Aᶜ ∈ C))) :=
  ⟨theorem_1_2_part1 hd, theorem_1_2_part2 hd, fun _ hK => theorem_1_2_part3 hd hK,
    fun C h1 h2 h3 => theorem_1_2_part4 hd C h1 h2 h3⟩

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
    (OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K) :=
  theorem_1_3_lifting hK π hπ hWpos hFpos hA hlift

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
      (OrdinaryHadwiger Q → OrdinaryHadwiger A → OrdinaryHadwiger K)) := by
  have h52 := lemma_5_2_normal_fan hk hkd hPoly hBody hnotri π σ hπσ hvp
  exact ⟨h52.1, h52.2.1, h52.2.2.1, h52.2.2.2.1,
    fun q₀ hq₀ hdimA => theorem_1_4_part1 hk hkd hPoly hBody hnotri π σ hπσ hvp hq₀ hdimA⟩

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
    (d - k ≤ 2 → ¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (d - 2)) :=
  theorem_1_4_part2 hk hkd hPoly hBody hnotri φ hlin hbin σ hπσ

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
        illuminationNumber K ≤ 3 * 2 ^ (k + r - 2) ∧ ¬ IsParallelotope K)) :=
  theorem_1_4_part3_boxes hk hr hQ f hf_nn hf_nz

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
          2 ^ ((d - k) - maxCornerInc f (fun j => if q j then 1 else 0)) :=
  theorem_1_4_part3_box_shear hk hkd hPoly hBody hnotri π σ hπσ hQ hvp hq₀ hpar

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
        K = Q ×ˢ {x : Fin r → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) (L i)}) :=
  theorem_1_5_part1 hk hr hK hab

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
        illuminationNumber K = (2 ^ r - 2 ^ (r - a)) * illuminationNumber (Prod.fst '' K)) :=
  ⟨fun _ hK hab => (lemma_6_1_var_lift hk hr hK hab).2.1,
    (theorem_1_5_part2 hk hr).1, (theorem_1_5_part2 hk hr).2⟩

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
        (∀ v : Fin d → ℝ, v ≠ 0 → 2 ≤ (Finset.univ.filter fun j : Fin m => 0 < n j v).card)) :=
  theorem_1_5_part3 hd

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
    (OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K) :=
  corollary_4_4_part1_minkowski π hπ hWpos hFpos hA hBcomp hBconv hBne hK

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
      OrdinaryHadwiger K) :=
  corollary_4_4_part2_chords hK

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
      illuminationNumber K < 2 ^ Module.finrank ℝ E) :=
  corollary_4_4_part3_zonotope_lift hK π hπ hWpos hFpos hm v hnp hspan hnonopp

/-- Corollary 5.3: For any `d : ℕ` and `K ⊆ ℝ^d` built by `IteratedAffineBundle K` (starting from
a convex body of dimension `≥ 1` satisfying `OrdinaryHadwiger` and iterating affine-interval
bundles with widths nonnegative on the previous body and positive somewhere, up to affine
equivalence): `K` is a convex body satisfying `OrdinaryHadwiger K`. -/
theorem cor_5_3 {d : ℕ} {K : Set (Fin d → ℝ)} (h : IteratedAffineBundle K) :
    IsConvexBody K ∧ OrdinaryHadwiger K :=
  corollary_5_3_iterated_bundles h

/-- Lemma 2.1: Matching versus common vertex dichotomy for combinatorial `d`-cubes. -/
theorem lem_2_1 {d : ℕ} (hd : 2 ≤ d) {P : Set (Fin d → ℝ)} (hP : IsCombinatorialCube P) :
    illuminationNumber P ≤ 2 ^ (d - 1) ∨ ∃ c : Fin d → Fin d → ℝ, HasCubeNormalForm P c :=
  lemma_2_1_dichotomy hd hP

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
      minDirSubsetCover (arrowOf c) = indepSetCount (arrowOf c)) :=
  ⟨lemma_2_2_cube_cover hd hP hc,
    fun _ hsub => minDirSubsetCover_anti hsub,
    fun _ _ hind hcov => eq_of_dirSubsetCovers_indep hind hcov,
    indepSetCount_le_minDirSubsetCover (fun _ h => h.1 rfl),
    minDirSubsetCover_eq_indepSetCount_of_acyclic (fun _ h => h.1 rfl)⟩

/-- Lemma 3.1: For `d ≥ 1` and a normalized anti-blocking convex body `K ⊆ [0, 1]^d`:
for nonnegative `y`, `y ∈ K ↔ polarGauge K y ≤ 1`; for any `y`,
`y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1`;
`I(K) = minABSignCover K`; and `|presentCorners K| ≤ I(K)`. -/
theorem lem_3_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsNormalizedAntiBlocking K) :
    (∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i) → (y ∈ K ↔ polarGauge K y ≤ 1)) ∧
    (∀ y : Fin d → ℝ, y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1) ∧
    illuminationNumber K = minABSignCover K ∧
    (presentCorners K).card ≤ illuminationNumber K :=
  lemma_3_1_ab_criterion hd hK

/-- Lemma 4.1: Uniform tilt lemma. -/
theorem lem_4_1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K)
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hWpos : 0 < Module.finrank ℝ (LinearMap.ker π))
    (hFpos : 0 < Module.finrank ℝ F)
    {A : Set (LinearMap.ker π)} (hA : IsConvexBody A)
    (hlift : SubspaceNormalLift K (LinearMap.ker π) A) :
    let W := LinearMap.ker π
    let Q : Set F := π '' K
    IsConvexBody Q ∧
    illuminationNumber K ≤ illuminationNumber (A ×ˢ Q) ∧
    illuminationNumber (A ×ˢ Q) ≤ illuminationNumber A * illuminationNumber Q ∧
    ∀ (σ : F →ₗ[ℝ] E), π.comp σ = LinearMap.id →
      ∀ (X : Set E), X ⊆ frontier K → IsCompact X →
        ∀ (a : E → W),
          (∀ x ∈ X, a x ∈ A ∧ ∀ n ∈ normalCone K x, n.comp W.subtype ∈ normalCone A (a x)) →
          ∀ (D : Finset (W × F)),
            IlluminatesSet (A ×ˢ Q) D (closure ((fun x => (a x, π x)) '' X)) →
            ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
              IlluminatesSet K (D.image fun p => p.1.1 + ε • σ p.2) X :=
  lemma_4_1_uniform_tilt hK π hπ hWpos hFpos hA hlift

/-- Lemma 4.2: One non-opposing direction and parallelotope rigidity. -/
theorem lem_4_2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K) (hdim : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : NonOpposingDir K e)
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = Submodule.span ℝ {e}) :
    let Q : Set F := π '' K
    IsConvexBody Q ∧
    illuminationNumber K ≤ 2 * illuminationNumber Q ∧
    (∀ (σ : F →ₗ[ℝ] E), π.comp σ = LinearMap.id →
      ∀ (X : Set E), X ⊆ frontier K → IsCompact X →
        ∀ (D : Finset F), IlluminatesSet Q D (π '' X) →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            IlluminatesSet K
              (D.image (fun v => e + ε • σ v) ∪ D.image (fun v => -e + ε • σ v)) X) ∧
    (IsParallelotope Q →
      illuminationNumber K ≤ 2 ^ Module.finrank ℝ E - 1 ∨ IsParallelotope K) :=
  lemma_4_2_one_dir hK hdim he π hπ hker

/-- Lemma 4.3: Missing-corner orthant saving. -/
theorem lem_4_3 {r : ℕ} (hr : 1 ≤ r)
    {B : Set (Fin r → ℝ)} (hB : IsConvexBody B)
    (hsub : B ⊆ unitCube r)
    (hlo : ∀ i : Fin r, ∃ x ∈ B, x i = 0)
    (hhi : ∀ i : Fin r, ∃ x ∈ B, x i = 1)
    (horth : ∀ x ∈ frontier B, ∃ σ : Fin r → Bool, ∀ n ∈ normalCone B x, ∀ i : Fin r,
      if σ i then 0 ≤ n (Pi.single i 1) else n (Pi.single i 1) ≤ 0) :
    illuminationNumber B ≤ 2 ^ r ∧
    (illuminationNumber B = 2 ^ r ↔ B = unitCube r) :=
  lemma_4_3_orthant_saving hr hB hsub hlo hhi horth

/-- Lemma 5.1: Zonotope characterization from centrally symmetric 2-faces. -/
theorem lem_5_1 {k : ℕ} (hk : 1 ≤ k)
    {Q : Set (Fin k → ℝ)} (hPoly : IsPolytope Q) (hBody : IsConvexBody Q)
    (hsym : ∀ F, IsTwoFace Q F → IsCentrallySymmetric F) :
    ∃ (c : Fin k → ℝ) (m : ℕ) (g : Fin m → (Fin k → ℝ)),
      PairwiseNonparallel g ∧
      (∀ j : Fin m, ∃ e, IsEdge Q e ∧ ∃ a ∈ e, ∃ b ∈ e, b - a = g j) ∧
      Q = (fun x => c + x) '' zonotopeFrom g :=
  lemma_5_1_zonotope hk hPoly hBody hsym

/-- Lemma 5.2: Normal-fan propagation without triangular 2-faces. -/
theorem lem_5_2 {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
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
      IsConvexBody (fiberInKer K π σ q₀) ∧
      SubspaceNormalLift K (LinearMap.ker π) (fiberInKer K π σ q₀)) :=
  lemma_5_2_normal_fan hk hkd hPoly hBody hnotri π σ hπσ hvp

/-- Lemma 6.1: Interior fibers and varying-list lifting. -/
theorem lem_6_1 {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hK : IsConvexBody K)
    (hab : HasAntiBlockingFibers K) :
    let Q := Prod.fst '' K
    IsConvexBody Q ∧
    (∀ (X : Set ((Fin k → ℝ) × (Fin r → ℝ))), X ⊆ K → IsCompact X →
      ∀ (N : ℕ) (Qj : Fin N → Set (Fin k → ℝ)) (vj : Fin N → Fin k → ℝ)
        (Lj : Fin N → Finset (Finset (Fin r))),
        (∀ j, Qj j ⊆ Q ∧ IsCompact (Qj j)) →
        (Prod.fst '' X ⊆ ⋃ j, Qj j) →
        (∀ j, ∀ q ∈ Qj j, Illuminates Q (vj j) q) →
        (∀ p ∈ X, ∃ j, p.1 ∈ Qj j ∧ ∃ T ∈ Lj j, IsAdmissibleSign K p.1 p.2 T) →
        minLights K X ≤ ∑ j, (Lj j).card) ∧
    illuminationNumber K ≤ 2 ^ r * illuminationNumber Q :=
  lemma_6_1_var_lift hk hr hK hab

end CubeIllumination.Paper
