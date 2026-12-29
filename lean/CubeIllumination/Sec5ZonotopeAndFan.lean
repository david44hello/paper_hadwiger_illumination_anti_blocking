-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic
public import CubeIllumination.Sec4Lifting
public import CubeIllumination.Sec5Boxes
import Mathlib.Tactic

/-!
# Section 5 (Geometry): Zonotope Characterization, Normal-Fan Propagation, and Theorem 1.4(1)–(2)

Proves:
- Lemma 5.1 (`lemma_5_1_zonotope`): every `k`-polytope all of whose 2-faces are centrally
  symmetric is a translate of a zonotope `∑_{j=1}^m [0, g_j]` of pairwise nonparallel edge vectors.
- Lemma 5.2 (`lemma_5_2_normal_fan`): vertex-preserving projection of a `d`-polytope without
  triangular 2-faces preserves triangle-freeness, normal fans, and direction spaces of vertex
  fibers, and yields `SubspaceNormalLift` when one vertex fiber has dimension `r = d - k`.
- Theorem 1.4(1) (`theorem_1_4_part1`) and Theorem 1.4(2) (`theorem_1_4_part2`): binary-height
  cube projection, affine support dependence, and `r ≤ 2` bound `3 * 2^(d - 2)`.
- Final part of Theorem 1.4(3) (`theorem_1_4_part3_box_shear`): triangle-free polytope over
  `[0, 1]^k` with a parallelotope corner fiber is affinely equivalent to a positive affine-width box.
-/

open Set Finset
open scoped BigOperators Classical Topology

@[expose] public section

namespace CubeIllumination

section Auxiliary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma affine_origin (f : E →ᵃ[ℝ] F) (x : E) :
    f x = f.linear x + f 0 := by
  have h := f.map_vadd (0 : E) x
  simpa [vadd_eq_add] using h

private lemma affine_mix (f : E →ᵃ[ℝ] F) (x y : E)
    (a b : ℝ) (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  calc
    f (a • x + b • y) =
        a • f.linear x + b • f.linear y + (a + b) • f 0 := by
      rw [affine_origin f (a • x + b • y), map_add, map_smul, map_smul,
        hab, one_smul]
    _ = a • f x + b • f y := by
      rw [affine_origin f x, affine_origin f y, add_smul, smul_add, smul_add]
      abel

private lemma convex_affine_preimage_aux {S : Set F} (hS : Convex ℝ S)
    (f : E →ᵃ[ℝ] F) :
    Convex ℝ (f ⁻¹' S) := by
  intro x hx y hy a b ha hb hab
  change f (a • x + b • y) ∈ S
  rw [affine_mix f x y a b hab]
  exact hS hx hy ha hb hab

private lemma convex_affine_image_aux {S : Set E} (hS : Convex ℝ S)
    (f : E →ᵃ[ℝ] F) :
    Convex ℝ (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨_, hS hx hy ha hb hab, affine_mix f x y a b hab⟩

private lemma poly_affine_image {S : Set E} (hS : IsPolytope S)
    (f : E →ᵃ[ℝ] F) : IsPolytope (f '' S) := by
  obtain ⟨T, rfl⟩ := hS
  refine ⟨T.image f, ?_⟩
  rw [Finset.coe_image]
  apply Set.Subset.antisymm
  · have h : convexHull ℝ (T : Set E) ⊆
        f ⁻¹' convexHull ℝ (f '' (T : Set E)) := by
      apply convexHull_min
      · intro x hx
        exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
      · exact convex_affine_preimage_aux (convex_convexHull ℝ _) f
    rintro _ ⟨x, hx, rfl⟩
    exact h hx
  · apply convexHull_min
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, subset_convexHull ℝ _ hx, rfl⟩
    · exact convex_affine_image_aux (convex_convexHull ℝ _) f

private lemma poly_linear_image {S : Set E} (hS : IsPolytope S)
    (f : E →ₗ[ℝ] F) : IsPolytope (f '' S) :=
  poly_affine_image hS f.toAffineMap

private lemma right_inverse_apply (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) (q : F) :
    π (σ q) = q := by
  exact DFunLike.congr_fun hπσ q

private lemma surj_of_split (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) : Function.Surjective π := by
  intro q
  exact ⟨σ q, right_inverse_apply π σ hπσ q⟩

private noncomputable def residual (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) : E →ₗ[ℝ] LinearMap.ker π :=
  (LinearMap.id - σ.comp π).codRestrict (LinearMap.ker π) (by
    intro x
    change π (x - σ (π x)) = 0
    rw [map_sub, right_inverse_apply π σ hπσ, sub_self])

private lemma residual_val (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) (x : E) :
    (residual π σ hπσ x).1 = x - σ (π x) := rfl

private lemma residual_reconstruct (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) (x : E) :
    σ (π x) + (residual π σ hπσ x).1 = x := by
  rw [residual_val]
  abel

private lemma residual_mk (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) (q : F) (u : LinearMap.ker π) :
    residual π σ hπσ (σ q + u.1) = u := by
  apply Subtype.ext
  rw [residual_val, map_add, right_inverse_apply π σ hπσ,
    show π u.1 = 0 from u.2, add_zero]
  abel

private lemma residual_mem {K : Set E}
    (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) {x : E} (hx : x ∈ K) :
    residual π σ hπσ x ∈ fiberInKer K π σ (π x) := by
  change σ (π x) + (residual π σ hπσ x).1 ∈ K
  rwa [residual_reconstruct]

private lemma fiber_nonempty {K : Set E}
    (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) {q : F} (hq : q ∈ π '' K) :
    (fiberInKer K π σ q).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact ⟨_, residual_mem π σ hπσ hx⟩

private lemma fiber_convex {K : Set E} (hK : Convex ℝ K)
    (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E) (q : F) :
    Convex ℝ (fiberInKer K π σ q) := by
  intro u hu v hv a b ha hb hab
  have h := hK (show σ q + u.1 ∈ K from hu)
    (show σ q + v.1 ∈ K from hv) ha hb hab
  change σ q + (a • u.1 + b • v.1) ∈ K
  have he : a • (σ q + u.1) + b • (σ q + v.1) =
      σ q + (a • u.1 + b • v.1) := by
    calc
      _ = (a + b) • σ q + (a • u.1 + b • v.1) := by
        rw [add_smul, smul_add, smul_add]
        abel
      _ = _ := by rw [hab, one_smul]
  rwa [he] at h

private lemma image_convexBody [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K)
    (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id) :
    IsConvexBody (π '' K) := by
  refine ⟨convex_affine_image_aux hK.convex π.toAffineMap,
    hK.isCompact.image π.continuous_of_finiteDimensional, ?_⟩
  obtain ⟨x, hx⟩ := hK.interior_nonempty
  let g : F → E := fun y => x + σ (y - π x)
  have hg : Continuous g := by
    exact continuous_const.add
      (σ.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have ho : IsOpen (g ⁻¹' interior K) := isOpen_interior.preimage hg
  have hm : π x ∈ g ⁻¹' interior K := by
    change x + σ (π x - π x) ∈ interior K
    simpa using hx
  have hs : g ⁻¹' interior K ⊆ π '' K := by
    intro y hy
    refine ⟨g y, interior_subset hy, ?_⟩
    change π (x + σ (y - π x)) = y
    rw [map_add, right_inverse_apply π σ hπσ]
    abel
  exact ⟨π x, interior_maximal hs ho hm⟩

private lemma ker_dimension {d k : ℕ}
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hπ : Function.Surjective π) :
    Module.finrank ℝ (LinearMap.ker π) = d - k := by
  have h := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ] at h
  simp at h
  omega

private lemma cone_at_mixture {S : Set E} {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    normalCone S (a • x + b • y) = normalCone S x ∩ normalCone S y := by
  ext n
  constructor
  · intro hn
    have h₁ := hn x hx
    have h₂ := hn y hy
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₁ h₂
    have he : n x = n y := by
      rcases lt_trichotomy (n x) (n y) with h | h | h
      · have h' := mul_lt_mul_of_pos_left h ha
        nlinarith [congrArg (fun t : ℝ => t * n y) hab]
      · exact h
      · have h' := mul_lt_mul_of_pos_left h hb
        nlinarith [congrArg (fun t : ℝ => t * n x) hab]
    have hval : n (a • x + b • y) = n x := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← he, ← add_mul, hab, one_mul]
    constructor
    · intro z hz
      exact (hn z hz).trans_eq hval
    · intro z hz
      exact (hn z hz).trans_eq (hval.trans he)
  · rintro ⟨hnx, hny⟩ z hz
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      n z = a * n z + b * n z := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hnx z hz) ha.le)
        (mul_le_mul_of_nonneg_left (hny z hz) hb.le)

private lemma vertex_cones_generate_fan [FiniteDimensional ℝ E]
    {S T : Set E} (hS : IsPolytope S) (hT : Convex ℝ T)
    (h : vertexNormalCones S ⊆ vertexNormalCones T) :
    normalFan S ⊆ normalFan T := by
  let D := {x ∈ S | ∃ y ∈ T, normalCone T y = normalCone S x}
  have hD : Convex ℝ D := by
    rintro x ⟨hx, u, hu, heu⟩ y ⟨hy, v, hv, hev⟩ a b ha hb hab
    rcases ha.eq_or_lt with hzero | ha'
    · have ha0 : a = 0 := hzero.symm
      have hb' : b = 1 := by linarith
      simpa [ha0, hb'] using
        (show y ∈ D from ⟨hy, v, hv, hev⟩)
    rcases hb.eq_or_lt with hzero | hb'
    · have hb0 : b = 0 := hzero.symm
      have ha' : a = 1 := by linarith
      simpa [hb0, ha'] using
        (show x ∈ D from ⟨hx, u, hu, heu⟩)
    refine ⟨hS.convex hx hy ha hb hab, _, hT hu hv ha hb hab, ?_⟩
    rw [cone_at_mixture hu hv ha' hb' hab, cone_at_mixture hx hy ha' hb' hab,
      heu, hev]
  have hs : S.extremePoints ℝ ⊆ D := by
    intro x hx
    obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
    exact ⟨hx.1, y, hy.1, he⟩
  have hall : S ⊆ D := by
    have hh := convexHull_min hs hD
    rwa [hS.convexHull_extremePoints] at hh
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := (hall hx).2
  exact ⟨y, hy, he⟩

private lemma fan_eq_of_vertex_cones [FiniteDimensional ℝ E]
    {S T : Set E} (hS : IsPolytope S) (hT : IsPolytope T)
    (h : vertexNormalCones S = vertexNormalCones T) :
    normalFan S = normalFan T := by
  exact Set.Subset.antisymm
    (vertex_cones_generate_fan hS hT.convex h.le)
    (vertex_cones_generate_fan hT hS.convex h.ge)

private lemma cone_contained_in_vertex_cone [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsPolytope K) {x : E} (hx : x ∈ K) :
    ∃ v ∈ K.extremePoints ℝ, normalCone K x ⊆ normalCone K v := by
  let S := {y ∈ K | ∃ v ∈ K.extremePoints ℝ, normalCone K y ⊆ normalCone K v}
  have hS : Convex ℝ S := by
    rintro y ⟨hy, v, hv, hnv⟩ z ⟨hz, w, hw, hnw⟩ a b ha hb hab
    rcases ha.eq_or_lt with hzero | ha'
    · have ha0 : a = 0 := hzero.symm
      have hb' : b = 1 := by linarith
      simpa [ha0, hb'] using
        (show z ∈ S from ⟨hz, w, hw, hnw⟩)
    rcases hb.eq_or_lt with hzero | hb'
    · have hb0 : b = 0 := hzero.symm
      have ha' : a = 1 := by linarith
      simpa [hb0, ha'] using
        (show y ∈ S from ⟨hy, v, hv, hnv⟩)
    refine ⟨hK.convex hy hz ha hb hab, v, hv, ?_⟩
    rw [cone_at_mixture hy hz ha' hb' hab]
    exact fun _ hn => hnv hn.1
  have hsub : K.extremePoints ℝ ⊆ S := by
    intro v hv
    exact ⟨hv.1, v, hv, Set.Subset.rfl⟩
  have hall := convexHull_min hsub hS
  rw [hK.convexHull_extremePoints] at hall
  exact (hall hx).2

private lemma fan_lift [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ)
    {A : Set (LinearMap.ker π)}
    (hfan : ∀ q ∈ (π '' K).extremePoints ℝ,
      normalFan (fiberInKer K π σ q) = normalFan A) :
    SubspaceNormalLift K (LinearMap.ker π) A := by
  intro x hx
  obtain ⟨v, hv, hsub⟩ :=
    cone_contained_in_vertex_cone hPoly (hBody.frontier_subset hx)
  let u := residual π σ hπσ v
  have hu : u ∈ fiberInKer K π σ (π v) := residual_mem π σ hπσ hv.1
  have hm : normalCone (fiberInKer K π σ (π v)) u ∈ normalFan A := by
    rw [← hfan (π v) (hvp v hv)]
    exact ⟨u, hu, rfl⟩
  obtain ⟨a, ha, hea⟩ := hm
  dsimp only at hea
  refine ⟨a, ha, ?_⟩
  intro n hn
  rw [hea]
  intro y hy
  have hny := hsub hn (σ (π v) + y.1) hy
  have hnu := congrArg n (residual_reconstruct π σ hπσ v)
  change n (σ (π v) + u.1) = n v at hnu
  rw [map_add] at hny hnu
  change n y.1 ≤ n u.1
  linarith

private lemma span_le_of_differences {S : Set E} {W : Submodule ℝ E}
    (h : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ W) :
    vectorSpan ℝ S ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

private lemma annihilator_separation [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) {x : E} (hx : x ∉ W) :
    ∃ l : E →ₗ[ℝ] ℝ, (∀ w ∈ W, l w = 0) ∧ 0 < l x := by
  obtain ⟨f, c, hf, hc⟩ :=
    geometric_hahn_banach_closed_point W.convex W.isClosed_of_finiteDimensional hx
  have hc0 : 0 < c := by simpa using hf 0 W.zero_mem
  refine ⟨f.toLinearMap, ?_, hc0.trans hc⟩
  intro w hw
  change f w = 0
  by_contra hn
  have ht := hf ((c / f w) • w) (W.smul_mem _ hw)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at ht
  exact (lt_irrefl _ ht)

private lemma fan_span_le [FiniteDimensional ℝ E]
    {S T : Set E} (hT : T.Nonempty) (hfan : normalFan T ⊆ normalFan S) :
    vectorSpan ℝ S ≤ vectorSpan ℝ T := by
  apply span_le_of_differences
  intro x hx y hy
  by_contra hxy
  obtain ⟨l, hl, hp⟩ := annihilator_separation (vectorSpan ℝ T) hxy
  obtain ⟨z, hz⟩ := hT
  have hconst : ∀ w ∈ T, l w = l z := by
    intro w hw
    have hh := hl (w - z) (vsub_mem_vectorSpan ℝ hw hz)
    rwa [map_sub, sub_eq_zero] at hh
  have hlz : l ∈ normalCone T z := fun w hw => (hconst w hw).le
  have hneg : -l ∈ normalCone T z := by
    intro w hw
    change -l w ≤ -l z
    rw [hconst w hw]
  obtain ⟨u, hu, heu⟩ := hfan ⟨z, hz, rfl⟩
  dsimp only at heu
  have hpu : l ∈ normalCone S u := by rwa [heu]
  have hnu : -l ∈ normalCone S u := by rwa [heu]
  have h₁ := hpu x hx
  have h₂ := hnu y hy
  change -l y ≤ -l u at h₂
  rw [map_sub] at hp
  linarith

private lemma fan_span_eq [FiniteDimensional ℝ E]
    {S T : Set E} (hS : S.Nonempty) (hT : T.Nonempty)
    (hfan : normalFan S = normalFan T) :
    vectorSpan ℝ S = vectorSpan ℝ T :=
  le_antisymm (fan_span_le hT hfan.ge) (fan_span_le hS hfan.le)

private lemma interior_step {S : Set E} {x : E} (hx : x ∈ interior S) (v : E) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ S := by
  let g : ℝ → E := fun t => x + t • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen (g ⁻¹' interior S) := isOpen_interior.preimage hg
  have hz : (0 : ℝ) ∈ g ⁻¹' interior S := by simpa [g] using hx
  have hn : Set.Ioi (0 : ℝ) ∩ (g ⁻¹' interior S) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz))
  obtain ⟨t, ht, ht'⟩ := Filter.nonempty_of_mem hn
  exact ⟨t, ht, interior_subset ht'⟩

private lemma body_span_top {S : Set E} (hS : IsConvexBody S) :
    vectorSpan ℝ S = ⊤ := by
  obtain ⟨x, hx⟩ := hS.interior_nonempty
  apply top_unique
  intro v _
  obtain ⟨t, ht, htv⟩ := interior_step hx v
  have hm : (x + t • v) - x ∈ vectorSpan ℝ S :=
    vsub_mem_vectorSpan ℝ htv (interior_subset hx)
  have he : (x + t • v) - x = t • v := by abel
  rw [he] at hm
  have hi := (vectorSpan ℝ S).smul_mem t⁻¹ hm
  rwa [inv_smul_smul₀ ht.ne'] at hi

private lemma body_affineDim [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsConvexBody S) : affineDim S = Module.finrank ℝ E := by
  unfold affineDim
  rw [body_span_top hS]
  simp

private lemma full_dimensional_body [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsPolytope S) (hne : S.Nonempty)
    (hd : affineDim S = Module.finrank ℝ E) : IsConvexBody S := by
  have htop : vectorSpan ℝ S = ⊤ :=
    Submodule.eq_top_of_finrank_eq hd
  obtain ⟨x₀, hx₀⟩ := hne
  let T : Set E := {v | x₀ + v ∈ S}
  have hspanT : Submodule.span ℝ T = ⊤ := by
    apply top_unique
    rw [← htop]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : x - x₀ ∈ T := by change x₀ + (x - x₀) ∈ S; simpa using hx
    have h2 : y - x₀ ∈ T := by change x₀ + (y - x₀) ∈ S; simpa using hy
    have he : x - y = (x - x₀) - (y - x₀) := by abel
    change x - y ∈ Submodule.span ℝ T
    rw [he]
    exact Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
  obtain ⟨I, hIT, hspanI, hindI⟩ := exists_linearIndependent ℝ T
  rw [hspanT] at hspanI
  let b : Module.Basis I ℝ E := Module.Basis.mk hindI (by rw [Subtype.range_coe]; exact hspanI.ge)
  have : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let n := Fintype.card I
  let e : (I → ℝ) ≃ₗ[ℝ] E := b.equivFun.symm
  let U : Set (I → ℝ) := {c | (∀ i, 0 < c i) ∧ ∑ i, c i < 1}
  have hUopen : IsOpen U := by
    have h1 : IsOpen {c : I → ℝ | ∀ i, 0 < c i} := by
      have : {c : I → ℝ | ∀ i, 0 < c i} = ⋂ i : I, {c : I → ℝ | 0 < c i} := by ext c; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have h2 : IsOpen {c : I → ℝ | ∑ i : I, c i < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have hUne : U.Nonempty := by
    refine ⟨fun _ => (1 : ℝ) / (2 * ((n : ℝ) + 1)), fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [mul_one_div, div_lt_one hpos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : (I → ℝ) → E := fun c => x₀ + e c
  have hgopen : IsOpen (g '' U) := by
    let he : (I → ℝ) ≃ₜ E := (e.toContinuousLinearEquiv).toHomeomorph
    have : g '' U = (fun y => x₀ + y) '' (he '' U) := by
      ext y; constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨e c, ⟨c, hc, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
    rw [this]
    exact (Homeomorph.addLeft x₀).isOpenMap _ (he.isOpenMap _ hUopen)
  have hgsub : g '' U ⊆ S := by
    rintro _ ⟨c, ⟨hcpos, hcsum⟩, rfl⟩
    have hcomb : (1 - ∑ i : I, c i) • x₀ + ∑ i : I, c i • (x₀ + b i) = g c := by
      have h1 : ∑ i : I, c i • (x₀ + b i) = (∑ i : I, c i) • x₀ + ∑ i : I, c i • b i := by
        simp_rw [smul_add, Finset.sum_add_distrib, Finset.sum_smul]
      have h2 : e c = ∑ i : I, c i • b i := by
        simp [e, Module.Basis.equivFun_symm_apply]
      rw [h1, ← h2, sub_smul, one_smul]
      dsimp [g]; abel
    rw [← hcomb]
    have hsum1 : (1 - ∑ i : I, c i) + ∑ i : I, c i = 1 := by ring
    let f : Option I → ℝ := fun o => Option.elim o (1 - ∑ i : I, c i) c
    let pts : Option I → E := fun o => Option.elim o x₀ (fun i => x₀ + b i)
    have hfnn : ∀ o ∈ (Finset.univ : Finset (Option I)), 0 ≤ f o := by
      rintro (_ | i) _
      · exact sub_nonneg.mpr hcsum.le
      · exact (hcpos i).le
    have hfsum : ∑ o : Option I, f o = 1 := by
      rw [Fintype.sum_option]; exact hsum1
    have hpts : ∀ o ∈ (Finset.univ : Finset (Option I)), pts o ∈ S := by
      rintro (_ | i) _
      · exact hx₀
      · show x₀ + b i ∈ S
        have hbi : b i = i.1 := by simp [b]
        rw [hbi]; exact hIT i.2
    have hmem := hS.convex.sum_mem hfnn hfsum hpts
    rwa [Fintype.sum_option] at hmem
  obtain ⟨c₀, hc₀⟩ := hUne
  exact ⟨hS.convex, hS.isCompact, ⟨g c₀, interior_maximal hgsub hgopen ⟨c₀, hc₀, rfl⟩⟩⟩

private lemma extreme_left_aux {S : Set E} {x y z : E}
    (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S) (hz : z ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (he : a • y + b • z = x) : y = x := by
  have hm : x ∈ openSegment ℝ y z := ⟨a, b, ha, hb, hab, he⟩
  have h := hx.2 hy hz hm
  grind

private lemma extreme_of_left_aux {S : Set E} {x : E} (hx : x ∈ S)
    (h : ∀ y ∈ S, ∀ z ∈ S, ∀ a b : ℝ, 0 < a → 0 < b →
      a + b = 1 → a • y + b • z = x → y = x) :
    x ∈ S.extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro y hy z hz hm
  obtain ⟨a, b, ha, hb, hab, he⟩ := hm
  have hyx := h y hy z hz a b ha hb hab he
  have hzx := h z hz y hy b a hb ha (by linarith) (by rw [add_comm, he])
  grind

private lemma vertex_fiber_polytope [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsPolytope K)
    (π : E →ₗ[ℝ] F) (σ : F →ₗ[ℝ] E)
    (hπσ : π.comp σ = LinearMap.id)
    {q : F} (hq : q ∈ (π '' K).extremePoints ℝ) :
    IsPolytope (fiberInKer K π σ q) := by
  let R := residual π σ hπσ
  let V := hK.extremePoints_finite.toFinset.filter fun v => π v = q
  let H := convexHull ℝ ((V.image R : Finset (LinearMap.ker π)) :
    Set (LinearMap.ker π))
  have hV : ∀ v, v ∈ V ↔ v ∈ K.extremePoints ℝ ∧ π v = q := by
    intro v
    simp [V]
  have hH : Convex ℝ H := convex_convexHull ℝ _
  let D := {x ∈ K | π x = q → R x ∈ H}
  have hD : Convex ℝ D := by
    rintro x ⟨hx, hRx⟩ y ⟨hy, hRy⟩ a b ha hb hab
    refine ⟨hK.convex hx hy ha hb hab, ?_⟩
    intro he
    rcases ha.eq_or_lt with hzero | ha'
    · have ha0 : a = 0 := hzero.symm
      have hb' : b = 1 := by linarith
      simp only [ha0, hb', zero_smul, one_smul, zero_add] at he ⊢
      exact hRy he
    rcases hb.eq_or_lt with hzero | hb'
    · have hb0 : b = 0 := hzero.symm
      have ha' : a = 1 := by linarith
      simp only [hb0, ha', zero_smul, one_smul, add_zero] at he ⊢
      exact hRx he
    rw [map_add, map_smul, map_smul] at he
    have hxq := extreme_left_aux hq
      (show π x ∈ π '' K from ⟨x, hx, rfl⟩)
      (show π y ∈ π '' K from ⟨y, hy, rfl⟩) ha' hb' hab he
    have hyq := extreme_left_aux hq
      (show π y ∈ π '' K from ⟨y, hy, rfl⟩)
      (show π x ∈ π '' K from ⟨x, hx, rfl⟩) hb' ha' (by linarith)
      (by rw [add_comm, he])
    rw [map_add, map_smul, map_smul]
    exact hH (hRx hxq) (hRy hyq) ha hb hab
  have hsub : K.extremePoints ℝ ⊆ D := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    intro he
    apply subset_convexHull ℝ _
    exact Finset.mem_image.mpr ⟨v, (hV v).mpr ⟨hv, he⟩, rfl⟩
  have hall := convexHull_min hsub hD
  rw [hK.convexHull_extremePoints] at hall
  refine ⟨V.image R, Set.Subset.antisymm ?_ ?_⟩
  · intro u hu
    have he : π (σ q + u.1) = q := by
      rw [map_add, right_inverse_apply π σ hπσ, show π u.1 = 0 from u.2,
        add_zero]
    have hm := (hall (show σ q + u.1 ∈ K from hu)).2 he
    change residual π σ hπσ (σ q + u.1) ∈ H at hm
    rw [residual_mk] at hm
    exact hm
  · apply convexHull_min _ (fiber_convex hK.convex π σ q)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hv', he⟩ := (hV v).mp hv
    rw [← he]
    exact residual_mem π σ hπσ hv'.1

private noncomputable def translationAux (t : E) : E ≃ᵃ[ℝ] E where
  toEquiv :=
    { toFun := fun x => x + t
      invFun := fun x => x - t
      left_inv := fun x => add_sub_cancel_right x t
      right_inv := fun x => sub_add_cancel x t }
  linear := LinearEquiv.refl ℝ E
  map_vadd' := by
    intro x y
    change (_ + _) + t = _ + (_ + t)
    exact add_assoc _ _ _

private lemma translationAux_apply (t x : E) :
    translationAux t x = x + t := rfl

private lemma translate_extreme {K : Set E} (t : E) {v : E}
    (hv : v ∈ K.extremePoints ℝ) :
    v + t ∈ ((fun x => x + t) '' K).extremePoints ℝ := by
  apply extreme_of_left_aux (show v + t ∈ (fun x => x + t) '' K from ⟨v, hv.1, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab he
  have he' : a • y + b • z = v := by
    have hm : a • (y + t) + b • (z + t) =
        (a • y + b • z) + t := by
      calc
        _ = (a • y + b • z) + (a + b) • t := by
          rw [smul_add, smul_add, add_smul]
          abel
        _ = _ := by rw [hab, one_smul]
    rw [hm] at he
    exact add_right_cancel he
  rw [extreme_left_aux hv hy hz ha hb hab he']

private lemma translate_extreme_eq (t : E) (K : Set E) :
    ((fun x => x + t) '' K).extremePoints ℝ =
      (fun x => x + t) '' K.extremePoints ℝ := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    refine ⟨x, ?_, rfl⟩
    have h := translate_extreme (-t) hy
    have he : (fun z => z + -t) '' ((fun z => z + t) '' K) = K := by
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨z + t, ⟨z, hz, rfl⟩, by simp⟩
    rw [he] at h
    simpa using h
  · rintro _ ⟨v, hv, rfl⟩
    exact translate_extreme t hv

private lemma translate_span (t : E) (K : Set E) :
    vectorSpan ℝ ((fun x => x + t) '' K) = vectorSpan ℝ K := by
  apply le_antisymm
  · apply span_le_of_differences
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [add_sub_add_right_eq_sub]
    exact vsub_mem_vectorSpan ℝ hx hy
  · apply span_le_of_differences
    intro x hx y hy
    have hm : (x + t) - (y + t) ∈ vectorSpan ℝ ((fun z => z + t) '' K) :=
      vsub_mem_vectorSpan ℝ
        (show x + t ∈ (fun z => z + t) '' K from ⟨x, hx, rfl⟩)
        (show y + t ∈ (fun z => z + t) '' K from ⟨y, hy, rfl⟩)
    rwa [add_sub_add_right_eq_sub] at hm

private lemma translate_no_triangles {K : Set E}
    (hK : HasNoTriangularTwoFaces K) (t : E) :
    HasNoTriangularTwoFaces ((fun x => x + t) '' K) := by
  intro F hF
  obtain ⟨⟨⟨hsub, φ, hφ, he⟩, hne, hdim⟩, hcard⟩ := hF
  let G := (fun x => x + -t) '' F
  have hG : G ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsub hx
    simpa using hy
  apply hK G
  refine ⟨⟨⟨hG, φ.comp (translationAux t).toAffineMap, ?_, ?_⟩,
    hne.image _, ?_⟩, ?_⟩
  · intro x hx
    exact hφ (x + t) ⟨x, hx, rfl⟩
  · ext x
    constructor
    · intro hx
      refine ⟨hG hx, ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      rw [he] at hy
      change φ (y + -t + t) = 0
      simpa using hy.2
    · rintro ⟨hx, hh⟩
      change φ (x + t) = 0 at hh
      refine ⟨x + t, ?_, by simp⟩
      rw [he]
      exact ⟨⟨x, hx, rfl⟩, hh⟩
  · unfold affineDim G
    rw [translate_span]
    exact hdim
  · unfold G
    rw [translate_extreme_eq]
    have hinj : Function.Injective (fun x : E => x + -t) :=
      fun _ _ h => add_right_cancel h
    rw [Set.ncard_image_of_injective _ hinj]
    exact hcard

private lemma cube_corner_of_binary {k : ℕ} {x : Fin k → ℝ}
    (h : ∀ i, x i = 0 ∨ x i = 1) :
    x ∈ (unitCube k).extremePoints ℝ := by
  rw [unitCube_extremePoints_eq]
  refine ⟨fun i => decide (x i = 1), ?_⟩
  funext i
  rcases h i with hi | hi <;> simp [hi]

private lemma unitCube_ordinary {k : ℕ} (hk : 1 ≤ k) :
    OrdinaryHadwiger (unitCube k) := by
  have he : illuminationNumber (unitCube k) =
      2 ^ Module.finrank ℝ (Fin k → ℝ) := by
    simpa using unitCube_illuminationNumber hk
  exact ⟨he.le, ⟨fun _ => unitCube_isParallelotope k, fun _ => he⟩⟩

private lemma cube_hull_property {k : ℕ} {P : (Fin k → ℝ) → Prop}
    (hc : Convex ℝ {q | P q})
    (hv : ∀ q ∈ (unitCube k).extremePoints ℝ, P q) :
    ∀ q ∈ unitCube k, P q := by
  have hsub : (unitCube k).extremePoints ℝ ⊆ {q | P q} := hv
  have h := convexHull_min hsub hc
  rw [(unitCube_isPolytope k).convexHull_extremePoints] at h
  exact fun _ hq => h hq

private lemma affine_positive_on_cube {k : ℕ}
    (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hv : ∀ q ∈ (unitCube k).extremePoints ℝ, 0 < f q) :
    ∀ q ∈ unitCube k, 0 < f q := by
  apply cube_hull_property _ hv
  intro x hx y hy a b ha hb hab
  change 0 < f (a • x + b • y)
  change 0 < f x at hx
  change 0 < f y at hy
  rw [affine_mix f x y a b hab, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · have ha0 : a = 0 := h.symm
    have hb' : b = 1 := by linarith
    simpa [ha0, hb'] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

private lemma exists_linear_avoiding_nonzero [FiniteDimensional ℝ E]
    (S : Finset E) (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ w ∈ S, ℓ w ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ℓ₀, hℓ₀⟩ := ih fun w hw => hS w (Finset.mem_insert_of_mem hw)
    by_cases h0 : ℓ₀ a ≠ 0
    · refine ⟨ℓ₀, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact h0
      · exact hℓ₀ w hws
    · push Not at h0
      have ha_ne : a ≠ 0 := hS a (Finset.mem_insert_self a s)
      obtain ⟨ℓ₁, _, hℓ₁a⟩ := annihilator_separation (⊥ : Submodule ℝ E) (by simpa using ha_ne)
      let B : ℝ := 1 + ∑ u ∈ s, |ℓ₁ u| / |ℓ₀ u|
      have hBpos : 0 < B := by
        have hnn : 0 ≤ ∑ u ∈ s, |ℓ₁ u| / |ℓ₀ u| :=
          Finset.sum_nonneg fun u _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      let t : ℝ := B⁻¹
      have htpos : 0 < t := inv_pos.mpr hBpos
      refine ⟨ℓ₀ + t • ℓ₁, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hws
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0, zero_add]
        exact mul_ne_zero htpos.ne' hℓ₁a.ne'
      · have hw0 : 0 < |ℓ₀ w| := abs_pos.mpr (hℓ₀ w hws)
        have hle : |ℓ₁ w| / |ℓ₀ w| ≤ ∑ u ∈ s, |ℓ₁ u| / |ℓ₀ u| :=
          Finset.single_le_sum (f := fun u => |ℓ₁ u| / |ℓ₀ u|)
            (fun u _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hws
        have hlt : |ℓ₁ w| / |ℓ₀ w| < B := by linarith
        have hmul : |ℓ₁ w| < B * |ℓ₀ w| := (div_lt_iff₀ hw0).mp hlt
        have htmul : t * |ℓ₁ w| < |ℓ₀ w| := by
          have := mul_lt_mul_of_pos_left hmul htpos
          rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
        intro heq
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at heq
        have h1 : ℓ₀ w = -(t * ℓ₁ w) := eq_neg_of_add_eq_zero_left heq
        have h2 : |ℓ₀ w| = t * |ℓ₁ w| := by
          rw [h1, abs_neg, abs_mul, abs_of_pos htpos]
        linarith

private lemma exists_linear_in_open_cone_avoiding [FiniteDimensional ℝ E]
    (A S : Finset E) (ℓ₀ : E →ₗ[ℝ] ℝ)
    (hA : ∀ w ∈ A, 0 < ℓ₀ w) (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ w ∈ A, 0 < ℓ w) ∧ (∀ w ∈ S, ℓ w ≠ 0) := by
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_linear_avoiding_nonzero S hS
  let B : ℝ := 1 + (∑ u ∈ A, |ℓ₁ u| / ℓ₀ u) +
    (∑ u ∈ S, if ℓ₀ u = 0 then 0 else |ℓ₁ u| / |ℓ₀ u|)
  have hBpos : 0 < B := by
    have h1 : 0 ≤ ∑ u ∈ A, |ℓ₁ u| / ℓ₀ u :=
      Finset.sum_nonneg fun u hu => div_nonneg (abs_nonneg _) (hA u hu).le
    have h2 : 0 ≤ ∑ u ∈ S, if ℓ₀ u = 0 then 0 else |ℓ₁ u| / |ℓ₀ u| :=
      Finset.sum_nonneg fun u _ => by split_ifs; exact le_rfl; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  let t : ℝ := B⁻¹
  have htpos : 0 < t := inv_pos.mpr hBpos
  refine ⟨ℓ₀ + t • ℓ₁, fun w hw => ?_, fun w hw => ?_⟩
  · have hsum2 : 0 ≤ ∑ u ∈ S, if ℓ₀ u = 0 then 0 else |ℓ₁ u| / |ℓ₀ u| :=
      Finset.sum_nonneg fun u _ => by split_ifs; exact le_rfl; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hle : |ℓ₁ w| / ℓ₀ w ≤ ∑ u ∈ A, |ℓ₁ u| / ℓ₀ u :=
      Finset.single_le_sum (fun u hu => div_nonneg (abs_nonneg _) (hA u hu).le) hw
    have hlt : |ℓ₁ w| / ℓ₀ w < B := by linarith
    have hmul : |ℓ₁ w| < B * ℓ₀ w := (div_lt_iff₀ (hA w hw)).mp hlt
    have htmul : t * |ℓ₁ w| < ℓ₀ w := by
      have := mul_lt_mul_of_pos_left hmul htpos
      rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hneg : -(t * |ℓ₁ w|) ≤ t * ℓ₁ w := by
      have := neg_abs_le (ℓ₁ w)
      nlinarith
    linarith
  · by_cases h0 : ℓ₀ w = 0
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0, zero_add]
      exact mul_ne_zero htpos.ne' (hℓ₁ w hw)
    · have hsum1 : 0 ≤ ∑ u ∈ A, |ℓ₁ u| / ℓ₀ u :=
        Finset.sum_nonneg fun u hu => div_nonneg (abs_nonneg _) (hA u hu).le
      have hle : (if ℓ₀ w = 0 then 0 else |ℓ₁ w| / |ℓ₀ w|) ≤
          ∑ u ∈ S, if ℓ₀ u = 0 then 0 else |ℓ₁ u| / |ℓ₀ u| :=
        Finset.single_le_sum (f := fun u => if ℓ₀ u = 0 then 0 else |ℓ₁ u| / |ℓ₀ u|)
          (fun u _ => by split_ifs; exact le_rfl; exact div_nonneg (abs_nonneg _) (abs_nonneg _)) hw
      rw [ite_eq_right h0] at hle
      have hw0 : 0 < |ℓ₀ w| := abs_pos.mpr h0
      have hlt : |ℓ₁ w| / |ℓ₀ w| < B := by linarith
      have hmul : |ℓ₁ w| < B * |ℓ₀ w| := (div_lt_iff₀ hw0).mp hlt
      have htmul : t * |ℓ₁ w| < |ℓ₀ w| := by
        have := mul_lt_mul_of_pos_left hmul htpos
        rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
      intro heq
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at heq
      have h1 : ℓ₀ w = -(t * ℓ₁ w) := eq_neg_of_add_eq_zero_left heq
      have h2 : |ℓ₀ w| = t * |ℓ₁ w| := by
        rw [h1, abs_neg, abs_mul, abs_of_pos htpos]
      linarith

private lemma exposedFace_extremePoints [FiniteDimensional ℝ E]
    {P F : Set E} (hP : IsPolytope P) (hF : IsExposedFace P F) :
    F.extremePoints ℝ = F ∩ P.extremePoints ℝ ∧ IsPolytope F := by
  obtain ⟨hFP, φ, hφnn, hFeq⟩ := hF
  have hex : F.extremePoints ℝ = F ∩ P.extremePoints ℝ := by
    ext x; constructor
    · intro hx
      refine ⟨hx.1, hFP hx.1, fun y hy z hz hseg => ?_⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hφx : φ x = 0 := (hFeq ▸ hx.1).2
      have hφeq : a * φ y + b * φ z = 0 := by
        have := congrArg φ hcomb
        rw [affine_mix φ y z a b hab, smul_eq_mul, smul_eq_mul, hφx] at this
        exact this
      have hφy : φ y = 0 := by nlinarith [hφnn y hy, hφnn z hz]
      have hφz : φ z = 0 := by nlinarith [hφnn y hy, hφnn z hz]
      have hyF : y ∈ F := by rw [hFeq]; exact ⟨hy, hφy⟩
      have hzF : z ∈ F := by rw [hFeq]; exact ⟨hz, hφz⟩
      exact hx.2 hyF hzF ⟨a, b, ha, hb, hab, hcomb⟩
    · rintro ⟨hxF, hxP⟩
      exact ⟨hxF, fun y hy z hz hseg => hxP.2 (hFP hy) (hFP hz) hseg⟩
  have hFconv : Convex ℝ F := by
    intro x hx y hy a b ha hb hab
    rw [hFeq] at hx hy ⊢
    refine ⟨hP.convex hx.1 hy.1 ha hb hab, ?_⟩
    rw [affine_mix φ x y a b hab, hx.2, hy.2]; simp
  have hFclosed : IsClosed F := by
    rw [hFeq]
    have hcont : Continuous φ := φ.continuous_of_finiteDimensional
    exact hP.isCompact.isClosed.inter (isClosed_eq hcont continuous_const)
  have hFcomp : IsCompact F := hP.isCompact.of_isClosed_subset hFclosed hFP
  have hFfin : (F.extremePoints ℝ).Finite := by
    rw [hex]; exact hP.extremePoints_finite.subset Set.inter_subset_right
  have hFpoly : IsPolytope F := by
    refine ⟨hFfin.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    have hcl := closure_convexHull_extremePoints hFcomp hFconv
    have hchcomp : IsCompact (convexHull ℝ (F.extremePoints ℝ)) :=
      hFfin.isCompact_convexHull (𝕜 := ℝ)
    rw [← hchcomp.isClosed.closure_eq, hcl]
  exact ⟨hex, hFpoly⟩

private lemma isExposedFace_trans_of_isPolytope [FiniteDimensional ℝ E]
    {P H F : Set E} (hP : IsPolytope P)
    (hH : IsExposedFace P H) (hF : IsExposedFace H F) :
    IsExposedFace P F := by
  have ⟨hHP, φ, hφnn, hHeq⟩ := hH
  have ⟨hFH, ψ, hψnn, hFeq⟩ := hF
  let V := hP.extremePoints_finite.toFinset
  let Voff := V.filter fun v => v ∉ H
  have hφpos : ∀ v ∈ Voff, 0 < φ v := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hvP : v ∈ P := (hP.extremePoints_finite.mem_toFinset.mp hv'.1).1
    have hne : φ v ≠ 0 := fun h0 => hv'.2 (by rw [hHeq]; exact ⟨hvP, h0⟩)
    exact lt_of_le_of_ne (hφnn v hvP) (Ne.symm hne)
  let C : ℝ := 1 + ∑ v ∈ Voff, (|ψ v| + 1) / φ v
  have hCpos : 0 < C := by
    have hnn : 0 ≤ ∑ v ∈ Voff, (|ψ v| + 1) / φ v :=
      Finset.sum_nonneg fun v hv => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (hφpos v hv).le
    linarith
  let χ : E →ᵃ[ℝ] ℝ := C • φ + ψ
  have hχ_eval : ∀ x, χ x = C * φ x + ψ x := fun _ => rfl
  have hχ_vert : ∀ v ∈ P.extremePoints ℝ, 0 ≤ χ v ∧ (χ v = 0 ↔ v ∈ F) := by
    intro v hv
    by_cases hvH : v ∈ H
    · have hφ0 : φ v = 0 := (hHeq ▸ hvH).2
      rw [hχ_eval, hφ0, mul_zero, zero_add]
      refine ⟨hψnn v hvH, ?_⟩
      rw [hFeq]; exact ⟨fun h => ⟨hvH, h⟩, fun h => h.2⟩
    · have hvoff : v ∈ Voff := Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hv, hvH⟩
      have hle : (|ψ v| + 1) / φ v ≤ ∑ u ∈ Voff, (|ψ u| + 1) / φ u :=
        Finset.single_le_sum (f := fun u => (|ψ u| + 1) / φ u)
          (fun u hu => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (hφpos u hu).le) hvoff
      have hlt : (|ψ v| + 1) / φ v < C := by linarith
      have hmul : |ψ v| + 1 < C * φ v := (div_lt_iff₀ (hφpos v hvoff)).mp hlt
      have hpos : 0 < χ v := by
        rw [hχ_eval]
        have := neg_abs_le (ψ v)
        linarith
      exact ⟨hpos.le, ⟨fun h => absurd h hpos.ne', fun h => absurd (hFH h) hvH⟩⟩
  have hχnn : ∀ x ∈ P, 0 ≤ χ x := by
    have hc : Convex ℝ {x | 0 ≤ χ x} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ χ (a • x + b • y)
      rw [affine_mix χ x y a b hab, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hh := convexHull_min (fun v hv => (hχ_vert v hv).1) hc
    rw [hP.convexHull_extremePoints] at hh
    exact fun x hx => hh hx
  refine ⟨hFH.trans hHP, χ, hχnn, ?_⟩
  ext x; constructor
  · intro hx
    refine ⟨hHP (hFH hx), ?_⟩
    rw [hχ_eval]
    have h1 : φ x = 0 := (hHeq ▸ hFH hx).2
    have h2 : ψ x = 0 := (hFeq ▸ hx).2
    rw [h1, h2]; ring
  · rintro ⟨hxP, hχx⟩
    have hxH : x ∈ H := by
      rw [← hP.convexHull_extremePoints] at hxP
      obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxP
      have hFpoly := (exposedFace_extremePoints hP hH).2
      have hχz : ∀ i, w i > 0 → z i ∈ F := by
        intro i hi
        have hzero : χ (z i) = 0 := by
          have hsum_χ : ∑ j, w j * χ (z j) = 0 := by
            have h1 := congrArg χ hsum
            rw [hχx] at h1
            have haff : χ (∑ j, w j • z j) = ∑ j, w j * χ (z j) := by
              rw [affine_origin χ, map_sum]
              have hterm : ∀ j, w j * χ (z j) = w j * χ.linear (z j) + w j * χ 0 := fun j => by
                rw [affine_origin χ (z j)]; ring
              simp_rw [map_smul, smul_eq_mul, hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
                hw₁, one_mul]
            rw [haff] at h1; exact h1
          have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j * χ (z j) :=
            fun j _ => mul_nonneg (hw₀ j) (hχ_vert (z j) (hz j)).1
          have hzero_term := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_χ i (Finset.mem_univ i)
          exact (mul_eq_zero.mp hzero_term).resolve_left hi.ne'
        exact (hχ_vert (z i) (hz i)).2.mp hzero
      have hFconv : Convex ℝ F := (exposedFace_extremePoints hFpoly hF).2.convex
      have hmem : x ∈ F := by
        rw [← hsum]
        have hsub : ∀ i ∈ (Finset.univ.filter fun j => 0 < w j), z i ∈ F :=
          fun i hi => hχz i (Finset.mem_filter.mp hi).2
        have hsum_pos : ∑ i ∈ Finset.univ.filter (fun j => 0 < w j), w i = 1 := by
          rw [← hw₁]
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          have hle : w i ≤ 0 := not_lt.mp (by simpa using hi)
          exact le_antisymm hle (hw₀ i)
        have hsum_vec : ∑ i, w i • z i =
            ∑ i ∈ Finset.univ.filter (fun j => 0 < w j), w i • z i := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          have hle : w i ≤ 0 := not_lt.mp (by simpa using hi)
          rw [le_antisymm hle (hw₀ i), zero_smul]
        rw [hsum_vec]
        exact hFconv.sum_mem (fun i _ => hw₀ i) hsum_pos hsub
      exact hFH hmem
    have hφ0 : φ x = 0 := (hHeq ▸ hxH).2
    rw [hχ_eval, hφ0, mul_zero, zero_add] at hχx
    rw [hFeq]; exact ⟨hxH, hχx⟩

private lemma exists_strict_exposing_vertex [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ w ∈ P.extremePoints ℝ, w ≠ v → ℓ w < ℓ v := by
  let S : Finset E := hP.extremePoints_finite.toFinset.erase v
  let C : Set E := convexHull ℝ (S : Set E)
  have hCcomp : IsCompact C := S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hCconv : Convex ℝ C := convex_convexHull ℝ _
  have hvnot : v ∉ C := by
    intro hvC
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hvC
    have hpos : ∃ i, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw₀ i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos
    have hzi₀_ne : z i₀ ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp (hz i₀))).1
    have hzi₀_P : z i₀ ∈ P := (hP.extremePoints_finite.mem_toFinset.mp
      (Finset.mem_erase.mp (Finset.mem_coe.mp (hz i₀))).2).1
    by_cases hw1 : w i₀ = 1
    · have hrest : ∀ i, i ≠ i₀ → w i = 0 := by
        intro i hi
        have hle : w i₀ + w i ≤ ∑ j, w j := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₀, i}) (t := Finset.univ)
            (Finset.subset_univ _) (fun j _ _ => hw₀ j)
          rwa [Finset.sum_pair hi.symm] at this
        linarith [hw₀ i]
      have hveq : v = z i₀ := by
        rw [← hsum]
        calc ∑ i, w i • z i = w i₀ • z i₀ :=
              Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrest i hi, zero_smul])
                (fun h => absurd (Finset.mem_univ i₀) h)
          _ = z i₀ := by rw [hw1, one_smul]
      exact hzi₀_ne hveq.symm
    · have hwlt : w i₀ < 1 := lt_of_le_of_ne
        (by calc w i₀ ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw₀ i) (Finset.mem_univ i₀)
              _ = 1 := hw₁) hw1
      have h1m : 0 < 1 - w i₀ := sub_pos.mpr hwlt
      let y : E := (1 - w i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, w i • z i
      have hyP : y ∈ P := by
        have hsum_er : ∑ i ∈ Finset.univ.erase i₀, (1 - w i₀)⁻¹ * w i = 1 := by
          rw [← Finset.mul_sum]
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
          have : ∑ i ∈ Finset.univ.erase i₀, w i = 1 - w i₀ := by linarith
          rw [this, inv_mul_cancel₀ h1m.ne']
        have hy_eq : y = ∑ i ∈ Finset.univ.erase i₀, ((1 - w i₀)⁻¹ * w i) • z i := by
          dsimp [y]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
        rw [hy_eq]
        exact hP.convex.sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hw₀ i)) hsum_er
          fun i _ => (hP.extremePoints_finite.mem_toFinset.mp
            (Finset.mem_erase.mp (Finset.mem_coe.mp (hz i))).2).1
      have hcomb : w i₀ • z i₀ + (1 - w i₀) • y = v := by
        have hsum' := Finset.add_sum_erase Finset.univ (fun i => w i • z i) (Finset.mem_univ i₀)
        dsimp [y]
        rw [← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, hsum', hsum]
      exact hzi₀_ne (extreme_left_aux hv hzi₀_P hyP hi₀ h1m (by ring) hcomb)
  obtain ⟨f, u, hfu, hfv⟩ := geometric_hahn_banach_closed_point hCconv hCcomp.isClosed hvnot
  refine ⟨f.toLinearMap, fun w hw hne => ?_⟩
  have hwC : w ∈ C := subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hw⟩))
  exact (hfu w hwC).trans hfv

private lemma vectorSpan_convexHull_eq (s : Set E) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  apply le_antisymm
  · have hsub : convexHull ℝ s ⊆ (affineSpan ℝ s : Set E) :=
      convexHull_min (subset_affineSpan ℝ s) (affineSpan ℝ s).convex
    apply span_le_of_differences
    intro x hx y hy
    rw [← direction_affineSpan]
    exact (affineSpan ℝ s).vsub_mem_direction (hsub hx) (hsub hy)
  · exact vectorSpan_mono ℝ (subset_convexHull ℝ s)

private lemma affineDim_convexHull_pair [FiniteDimensional ℝ E] {u v : E} (huv : u ≠ v) :
    affineDim (convexHull ℝ ({u, v} : Set E)) = 1 := by
  have hspan : vectorSpan ℝ (convexHull ℝ ({u, v} : Set E)) = Submodule.span ℝ {v - u} := by
    apply le_antisymm
    · rw [vectorSpan_convexHull_eq]
      apply span_le_of_differences
      rintro x (hx | hx) y (hy | hy)
      · rw [hx, hy]; simp
      · rw [hx, hy]; have : u - v = -(v - u) := by abel
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [hx, hy]; exact Submodule.subset_span (Set.mem_singleton _)
      · rw [hx, hy]; simp
    · rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
  unfold affineDim
  rw [hspan]
  exact finrank_span_singleton (sub_ne_zero.mpr huv.symm)

private lemma exists_edge_increasing [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ)
    (ℓ : E →ₗ[ℝ] ℝ) (hex : ∃ u ∈ P.extremePoints ℝ, ℓ v < ℓ u) :
    ∃ w ∈ P.extremePoints ℝ, ℓ v < ℓ w ∧ IsEdge P (convexHull ℝ ({v, w} : Set E)) := by
  let V := hP.extremePoints_finite.toFinset
  let U := V.filter fun u => ℓ v < ℓ u
  have hUne : U.Nonempty := by
    obtain ⟨u, hu, hlu⟩ := hex
    exact ⟨u, Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hu, hlu⟩⟩
  let A : Finset E := (V.erase v).image fun w => v - w
  obtain ⟨μ₀, hμ₀⟩ := exists_strict_exposing_vertex hP hv
  have hA : ∀ z ∈ A, 0 < μ₀ z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hw' := Finset.mem_erase.mp hw
    rw [map_sub]
    exact sub_pos.mpr (hμ₀ w (hP.extremePoints_finite.mem_toFinset.mp hw'.2) hw'.1)
  let pairs := (U ×ˢ U).filter fun p => p.1 ≠ p.2
  let S : Finset E := pairs.image fun p =>
    (ℓ p.2 - ℓ v) • (p.1 - v) - (ℓ p.1 - ℓ v) • (p.2 - v)
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    have hp' := Finset.mem_filter.mp hp
    have hu₁ := Finset.mem_filter.mp (Finset.mem_product.mp hp'.1).1
    have hu₂ := Finset.mem_filter.mp (Finset.mem_product.mp hp'.1).2
    have hu₁_ext : u₁ ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hu₁.1
    have hu₂_ext : u₂ ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hu₂.1
    have ha : 0 < ℓ u₁ - ℓ v := sub_pos.mpr hu₁.2
    have hb : 0 < ℓ u₂ - ℓ v := sub_pos.mpr hu₂.2
    intro hzero
    have heq : (ℓ u₂ - ℓ v) • (u₁ - v) = (ℓ u₁ - ℓ v) • (u₂ - v) := sub_eq_zero.mp hzero
    rcases lt_trichotomy (ℓ u₁ - ℓ v) (ℓ u₂ - ℓ v) with hlt | he | hgt
    · set c : ℝ := (ℓ u₁ - ℓ v) / (ℓ u₂ - ℓ v)
      have h1 : u₁ = (1 - c) • v + c • u₂ := by
        have hscaled := congrArg (fun x => (ℓ u₂ - ℓ v)⁻¹ • x) heq
        simp only [inv_smul_smul₀ hb.ne', smul_smul, ← div_eq_inv_mul] at hscaled
        change u₁ - v = c • (u₂ - v) at hscaled
        rw [smul_sub] at hscaled
        have h2 := eq_add_of_sub_eq hscaled
        rw [h2, sub_smul, one_smul]; abel
      have hv_eq := extreme_left_aux hu₁_ext hv.1 hu₂_ext.1
        (sub_pos.mpr ((div_lt_one hb).mpr hlt)) (div_pos ha hb) (by ring) h1.symm
      rw [hv_eq] at ha; linarith
    · rw [he] at heq
      have := congrArg (fun x => (ℓ u₂ - ℓ v)⁻¹ • x) heq
      simp only [inv_smul_smul₀ hb.ne'] at this
      have h12 : u₁ = u₂ := by
        have := congrArg (fun x => x + v) this
        simpa using this
      exact hp'.2 h12
    · set c : ℝ := (ℓ u₂ - ℓ v) / (ℓ u₁ - ℓ v)
      have h1 : u₂ = (1 - c) • v + c • u₁ := by
        have hscaled := congrArg (fun x => (ℓ u₁ - ℓ v)⁻¹ • x) heq.symm
        simp only [inv_smul_smul₀ ha.ne', smul_smul, ← div_eq_inv_mul] at hscaled
        change u₂ - v = c • (u₁ - v) at hscaled
        rw [smul_sub] at hscaled
        have h2 := eq_add_of_sub_eq hscaled
        rw [h2, sub_smul, one_smul]; abel
      have hv_eq := extreme_left_aux hu₂_ext hv.1 hu₁_ext.1
        (sub_pos.mpr ((div_lt_one ha).mpr hgt)) (div_pos hb ha) (by ring) h1.symm
      rw [hv_eq] at hb; linarith
  obtain ⟨μ, hμA, hμS⟩ := exists_linear_in_open_cone_avoiding A S μ₀ hA hS
  have hμ_strict : ∀ u ∈ P.extremePoints ℝ, u ≠ v → μ u < μ v := by
    intro u hu hne
    have hmem : v - u ∈ A := Finset.mem_image.mpr
      ⟨u, Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hu⟩, rfl⟩
    have hpos := hμA (v - u) hmem
    rw [map_sub] at hpos; linarith
  let ratio : E → ℝ := fun u => (μ v - μ u) / (ℓ u - ℓ v)
  obtain ⟨w, hwU, hwmin⟩ := Finset.exists_min_image U ratio hUne
  have hw' := Finset.mem_filter.mp hwU
  have hw_ext : w ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hw'.1
  have hw_lt : ℓ v < ℓ w := hw'.2
  have hw_ne : w ≠ v := fun h => by rw [h] at hw_lt; linarith
  have hrpos : 0 < ratio w :=
    div_pos (sub_pos.mpr (hμ_strict w hw_ext hw_ne)) (sub_pos.mpr hw_lt)
  let η : E →ₗ[ℝ] ℝ := μ + ratio w • ℓ
  have hηw : η w = η v := by
    simp only [η, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ratio]
    have hne : ℓ w - ℓ v ≠ 0 := (sub_pos.mpr hw_lt).ne'
    have : (μ v - μ w) / (ℓ w - ℓ v) * (ℓ w - ℓ v) = μ v - μ w := div_mul_cancel₀ _ hne
    linarith
  have hη_vert : ∀ u ∈ P.extremePoints ℝ, η u ≤ η v ∧ (η u = η v ↔ u = v ∨ u = w) := by
    intro u hu
    by_cases huv : u = v
    · subst huv; exact ⟨le_rfl, by simp⟩
    by_cases huw : u = w
    · subst huw; exact ⟨hηw.le, by simp [hηw]⟩
    have hstrict : η u < η v := by
      by_cases huU : u ∈ U
      · have hle : ratio w ≤ ratio u := hwmin u huU
        have hlt_u : ℓ v < ℓ u := (Finset.mem_filter.mp huU).2
        have hneq : ratio w ≠ ratio u := by
          intro heq
          have hcross : (μ v - μ w) * (ℓ u - ℓ v) = (μ v - μ u) * (ℓ w - ℓ v) := by
            dsimp [ratio] at heq
            have h1 : ℓ w - ℓ v ≠ 0 := (sub_pos.mpr hw_lt).ne'
            have h2 : ℓ u - ℓ v ≠ 0 := (sub_pos.mpr hlt_u).ne'
            field_simp [h1, h2] at heq; linarith
          have hmemS : (ℓ w - ℓ v) • (u - v) - (ℓ u - ℓ v) • (w - v) ∈ S := by
            refine Finset.mem_image.mpr ⟨(u, w), ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hwU⟩, huw⟩
          have hnz := hμS _ hmemS
          simp only [map_sub, map_smul, smul_eq_mul] at hnz
          apply hnz; linarith
        have hlt : ratio w < ratio u := lt_of_le_of_ne hle hneq
        have hmul := (lt_div_iff₀ (sub_pos.mpr hlt_u)).mp hlt
        simp only [η, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith
      · have hle : ℓ u ≤ ℓ v := by
          by_contra hlt; push Not at hlt
          exact huU (Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hu, hlt⟩)
        have hμlt := hμ_strict u hu huv
        simp only [η, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        nlinarith
    exact ⟨hstrict.le, ⟨fun h => absurd h hstrict.ne, fun h => by rcases h with rfl | rfl <;> contradiction⟩⟩
  let φ : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (η v) - η.toAffineMap
  have hφnn : ∀ x ∈ P, 0 ≤ φ x := by
    have hc : Convex ℝ {x | 0 ≤ φ x} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ φ (a • x + b • y)
      rw [affine_mix φ x y a b hab, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hh := convexHull_min (fun u hu => by change 0 ≤ η v - η u; linarith [(hη_vert u hu).1]) hc
    rw [hP.convexHull_extremePoints] at hh
    exact fun x hx => hh hx
  let F : Set E := {x ∈ P | φ x = 0}
  have hFexp : IsExposedFace P F := ⟨fun _ hx => hx.1, φ, hφnn, rfl⟩
  obtain ⟨hFext, hFpoly⟩ := exposedFace_extremePoints hP hFexp
  have hFext_eq : F.extremePoints ℝ = {v, w} := by
    rw [hFext]
    ext u; constructor
    · rintro ⟨⟨_, hφu⟩, huP⟩
      have hηu : η u = η v := by
        change η v - η u = 0 at hφu; linarith
      exact (hη_vert u huP).2.mp hηu
    · rintro (huv | huw)
      · rw [huv]; exact ⟨⟨hv.1, by change η v - η v = 0; ring⟩, hv⟩
      · rw [huw]; exact ⟨⟨hw_ext.1, by change η v - η w = 0; linarith⟩, hw_ext⟩
  have hFeq : F = convexHull ℝ ({v, w} : Set E) := by
    rw [← hFpoly.convexHull_extremePoints, hFext_eq]
  refine ⟨w, hw_ext, hw_lt, ?_⟩
  rw [← hFeq]
  exact ⟨hFexp, ⟨v, hv.1, by change η v - η v = 0; ring⟩,
    by rw [hFeq]; exact affineDim_convexHull_pair hw_ne.symm⟩

private def EdgeRel [FiniteDimensional ℝ E] (P : Set E) (u v : E) : Prop :=
  u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (convexHull ℝ ({u, v} : Set E))

private lemma one_skeleton_connected [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P)
    {q₁ q₂ : E} (hq₁ : q₁ ∈ P.extremePoints ℝ) (hq₂ : q₂ ∈ P.extremePoints ℝ) :
    Relation.ReflTransGen (EdgeRel P) q₁ q₂ := by
  by_contra hnot
  obtain ⟨ℓ, hℓ⟩ := exists_strict_exposing_vertex hP hq₂
  let V := hP.extremePoints_finite.toFinset
  let B := V.filter fun u => ¬ Relation.ReflTransGen (EdgeRel P) u q₂
  have hBne : B.Nonempty :=
    ⟨q₁, Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hq₁, hnot⟩⟩
  obtain ⟨v, hvB, hvmax⟩ := Finset.exists_max_image B ℓ hBne
  have hv' := Finset.mem_filter.mp hvB
  have hv_ext : v ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hv'.1
  have hv_ne : v ≠ q₂ := fun h => hv'.2 (h ▸ Relation.ReflTransGen.refl)
  obtain ⟨w, hw_ext, hlw, hedge⟩ :=
    exists_edge_increasing hP hv_ext ℓ ⟨q₂, hq₂, hℓ v hv_ext hv_ne⟩
  have hw_notB : w ∉ B := fun hwB => not_lt_of_ge (hvmax w hwB) hlw
  have hw_reach : Relation.ReflTransGen (EdgeRel P) w q₂ := by
    by_contra hnr
    exact hw_notB (Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hw_ext, hnr⟩)
  have hvw : v ≠ w := fun h => by rw [h] at hlw; linarith
  exact hv'.2 (Relation.ReflTransGen.head ⟨hv_ext, hw_ext, hvw, hedge⟩ hw_reach)

private lemma exists_affine_on_triple [FiniteDimensional ℝ E]
    {q₁ q₂ q₃ : E} (hind : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁]) (c₁ c₂ c₃ : ℝ) :
    ∃ α : E →ᵃ[ℝ] ℝ, α q₁ = c₁ ∧ α q₂ = c₂ ∧ α q₃ = c₃ := by
  let v₁ := q₂ - q₁
  let v₂ := q₃ - q₁
  let W : Submodule ℝ E := Submodule.span ℝ {v₁, v₂}
  let u : Fin 2 → W := ![⟨v₁, Submodule.subset_span (by simp)⟩,
    ⟨v₂, Submodule.subset_span (by simp)⟩]
  have hu_ind : LinearIndependent ℝ u := by
    rw [linearIndependent_iff'] at hind ⊢
    intro s g hsum i hi
    have hval : ∑ j ∈ s, g j • (![v₁, v₂] : Fin 2 → E) j = 0 := by
      have h1 := congrArg W.subtype hsum
      rw [map_sum, map_zero] at h1
      convert h1 using 2 with j
      rw [map_smul]
      fin_cases j <;> rfl
    exact hind s g hval i hi
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    intro w _
    have hw : w.1 ∈ Submodule.span ℝ {v₁, v₂} := w.2
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨a, b, hab⟩ := hw
    have hweq : w = a • u 0 + b • u 1 := Subtype.ext (by simpa [u] using hab.symm)
    rw [hweq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bW : Module.Basis (Fin 2) ℝ W := Module.Basis.mk hu_ind hu_span
  let f₀ : W →ₗ[ℝ] ℝ := bW.constr ℝ ![c₂ - c₁, c₃ - c₁]
  obtain ⟨proj, hproj⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  let L : E →ₗ[ℝ] ℝ := f₀.comp proj
  have hLv₁ : L v₁ = c₂ - c₁ := by
    have hp : proj (W.subtype (u 0)) = u 0 := DFunLike.congr_fun hproj (u 0)
    change f₀ (proj (W.subtype (u 0))) = c₂ - c₁
    rw [hp]
    have h0 : bW 0 = u 0 := by simp [bW]
    rw [← h0, Module.Basis.constr_basis]; rfl
  have hLv₂ : L v₂ = c₃ - c₁ := by
    have hp : proj (W.subtype (u 1)) = u 1 := DFunLike.congr_fun hproj (u 1)
    change f₀ (proj (W.subtype (u 1))) = c₃ - c₁
    rw [hp]
    have h1 : bW 1 = u 1 := by simp [bW]
    rw [← h1, Module.Basis.constr_basis]; rfl
  let α : E →ᵃ[ℝ] ℝ := L.toAffineMap + AffineMap.const ℝ E (c₁ - L q₁)
  refine ⟨α, ?_, ?_, ?_⟩
  · change L q₁ + (c₁ - L q₁) = c₁; ring
  · change L q₂ + (c₁ - L q₁) = c₂
    have : L q₂ - L q₁ = L v₁ := by rw [← map_sub]
    linarith
  · change L q₃ + (c₁ - L q₁) = c₃
    have : L q₃ - L q₁ = L v₂ := by rw [← map_sub]
    linarith

private lemma linearIndependent_pair_of_finrank_two [FiniteDimensional ℝ E]
    {v₁ v₂ : E} (hdim : Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂} : Set E)) = 2) :
    LinearIndependent ℝ ![v₁, v₂] := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hsum' : (if (0 : Fin 2) ∈ s then g 0 else 0) • v₁ +
      (if (1 : Fin 2) ∈ s then g 1 else 0) • v₂ = 0 := by
    have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have := Finset.sum_subset (Finset.subset_univ s) (f := fun j : Fin 2 =>
      (if j ∈ s then g j else 0) • (![v₁, v₂] : Fin 2 → E) j) (by
      intro j _ hj; simp [hj])
    have hEq : ∑ j ∈ s, (if j ∈ s then g j else 0) • (![v₁, v₂] : Fin 2 → E) j =
        ∑ j ∈ s, g j • (![v₁, v₂] : Fin 2 → E) j :=
      Finset.sum_congr rfl fun j hj => by simp [hj]
    rw [hEq, hsum] at this
    rw [h01, Finset.sum_pair (by decide)] at this
    exact this.symm
  set a := if (0 : Fin 2) ∈ s then g 0 else 0
  set b := if (1 : Fin 2) ∈ s then g 1 else 0
  have hab : a = 0 ∧ b = 0 := by
    by_contra hne
    have hle : Submodule.span ℝ ({v₁, v₂} : Set E) ≤ Submodule.span ℝ {v₁} ∨
        Submodule.span ℝ ({v₁, v₂} : Set E) ≤ Submodule.span ℝ {v₂} := by
      by_cases hb0 : b = 0
      · have ha0 : a ≠ 0 := fun ha => hne ⟨ha, hb0⟩
        rw [hb0, zero_smul, add_zero] at hsum'
        have hv1 : v₁ = 0 := (smul_eq_zero.mp hsum').resolve_left ha0
        right; rw [Submodule.span_le]; rintro x (rfl | rfl)
        · rw [hv1]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Set.mem_singleton _)
      · left; rw [Submodule.span_le]; rintro x (hx | hx)
        · rw [hx]; exact Submodule.subset_span (Set.mem_singleton _)
        · have hv2 : v₂ = (-a / b) • v₁ := by
            have h1 : b • v₂ = (-a) • v₁ := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum'
            have h2 := congrArg (fun z => b⁻¹ • z) h1
            simp only [inv_smul_smul₀ hb0, smul_smul] at h2
            rw [div_eq_inv_mul]
            exact h2
          rw [hx, hv2]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hle1_dim : ∀ z : E, Module.finrank ℝ (Submodule.span ℝ {z}) ≤ 1 := fun z => by
      by_cases hz : z = 0
      · subst hz
        have hbot : Submodule.span ℝ ({(0 : E)} : Set E) = ⊥ := by simp
        rw [hbot]; simp
      · rw [finrank_span_singleton hz]
    rcases hle with hle1 | hle2
    · have h1 := Submodule.finrank_mono hle1
      have h2 := hle1_dim v₁
      omega
    · have h1 := Submodule.finrank_mono hle2
      have h2 := hle1_dim v₂
      omega
  fin_cases i
  · have hi' : (0 : Fin 2) ∈ s := hi
    have h0 := hab.1; simp only [a, hi', ↓reduceIte] at h0; exact h0
  · have hi' : (1 : Fin 2) ∈ s := hi
    have h1 := hab.2; simp only [b, hi', ↓reduceIte] at h1; exact h1

private lemma affineDim_convexHull_triple [FiniteDimensional ℝ E]
    {q₁ q₂ q₃ : E} (hind : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁]) :
    affineDim (convexHull ℝ ({q₁, q₂, q₃} : Set E)) = 2 := by
  have hspan : vectorSpan ℝ (convexHull ℝ ({q₁, q₂, q₃} : Set E)) =
      Submodule.span ℝ {q₂ - q₁, q₃ - q₁} := by
    apply le_antisymm
    · rw [vectorSpan_convexHull_eq]
      apply span_le_of_differences
      rintro x (hx | hx | hx) y (hy | hy | hy)
      · rw [hx, hy]; simp
      · rw [hx, hy]; have : q₁ - q₂ = -(q₂ - q₁) := by abel
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [hx, hy]; have : q₁ - q₃ = -(q₃ - q₁) := by abel
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [hx, hy]; exact Submodule.subset_span (by simp)
      · rw [hx, hy]; simp
      · rw [hx, hy]; have : q₂ - q₃ = (q₂ - q₁) - (q₃ - q₁) := by abel
        rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hx, hy]; exact Submodule.subset_span (by simp)
      · rw [hx, hy]; have : q₃ - q₂ = (q₃ - q₁) - (q₂ - q₁) := by abel
        rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hx, hy]; simp
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
      · exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
  unfold affineDim
  rw [hspan]
  have hrange : Set.range (![q₂ - q₁, q₃ - q₁] : Fin 2 → E) = {q₂ - q₁, q₃ - q₁} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hind]
  simp

private lemma exists_unique_max_on_finset_polytopes [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (P : ι → Set E) (hP : ∀ i, IsPolytope (P i))
    (hne : ∀ i, (P i).Nonempty) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ i, ∃ u ∈ (P i).extremePoints ℝ,
      ∀ w ∈ (P i).extremePoints ℝ, w ≠ u → ℓ w < ℓ u := by
  let S : Finset E := Finset.univ.biUnion fun i =>
    let V := (hP i).extremePoints_finite.toFinset
    ((V ×ˢ V).filter fun p => p.1 ≠ p.2).image fun p => p.1 - p.2
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    obtain ⟨i, _, hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz'
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hab).2
  obtain ⟨ℓ, hℓ⟩ := exists_linear_avoiding_nonzero S hS
  refine ⟨ℓ, fun i => ?_⟩
  let V := (hP i).extremePoints_finite.toFinset
  have hVne : V.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hPe : (P i).extremePoints ℝ = ∅ := by
      ext x; constructor
      · intro hx
        have hmem : x ∈ V := (hP i).extremePoints_finite.mem_toFinset.mpr hx
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      · simp
    have hPeq := (hP i).convexHull_extremePoints
    rw [hPe, convexHull_empty] at hPeq
    obtain ⟨x, hx⟩ := hne i
    rw [← hPeq] at hx; exact hx
  obtain ⟨u, huV, humax⟩ := Finset.exists_max_image V ℓ hVne
  have hu : u ∈ (P i).extremePoints ℝ := (hP i).extremePoints_finite.mem_toFinset.mp huV
  refine ⟨u, hu, fun w hw hwu => ?_⟩
  have hwV : w ∈ V := (hP i).extremePoints_finite.mem_toFinset.mpr hw
  have hle : ℓ w ≤ ℓ u := humax w hwV
  have hne : ℓ (u - w) ≠ 0 := by
    apply hℓ
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨huV, hwV⟩, hwu.symm⟩, rfl⟩
  rw [map_sub] at hne
  exact lt_of_le_of_ne hle (fun h => hne (by linarith))

end Auxiliary

section Zonotope

private lemma interval_one {Q : Set (Fin 1 → ℝ)} (hQ : IsConvexBody Q) :
    ∃ a ∈ Q, ∃ b ∈ Q, a 0 < b 0 ∧
      Q = {x | a 0 ≤ x 0 ∧ x 0 ≤ b 0} := by
  obtain ⟨a, ha, hmin⟩ :=
    hQ.isCompact.exists_isMinOn hQ.nonempty (continuous_apply 0).continuousOn
  obtain ⟨b, hb, hmax⟩ :=
    hQ.isCompact.exists_isMaxOn hQ.nonempty (continuous_apply 0).continuousOn
  have hab : a 0 < b 0 := by
    obtain ⟨x, hx⟩ := hQ.interior_nonempty
    obtain ⟨t, ht, htx⟩ := interior_step hx (fun _ : Fin 1 => (1 : ℝ))
    have h₁ : a 0 ≤ x 0 := hmin (interior_subset hx)
    have h₂ : x 0 + t * 1 ≤ b 0 := hmax htx
    linarith
  refine ⟨a, ha, b, hb, hab, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨hmin hx, hmax hx⟩
  · rintro ⟨hx, hx'⟩
    let t := (x 0 - a 0) / (b 0 - a 0)
    have hd : 0 < b 0 - a 0 := sub_pos.mpr hab
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hd.le
    have ht' : t ≤ 1 := by
      exact (div_le_iff₀ hd).mpr (by linarith)
    have hm := hQ.convex ha hb (sub_nonneg.mpr ht') ht
      (show 1 - t + t = 1 by ring)
    have he : (1 - t) • a + t • b = x := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htq : t * (b 0 - a 0) = x 0 - a 0 :=
        div_mul_cancel₀ _ hd.ne'
      linarith
    rwa [he] at hm

private lemma zonotope_one {Q : Set (Fin 1 → ℝ)} (hQ : IsConvexBody Q) :
    ∃ (c : Fin 1 → ℝ) (m : ℕ) (g : Fin m → (Fin 1 → ℝ)),
      PairwiseNonparallel g ∧
      (∀ j : Fin m, ∃ e, IsEdge Q e ∧ ∃ a ∈ e, ∃ b ∈ e, b - a = g j) ∧
      Q = (fun x => c + x) '' zonotopeFrom g := by
  obtain ⟨a, ha, b, hb, hab, hQeq⟩ := interval_one hQ
  let g : Fin 1 → (Fin 1 → ℝ) := fun _ => b - a
  have hg : b - a ≠ 0 := by
    intro h
    have h' := congrFun (sub_eq_zero.mp h) 0
    linarith
  have hedge : IsEdge Q Q := by
    refine ⟨⟨Set.Subset.rfl, 0, ?_, ?_⟩, hQ.nonempty, ?_⟩
    · intro x _
      simp
    · ext x
      simp
    · rw [body_affineDim hQ]
      simp
  refine ⟨a, 1, g, ⟨fun _ => hg, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro j
    exact ⟨Q, hedge, a, ha, b, hb, rfl⟩
  · ext x
    constructor
    · intro hx
      have hxx : a 0 ≤ x 0 ∧ x 0 ≤ b 0 := by rwa [hQeq] at hx
      let t := (x 0 - a 0) / (b 0 - a 0)
      have hd : 0 < b 0 - a 0 := sub_pos.mpr hab
      have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hxx.1) hd.le,
          (div_le_iff₀ hd).mpr (by linarith [hxx.2])⟩
      refine ⟨t • (b - a), ⟨fun _ => t, fun _ => ht, ?_⟩, ?_⟩
      · simp [g]
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have htq : t * (b 0 - a 0) = x 0 - a 0 :=
          div_mul_cancel₀ _ hd.ne'
        linarith
    · rintro ⟨z, ⟨t, ht, hz⟩, rfl⟩
      have hz' : z = t 0 • (b - a) := by simpa [g] using hz
      rw [hz', hQeq]
      change a 0 ≤ a 0 + t 0 * (b 0 - a 0) ∧ a 0 + t 0 * (b 0 - a 0) ≤ b 0
      constructor
      · exact le_add_of_nonneg_right
          (mul_nonneg (ht 0).1 (sub_nonneg.mpr hab.le))
      · have h := mul_le_mul_of_nonneg_right (ht 0).2 (sub_nonneg.mpr hab.le)
        linarith

private lemma zonotope_belt_fiber {k m : ℕ}
    {Q : Set (Fin k → ℝ)} (hPoly : IsPolytope Q) (hBody : IsConvexBody Q)
    (hsym : ∀ F, IsTwoFace Q F → IsCentrallySymmetric F)
    (g : Fin m → (Fin k → ℝ))
    (hg_ne : ∀ j, g j ≠ 0)
    (hg_edge_rel : ∀ j, ∃ a b, EdgeRel Q a b ∧ b - a = g j)
    (hg_cov : ∀ a b, EdgeRel Q a b → ∃ j : Fin m, ∃ c : ℝ, c ≠ 0 ∧ b - a = c • g j)
    (j₀ : Fin m) (ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hℓ0 : ℓ (g j₀) = 0) (hℓ_other : ∀ j : Fin m, j ≠ j₀ → ℓ (g j) ≠ 0) :
    ∃ a ∈ Q.extremePoints ℝ, a + g j₀ ∈ Q.extremePoints ℝ ∧
      (∀ x ∈ Q, ℓ x ≤ ℓ a) ∧
      {x ∈ Q | ℓ x = ℓ a} = convexHull ℝ ({a, a + g j₀} : Set (Fin k → ℝ)) := by
  obtain ⟨a₀, b₀, ha₀b₀, hba₀⟩ := hg_edge_rel j₀
  -- Project along ℝ ∙ (g j₀) onto W := ker f where f (g j₀) = 1
  obtain ⟨f₀, _, hf₀pos⟩ := annihilator_separation (⊥ : Submodule ℝ (Fin k → ℝ))
    (by simpa using hg_ne j₀)
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ := (f₀ (g j₀))⁻¹ • f₀
  have hfg : f (g j₀) = 1 := by
    change (f₀ (g j₀))⁻¹ * f₀ (g j₀) = 1; exact inv_mul_cancel₀ hf₀pos.ne'
  let W : Submodule ℝ (Fin k → ℝ) := LinearMap.ker f
  let proj_raw : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.id - f.smulRight (g j₀)
  have hproj_mem : ∀ x, proj_raw x ∈ W := fun x => by
    change f (x - f x • g j₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, hfg, mul_one, sub_self]
  let πW : (Fin k → ℝ) →ₗ[ℝ] W := proj_raw.codRestrict W hproj_mem
  have hπW_val : ∀ x, (πW x).1 = x - f x • g j₀ := fun _ => rfl
  have hπW_g : πW (g j₀) = 0 := Subtype.ext (by
    change (πW (g j₀)).1 = 0; rw [hπW_val, hfg, one_smul, sub_self])
  have hπW_ker : ∀ x, πW x = 0 ↔ ∃ t : ℝ, x = t • g j₀ := fun x => by
    constructor
    · intro h0
      have h1 : x - f x • g j₀ = 0 := congrArg Subtype.val h0
      exact ⟨f x, sub_eq_zero.mp h1⟩
    · rintro ⟨t, rfl⟩; rw [map_smul, hπW_g, smul_zero]
  let P : Set W := πW '' Q
  have hPpoly : IsPolytope P := poly_linear_image hPoly πW
  -- Step 2a: e₀ projects to a vertex p₀ of P with exact fiber e₀
  have ⟨_, φ₀, hφ₀nn, he₀_eq⟩ := ha₀b₀.2.2.2.1
  have hφ₀_g : φ₀.linear (g j₀) = 0 := by
    have ha_zero : φ₀ a₀ = 0 := (he₀_eq ▸ subset_convexHull ℝ _ (by simp)).2
    have hb_zero : φ₀ b₀ = 0 := (he₀_eq ▸ subset_convexHull ℝ _ (by simp)).2
    have h1 := affine_origin φ₀ a₀
    have h2 := affine_origin φ₀ b₀
    rw [← hba₀, map_sub]; linarith
  have hφ₀_factor : ∀ x, φ₀ x = φ₀ (πW x).1 := fun x => by
    rw [affine_origin φ₀ x, affine_origin φ₀ (πW x).1, hπW_val, map_sub, map_smul,
      smul_eq_mul, hφ₀_g, mul_zero, sub_zero]
  let p₀ : W := πW a₀
  have hπW_b₀ : πW b₀ = p₀ := by
    have : b₀ = a₀ + g j₀ := by rw [← hba₀]; abel
    rw [this, map_add, hπW_g, add_zero]
  have hp₀_fiber : {x ∈ Q | πW x = p₀} = convexHull ℝ ({a₀, a₀ + g j₀} : Set (Fin k → ℝ)) := by
    have hb_eq : a₀ + g j₀ = b₀ := by rw [← hba₀]; abel
    rw [hb_eq]
    ext x; constructor
    · rintro ⟨hxQ, hπx⟩
      rw [he₀_eq]; refine ⟨hxQ, ?_⟩
      rw [hφ₀_factor x, hπx, ← hφ₀_factor a₀]
      exact (he₀_eq ▸ subset_convexHull ℝ _ (by simp)).2
    · intro hx
      have hxQ : x ∈ Q := ha₀b₀.2.2.2.1.1 hx
      refine ⟨hxQ, ?_⟩
      have hpre : ({a₀, b₀} : Set (Fin k → ℝ)) ⊆ {z | πW z = p₀} := by
        rintro z (rfl | rfl); exact rfl; exact hπW_b₀
      have hc : Convex ℝ {z | πW z = p₀} := by
        intro u hu v hv s t _ _ hst
        change πW (s • u + t • v) = p₀
        rw [map_add, map_smul, map_smul, hu, hv, ← add_smul, hst, one_smul]
      exact convexHull_min hpre hc hx
  have hp₀_ext : p₀ ∈ P.extremePoints ℝ := by
    refine extreme_of_left_aux ⟨a₀, ha₀b₀.1.1, rfl⟩ fun u hu v hv s t hs ht hst hcomb => ?_
    obtain ⟨x, hxQ, rfl⟩ := hu
    obtain ⟨y, hyQ, rfl⟩ := hv
    have hφ_sum : s * φ₀ x + t * φ₀ y = 0 := by
      have hπ_comb : πW (s • x + t • y) = p₀ := by rw [map_add, map_smul, map_smul, hcomb]
      have h1 : φ₀ (s • x + t • y) = φ₀ a₀ := by
        rw [hφ₀_factor (s • x + t • y), hπ_comb, ← hφ₀_factor a₀]
      have ha_zero : φ₀ a₀ = 0 := (he₀_eq ▸ subset_convexHull ℝ _ (by simp)).2
      rw [ha_zero, affine_mix φ₀ x y s t hst, smul_eq_mul, smul_eq_mul] at h1
      exact h1
    have hφx : φ₀ x = 0 := by nlinarith [hφ₀nn x hxQ, hφ₀nn y hyQ]
    have hx_e0 : x ∈ convexHull ℝ ({a₀, b₀} : Set _) := by rw [he₀_eq]; exact ⟨hxQ, hφx⟩
    have hb_eq : a₀ + g j₀ = b₀ := by rw [← hba₀]; abel
    rw [← hb_eq, ← hp₀_fiber] at hx_e0
    exact hx_e0.2
  -- Step 2b: Along any edge [p₁, p₂] of P, fiber = segment of displacement g j₀ propagates!
  have hstep_fiber : ∀ p₁ p₂ : W, EdgeRel P p₁ p₂ →
      (∃ x₁, {x ∈ Q | πW x = p₁} = convexHull ℝ ({x₁, x₁ + g j₀} : Set _)) →
      ∃ x₂, {x ∈ Q | πW x = p₂} = convexHull ℝ ({x₂, x₂ + g j₀} : Set _) := by
    intro p₁ p₂ ⟨hp₁, hp₂, hp12, heP⟩ ⟨x₁, hx₁_fib⟩
    have ⟨hePsub, φP, hφPnn, hePeq⟩ := heP.1
    let G : Set (Fin k → ℝ) := {x ∈ Q | φP (πW x) = 0}
    have hGexp : IsExposedFace Q G :=
      ⟨fun _ hx => hx.1, φP.comp πW.toAffineMap,
        fun x hx => hφPnn (πW x) ⟨x, hx, rfl⟩, rfl⟩
    have hG_iff : ∀ x, x ∈ G ↔ x ∈ Q ∧ πW x ∈ convexHull ℝ ({p₁, p₂} : Set W) := fun x => by
      constructor
      · intro ⟨hxQ, hφ0⟩; exact ⟨hxQ, by rw [hePeq]; exact ⟨⟨x, hxQ, rfl⟩, hφ0⟩⟩
      · intro ⟨hxQ, hmem⟩; exact ⟨hxQ, (hePeq ▸ hmem).2⟩
    have hx₁_mem : x₁ ∈ Q ∧ πW x₁ = p₁ := by
      have : x₁ ∈ convexHull ℝ ({x₁, x₁ + g j₀} : Set _) := subset_convexHull ℝ _ (by simp)
      rwa [← hx₁_fib] at this
    have hx₁g_mem : x₁ + g j₀ ∈ Q ∧ πW (x₁ + g j₀) = p₁ := by
      have : x₁ + g j₀ ∈ convexHull ℝ ({x₁, x₁ + g j₀} : Set _) := subset_convexHull ℝ _ (by simp)
      rwa [← hx₁_fib] at this
    obtain ⟨y₂, hy₂Q, hπy₂⟩ := hp₂.1
    have hG_mem_pts : x₁ ∈ G ∧ x₁ + g j₀ ∈ G ∧ y₂ ∈ G := by
      refine ⟨(hG_iff _).mpr ⟨hx₁_mem.1, by rw [hx₁_mem.2]; exact subset_convexHull ℝ _ (by simp)⟩,
        (hG_iff _).mpr ⟨hx₁g_mem.1, by rw [hx₁g_mem.2]; exact subset_convexHull ℝ _ (by simp)⟩,
        (hG_iff _).mpr ⟨hy₂Q, by rw [hπy₂]; exact subset_convexHull ℝ _ (by simp)⟩⟩
    have hind_G : LinearIndependent ℝ ![g j₀, y₂ - x₁] := by
      rw [linearIndependent_iff']
      intro s c_fn hsum i hi
      have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hsum' : (if (0 : Fin 2) ∈ s then c_fn 0 else 0) • g j₀ +
          (if (1 : Fin 2) ∈ s then c_fn 1 else 0) • (y₂ - x₁) = 0 := by
        have := Finset.sum_subset (Finset.subset_univ s) (f := fun t : Fin 2 =>
          (if t ∈ s then c_fn t else 0) • (![g j₀, y₂ - x₁] : Fin 2 → Fin k → ℝ) t)
          (by intro t _ ht; simp [ht])
        have hEq : ∑ t ∈ s, (if t ∈ s then c_fn t else 0) • (![g j₀, y₂ - x₁] : Fin 2 → Fin k → ℝ) t =
            ∑ t ∈ s, c_fn t • (![g j₀, y₂ - x₁] : Fin 2 → Fin k → ℝ) t :=
          Finset.sum_congr rfl fun t ht => by simp [ht]
        rw [hEq, hsum] at this; rw [h01, Finset.sum_pair (by decide)] at this; exact this.symm
      set a := if (0 : Fin 2) ∈ s then c_fn 0 else 0
      set b := if (1 : Fin 2) ∈ s then c_fn 1 else 0
      have hπ0 : b • (p₂ - p₁) = 0 := by
        have := congrArg πW hsum'
        simp only [map_add, map_smul, map_sub, map_zero, hπW_g, smul_zero, zero_add,
          hπy₂, hx₁_mem.2] at this
        exact this
      have hb0 : b = 0 := (smul_eq_zero.mp hπ0).resolve_right (sub_ne_zero.mpr hp12.symm)
      rw [hb0, zero_smul, add_zero] at hsum'
      have ha0 : a = 0 := (smul_eq_zero.mp hsum').resolve_right (hg_ne j₀)
      fin_cases i
      · have hi' : (0 : Fin 2) ∈ s := hi; simp only [a, hi', ↓reduceIte] at ha0; exact ha0
      · have hi' : (1 : Fin 2) ∈ s := hi; simp only [b, hi', ↓reduceIte] at hb0; exact hb0
    have hG_span : vectorSpan ℝ G = Submodule.span ℝ {g j₀, y₂ - x₁} := by
      apply le_antisymm
      · apply span_le_of_differences
        intro u hu v hv
        have hu_seg : πW u ∈ convexHull ℝ ({p₁, p₂} : Set W) := ((hG_iff u).mp hu).2
        have hv_seg : πW v ∈ convexHull ℝ ({p₁, p₂} : Set W) := ((hG_iff v).mp hv).2
        have hdiff_seg : πW u - πW v ∈ vectorSpan ℝ (convexHull ℝ ({p₁, p₂} : Set W)) :=
          vsub_mem_vectorSpan ℝ hu_seg hv_seg
        rw [vectorSpan_convexHull_eq] at hdiff_seg
        have hsp : vectorSpan ℝ ({p₁, p₂} : Set W) ≤ Submodule.span ℝ {p₂ - p₁} := by
          apply span_le_of_differences
          rintro x (hx | hx) y (hy | hy)
          · rw [hx, hy]; simp
          · rw [hx, hy]; have : p₁ - p₂ = -(p₂ - p₁) := by abel
            rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
          · rw [hx, hy]; exact Submodule.subset_span (Set.mem_singleton _)
          · rw [hx, hy]; simp
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hsp hdiff_seg)
        have hker_mem : πW ((u - v) - t • (y₂ - x₁)) = 0 := by
          rw [map_sub, map_sub, map_smul, map_sub, hπy₂, hx₁_mem.2, ht, sub_self]
        obtain ⟨s, hs⟩ := (hπW_ker _).mp hker_mem
        have heq : u - v = s • g j₀ + t • (y₂ - x₁) := by
          have := eq_add_of_sub_eq hs; exact this
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [Submodule.span_le]
        rintro z (hz | hz)
        · rw [hz]
          have : g j₀ = (x₁ + g j₀) - x₁ := by abel
          rw [this]; exact vsub_mem_vectorSpan ℝ hG_mem_pts.2.1 hG_mem_pts.1
        · rw [hz]; exact vsub_mem_vectorSpan ℝ hG_mem_pts.2.2 hG_mem_pts.1
    have hG_two : IsTwoFace Q G := by
      refine ⟨hGexp, ⟨x₁, hG_mem_pts.1⟩, ?_⟩
      unfold affineDim; rw [hG_span]
      have hrange : Set.range (![g j₀, y₂ - x₁] : Fin 2 → Fin k → ℝ) = {g j₀, y₂ - x₁} := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      rw [← hrange, finrank_span_eq_card hind_G]; simp
    obtain ⟨c, hc⟩ := hsym G hG_two
    have h2πc : (2 : ℝ) • πW c = p₁ + p₂ := by
      have hseg_sym : ∀ p ∈ convexHull ℝ ({p₁, p₂} : Set W),
          (2 : ℝ) • πW c - p ∈ convexHull ℝ ({p₁, p₂} : Set W) := by
        intro p hp
        obtain ⟨x, hxQ, rfl⟩ := hePsub hp
        have hxG : x ∈ G := (hG_iff x).mpr ⟨hxQ, hp⟩
        have hsymG : (2 : ℝ) • c - x ∈ G := (hc x).mp hxG
        have hπsym : πW ((2 : ℝ) • c - x) = (2 : ℝ) • πW c - πW x := by
          rw [map_sub, map_smul]
        rw [← hπsym]; exact ((hG_iff _).mp hsymG).2
      have hp1_sym := hseg_sym p₁ (subset_convexHull ℝ _ (by simp))
      have hp2_sym := hseg_sym p₂ (subset_convexHull ℝ _ (by simp))
      rw [convexHull_pair] at hp1_sym hp2_sym
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, h1⟩ := hp1_sym
      obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, h2⟩ := hp2_sym
      have hsub : (b₁ - b₂) • (p₂ - p₁) = p₂ - p₁ := by
        have ha1 : a₁ = 1 - b₁ := by linarith
        have ha2 : a₂ = 1 - b₂ := by linarith
        rw [ha1] at h1; rw [ha2] at h2
        have hdiff : ((2 : ℝ) • πW c - p₁) - ((2 : ℝ) • πW c - p₂) = p₂ - p₁ := by abel
        rw [← h1, ← h2] at hdiff
        calc (b₁ - b₂) • (p₂ - p₁)
            = (1 - b₁) • p₁ + b₁ • p₂ - ((1 - b₂) • p₁ + b₂ • p₂) := by module
          _ = p₂ - p₁ := hdiff
      have hbdiff : b₁ - b₂ = 1 := by
        have : (b₁ - b₂ - 1) • (p₂ - p₁) = 0 := by rw [sub_smul, one_smul, hsub, sub_self]
        have := (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hp12.symm)
        linarith
      have hb1_eq : b₁ = 1 := by linarith
      have ha1_eq : a₁ = 0 := by linarith
      rw [ha1_eq, hb1_eq, zero_smul, one_smul, zero_add] at h1
      have := eq_add_of_sub_eq h1.symm
      rw [this]; abel
    let x₂ : Fin k → ℝ := (2 : ℝ) • c - (x₁ + g j₀)
    refine ⟨x₂, ?_⟩
    ext x
    have hx_iff : (x ∈ Q ∧ πW x = p₂) ↔ ((2 : ℝ) • c - x ∈ Q ∧ πW ((2 : ℝ) • c - x) = p₁) := by
      constructor
      · rintro ⟨hxQ, hπx⟩
        have hxG : x ∈ G := (hG_iff x).mpr ⟨hxQ, by rw [hπx]; exact subset_convexHull ℝ _ (by simp)⟩
        refine ⟨((hG_iff _).mp ((hc x).mp hxG)).1, ?_⟩
        rw [map_sub, map_smul, h2πc, hπx]; abel
      · rintro ⟨hsymQ, hπsym⟩
        have hsymG : (2 : ℝ) • c - x ∈ G :=
          (hG_iff _).mpr ⟨hsymQ, by rw [hπsym]; exact subset_convexHull ℝ _ (by simp)⟩
        have hxG : x ∈ G := (hc x).mpr hsymG
        refine ⟨((hG_iff x).mp hxG).1, ?_⟩
        rw [map_sub, map_smul, h2πc] at hπsym
        have h := congrArg (fun z => (p₁ + p₂) - z) hπsym
        simpa using h
    rw [Set.mem_ofPred_eq, hx_iff]
    change (2 : ℝ) • c - x ∈ {z ∈ Q | πW z = p₁} ↔ _
    rw [hx₁_fib, convexHull_pair, convexHull_pair]
    constructor
    · rintro ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨b, a, hb, ha, by linarith, ?_⟩
      have hx2_g : x₂ + g j₀ = (2 : ℝ) • c - x₁ := by dsimp [x₂]; abel
      rw [hx2_g]
      have hx_eq : x = (2 : ℝ) • c - (a • x₁ + b • (x₁ + g j₀)) := by
        have := congrArg (fun z => (2 : ℝ) • c - z) hcomb
        simpa using this.symm
      rw [hx_eq]
      dsimp [x₂]
      have h1 : (2 : ℝ) • c = (b + a) • ((2 : ℝ) • c) := by rw [add_comm, hab, one_smul]
      calc b • ((2 : ℝ) • c - (x₁ + g j₀)) + a • ((2 : ℝ) • c - x₁)
          = (b + a) • ((2 : ℝ) • c) - (a • x₁ + b • (x₁ + g j₀)) := by
            rw [add_smul, smul_sub, smul_sub]; abel
        _ = (2 : ℝ) • c - (a • x₁ + b • (x₁ + g j₀)) := by rw [← h1]
    · rintro ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨b, a, hb, ha, by linarith, ?_⟩
      have hx2_g : x₂ + g j₀ = (2 : ℝ) • c - x₁ := by dsimp [x₂]; abel
      rw [hx2_g] at hcomb
      rw [← hcomb]
      dsimp [x₂]
      have h1 : (2 : ℝ) • c = (a + b) • ((2 : ℝ) • c) := by rw [hab, one_smul]
      calc b • x₁ + a • (x₁ + g j₀)
          = (a + b) • ((2 : ℝ) • c) -
              (a • ((2 : ℝ) • c - (x₁ + g j₀)) + b • ((2 : ℝ) • c - x₁)) := by
            rw [add_smul, smul_sub, smul_sub]; abel
        _ = (2 : ℝ) • c - (a • ((2 : ℝ) • c - (x₁ + g j₀)) + b • ((2 : ℝ) • c - x₁)) := by
            rw [← h1]
  have hall_fibers : ∀ p ∈ P.extremePoints ℝ,
      ∃ a, {x ∈ Q | πW x = p} = convexHull ℝ ({a, a + g j₀} : Set _) := by
    intro p hp
    have hpath := one_skeleton_connected hPpoly hp₀_ext hp
    clear hp
    induction hpath with
    | refl => exact ⟨a₀, hp₀_fiber⟩
    | tail _ hstep ih => exact hstep_fiber _ _ hstep ih
  -- Step 2c: Maximize ℓ on Q; its face F has all edges parallel to g j₀, hence projects to a vertex of P!
  obtain ⟨xM, hxMQ, hMmax⟩ :=
    hPoly.isCompact.exists_isMaxOn hBody.nonempty (ℓ.continuous_of_finiteDimensional).continuousOn
  let M := ℓ xM
  have hM_ge : ∀ x ∈ Q, ℓ x ≤ M := fun x hx => hMmax hx
  let F : Set (Fin k → ℝ) := {x ∈ Q | ℓ x = M}
  have hFexp : IsExposedFace Q F :=
    ⟨fun _ hx => hx.1, AffineMap.const ℝ _ M - ℓ.toAffineMap,
      fun x hx => sub_nonneg.mpr (hM_ge x hx),
      by ext x; change x ∈ Q ∧ ℓ x = M ↔ x ∈ Q ∧ M - ℓ x = 0
         exact and_congr_right fun _ => by constructor <;> intro h <;> linarith⟩
  obtain ⟨hFext, hFpoly⟩ := exposedFace_extremePoints hPoly hFexp
  have hFne : F.Nonempty := ⟨xM, hxMQ, rfl⟩
  obtain ⟨v₀, hv₀F⟩ : (F.extremePoints ℝ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hEq := hFpoly.convexHull_extremePoints; rw [hemp, convexHull_empty] at hEq
    obtain ⟨x, hx⟩ := hFne; rw [← hEq] at hx; exact hx
  have hπ_const_F : ∀ v ∈ F.extremePoints ℝ, πW v = πW v₀ := by
    intro v hv
    have hpath := one_skeleton_connected hFpoly hv₀F hv
    clear hv
    induction hpath with
    | refl => rfl
    | @tail u w _ hstep ih =>
      have huQ : u ∈ Q.extremePoints ℝ := (hFext ▸ hstep.1).2
      have hwQ : w ∈ Q.extremePoints ℝ := (hFext ▸ hstep.2.1).2
      have hEdgeQ : EdgeRel Q u w :=
        ⟨huQ, hwQ, hstep.2.2.1,
          ⟨isExposedFace_trans_of_isPolytope hPoly hFexp hstep.2.2.2.1,
           hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩⟩
      obtain ⟨j, c, hcnz, hwu⟩ := hg_cov u w hEdgeQ
      have hℓwu : ℓ (w - u) = 0 := by rw [map_sub, hstep.2.1.1.2, hstep.1.1.2, sub_self]
      have hj_eq : j = j₀ := by
        by_contra hjne
        rw [hwu, map_smul, smul_eq_mul] at hℓwu
        exact hℓ_other j hjne ((mul_eq_zero.mp hℓwu).resolve_left hcnz)
      subst hj_eq
      have hπwu : πW w = πW u := by
        have : πW (w - u) = 0 := (hπW_ker _).mpr ⟨c, hwu⟩
        rw [map_sub] at this; exact sub_eq_zero.mp this
      exact hπwu.trans ih
  let pM : W := πW v₀
  have hF_proj : ∀ x ∈ F, πW x = pM := by
    have hc : Convex ℝ {x | πW x = pM} := by
      intro x hx y hy s t _ _ hst
      change πW (s • x + t • y) = pM
      rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hst, one_smul]
    have hh := convexHull_min (show F.extremePoints ℝ ⊆ {x | πW x = pM} from hπ_const_F) hc
    rw [hFpoly.convexHull_extremePoints] at hh; exact fun x hx => hh hx
  have hℓ_factor : ∀ x, ℓ x = ℓ (πW x).1 := fun x => by
    rw [hπW_val, map_sub, map_smul, smul_eq_mul, hℓ0, mul_zero, sub_zero]
  have hpM_ext : pM ∈ P.extremePoints ℝ := by
    refine extreme_of_left_aux ⟨v₀, hv₀F.1.1, rfl⟩ fun u hu v hv s t hs ht hst hcomb => ?_
    obtain ⟨x, hxQ, rfl⟩ := hu
    obtain ⟨y, hyQ, rfl⟩ := hv
    have hℓ_sum : s * ℓ x + t * ℓ y = M := by
      have hπ_comb : πW (s • x + t • y) = pM := by rw [map_add, map_smul, map_smul, hcomb]
      have h1 : ℓ (s • x + t • y) = M := by
        rw [hℓ_factor (s • x + t • y), hπ_comb, ← hℓ_factor v₀, hv₀F.1.2]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      exact h1
    have hℓx : ℓ x = M := by
      have hxle : ℓ x ≤ M := hM_ge x hxQ
      have hyle : ℓ y ≤ M := hM_ge y hyQ
      have h1 : s * (M - ℓ x) + t * (M - ℓ y) = 0 := by linear_combination -hℓ_sum + M * hst
      have h2 : 0 ≤ s * (M - ℓ x) := mul_nonneg hs.le (sub_nonneg.mpr hxle)
      have h3 : 0 ≤ t * (M - ℓ y) := mul_nonneg ht.le (sub_nonneg.mpr hyle)
      have h4 : s * (M - ℓ x) = 0 := by linarith
      have h5 : M - ℓ x = 0 := (mul_eq_zero.mp h4).resolve_left hs.ne'
      linarith
    exact hF_proj x ⟨hxQ, hℓx⟩
  obtain ⟨a, ha_fib⟩ := hall_fibers pM hpM_ext
  have hFeq : F = convexHull ℝ ({a, a + g j₀} : Set _) := by
    rw [← ha_fib]
    ext x; constructor
    · intro hxF; exact ⟨hxF.1, hF_proj x hxF⟩
    · rintro ⟨hxQ, hπx⟩
      refine ⟨hxQ, ?_⟩
      rw [hℓ_factor x, hπx, ← hℓ_factor v₀, hv₀F.1.2]
  have ha_F : a ∈ F := by rw [hFeq]; exact subset_convexHull ℝ _ (by simp)
  have hag_F : a + g j₀ ∈ F := by rw [hFeq]; exact subset_convexHull ℝ _ (by simp)
  have ha_ext : a ∈ Q.extremePoints ℝ := by
    have haF_ext : a ∈ F.extremePoints ℝ := by
      rw [hFeq]
      refine extreme_of_left_aux (subset_convexHull ℝ _ (by simp)) fun u hu v hv s t hs ht hst hcomb => ?_
      rw [convexHull_pair] at hu hv
      obtain ⟨u₁, u₂, hu₁, hu₂, hu12, rfl⟩ := hu
      obtain ⟨v₁, v₂, hv₁, hv₂, hv12, rfl⟩ := hv
      have hcoeff : (s * u₂ + t * v₂) • g j₀ = 0 := by
        have h1 : s • (u₁ • a + u₂ • (a + g j₀)) + t • (v₁ • a + v₂ • (a + g j₀)) =
            a + (s * u₂ + t * v₂) • g j₀ := by
          have hu_eq : u₁ • a + u₂ • (a + g j₀) = a + u₂ • g j₀ := by
            rw [smul_add, ← add_assoc, ← add_smul, hu12, one_smul]
          have hv_eq : v₁ • a + v₂ • (a + g j₀) = a + v₂ • g j₀ := by
            rw [smul_add, ← add_assoc, ← add_smul, hv12, one_smul]
          rw [hu_eq, hv_eq, smul_add, smul_add, smul_smul, smul_smul]
          calc s • a + (s * u₂) • g j₀ + (t • a + (t * v₂) • g j₀)
              = (s + t) • a + (s * u₂ + t * v₂) • g j₀ := by rw [add_smul, add_smul]; abel
            _ = a + (s * u₂ + t * v₂) • g j₀ := by rw [hst, one_smul]
        rw [h1] at hcomb
        exact add_left_cancel (hcomb.trans (add_zero a).symm)
      have h0 : s * u₂ + t * v₂ = 0 := (smul_eq_zero.mp hcoeff).resolve_right (hg_ne j₀)
      have hu20 : u₂ = 0 := by nlinarith
      have hu11 : u₁ = 1 := by linarith
      rw [hu11, hu20, one_smul, zero_smul, add_zero]
    exact (hFext ▸ haF_ext).2
  have hag_ext : a + g j₀ ∈ Q.extremePoints ℝ := by
    have hagF_ext : a + g j₀ ∈ F.extremePoints ℝ := by
      rw [hFeq]
      refine extreme_of_left_aux (subset_convexHull ℝ _ (by simp)) fun u hu v hv s t hs ht hst hcomb => ?_
      rw [convexHull_pair] at hu hv
      obtain ⟨u₁, u₂, hu₁, hu₂, hu12, rfl⟩ := hu
      obtain ⟨v₁, v₂, hv₁, hv₂, hv12, rfl⟩ := hv
      have hcoeff : (s * u₁ + t * v₁) • g j₀ = 0 := by
        have h1 : s • (u₁ • a + u₂ • (a + g j₀)) + t • (v₁ • a + v₂ • (a + g j₀)) =
            (a + g j₀) - (s * u₁ + t * v₁) • g j₀ := by
          have hu_eq : u₁ • a + u₂ • (a + g j₀) = (a + g j₀) - u₁ • g j₀ := by
            have hu2 : u₂ = 1 - u₁ := by linarith
            rw [hu2]; module
          have hv_eq : v₁ • a + v₂ • (a + g j₀) = (a + g j₀) - v₁ • g j₀ := by
            have hv2 : v₂ = 1 - v₁ := by linarith
            rw [hv2]; module
          rw [hu_eq, hv_eq, smul_sub, smul_sub, smul_smul, smul_smul]
          have hst1 : s • (a + g j₀) + t • (a + g j₀) = a + g j₀ := by
            rw [← add_smul, hst, one_smul]
          calc s • (a + g j₀) - (s * u₁) • g j₀ + (t • (a + g j₀) - (t * v₁) • g j₀)
              = (s • (a + g j₀) + t • (a + g j₀)) - (s * u₁ + t * v₁) • g j₀ := by
                rw [add_smul]; abel
            _ = (a + g j₀) - (s * u₁ + t * v₁) • g j₀ := by rw [hst1]
        rw [h1] at hcomb
        exact sub_eq_self.mp hcomb
      have h0 : s * u₁ + t * v₁ = 0 := (smul_eq_zero.mp hcoeff).resolve_right (hg_ne j₀)
      have hu10 : u₁ = 0 := by nlinarith
      have hu21 : u₂ = 1 := by linarith
      rw [hu10, hu21, zero_smul, one_smul, zero_add]
    exact (hFext ▸ hagF_ext).2
  refine ⟨a, ha_ext, hag_ext, fun x hx => ?_, ?_⟩
  · rw [ha_F.2]; exact hM_ge x hx
  · rw [ha_F.2]; exact hFeq

private lemma zonotope_higher {k : ℕ} (hk : 2 ≤ k)
    {Q : Set (Fin k → ℝ)} (hPoly : IsPolytope Q) (hBody : IsConvexBody Q)
    (hsym : ∀ F, IsTwoFace Q F → IsCentrallySymmetric F) :
    ∃ (c : Fin k → ℝ) (m : ℕ) (g : Fin m → (Fin k → ℝ)),
      PairwiseNonparallel g ∧
      (∀ j : Fin m, ∃ e, IsEdge Q e ∧ ∃ a ∈ e, ∃ b ∈ e, b - a = g j) ∧
      Q = (fun x => c + x) '' zonotopeFrom g := by
  have _ := hk
  -- Step 1: Collect one representative vector per edge direction of Q
  let V := hPoly.extremePoints_finite.toFinset
  let edgePairs : Finset ((Fin k → ℝ) × (Fin k → ℝ)) :=
    (V ×ˢ V).filter fun p => EdgeRel Q p.1 p.2
  let edgeVecs : Finset (Fin k → ℝ) := edgePairs.image fun p => p.2 - p.1
  have hedgeVecs_spec : ∀ v ∈ edgeVecs,
      v ≠ 0 ∧ ∃ a b, EdgeRel Q a b ∧ b - a = v := by
    intro v hv
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    have hr := (Finset.mem_filter.mp hp).2
    exact ⟨sub_ne_zero.mpr hr.2.2.1.symm, a, b, hr, rfl⟩
  -- Build maximal pairwise nonparallel subset of edgeVecs
  have hrep_exists : ∃ G : Finset (Fin k → ℝ),
      G ⊆ edgeVecs ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → ¬ ∃ c : ℝ, u = c • v) ∧
      (∀ v ∈ edgeVecs, ∃ u ∈ G, ∃ c : ℝ, v = c • u) := by
    suffices h : ∀ S : Finset (Fin k → ℝ), (∀ v ∈ S, v ≠ 0) →
        ∃ G : Finset (Fin k → ℝ), G ⊆ S ∧
          (∀ u ∈ G, ∀ v ∈ G, u ≠ v → ¬ ∃ c : ℝ, u = c • v) ∧
          (∀ v ∈ S, ∃ u ∈ G, ∃ c : ℝ, v = c • u) by
      exact h edgeVecs fun v hv => (hedgeVecs_spec v hv).1
    intro S hSnz
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨G, hGs, hGnp, hGcov⟩ := ih fun v hv => hSnz v (Finset.mem_insert_of_mem hv)
      by_cases hpar : ∃ u ∈ G, ∃ c : ℝ, x = c • u
      · refine ⟨G, hGs.trans (Finset.subset_insert _ _), hGnp, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hpar
        · exact hGcov v hvs
      · refine ⟨insert x G, Finset.insert_subset_insert x hGs, ?_, fun v hv => ?_⟩
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huG <;>
          rcases Finset.mem_insert.mp hv with rfl | hvG
          · exact absurd rfl huv
          · rintro ⟨c, hc⟩; exact hpar ⟨v, hvG, c, hc⟩
          · rintro ⟨c, hc⟩
            have hc0 : c ≠ 0 := fun h0 => hSnz u (Finset.mem_insert_of_mem (hGs huG))
              (by rw [hc, h0, zero_smul])
            refine hpar ⟨u, huG, c⁻¹, ?_⟩
            rw [hc, inv_smul_smul₀ hc0]
          · exact hGnp u huG v hvG huv
        · rcases Finset.mem_insert.mp hv with hv_eq | hvs
          · rw [hv_eq]; exact ⟨x, Finset.mem_insert_self _ _, 1, by simp⟩
          · obtain ⟨u, huG, c, hc⟩ := hGcov v hvs
            exact ⟨u, Finset.mem_insert_of_mem huG, c, hc⟩
  obtain ⟨G, hGsub, hGnp, hGcov⟩ := hrep_exists
  let m := G.card
  let eG : Fin m ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let g : Fin m → (Fin k → ℝ) := fun j => (eG j).1
  have hg_mem : ∀ j, g j ∈ edgeVecs := fun j => hGsub (eG j).2
  have hg_ne : ∀ j, g j ≠ 0 := fun j => (hedgeVecs_spec (g j) (hg_mem j)).1
  have hg_np : PairwiseNonparallel g := by
    refine ⟨hg_ne, fun i j hij => ?_⟩
    have hne : g i ≠ g j := fun h => hij (eG.injective (Subtype.ext h))
    exact hGnp (g i) (eG i).2 (g j) (eG j).2 hne
  have hg_edge_rel : ∀ j, ∃ a b, EdgeRel Q a b ∧ b - a = g j :=
    fun j => (hedgeVecs_spec (g j) (hg_mem j)).2
  have hg_cov : ∀ a b, EdgeRel Q a b → ∃ j : Fin m, ∃ c : ℝ, c ≠ 0 ∧ b - a = c • g j := by
    intro a b hab
    have hm : b - a ∈ edgeVecs := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hPoly.extremePoints_finite.mem_toFinset.mpr hab.1,
         hPoly.extremePoints_finite.mem_toFinset.mpr hab.2.1⟩, hab⟩, rfl⟩
    obtain ⟨u, huG, c, hc⟩ := hGcov (b - a) hm
    refine ⟨eG.symm ⟨u, huG⟩, c, ?_, ?_⟩
    · intro hc0; exact sub_ne_zero.mpr hab.2.2.1.symm (by rw [hc, hc0, zero_smul])
    · simpa [g] using hc
  -- Step 2: Belt propagation along any g j
  have hbelt := zonotope_belt_fiber hPoly hBody hsym g hg_ne hg_edge_rel hg_cov
  -- Step 3: Generic functionals have unique maximizer vQ(ℓ) on Q
  let IsGen : ((Fin k → ℝ) →ₗ[ℝ] ℝ) → Prop := fun ℓ => ∀ j : Fin m, ℓ (g j) ≠ 0
  have hex_unique_Q : ∀ ℓ, IsGen ℓ →
      ∃ v ∈ Q.extremePoints ℝ, ∀ w ∈ Q.extremePoints ℝ, w ≠ v → ℓ w < ℓ v := by
    intro ℓ hgen
    have hVne : V.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hQe : Q.extremePoints ℝ = ∅ := by
        ext x; constructor
        · intro hx; have hm : x ∈ V := hPoly.extremePoints_finite.mem_toFinset.mpr hx
          rw [hemp] at hm; exact Finset.notMem_empty _ hm
        · simp
      have hEq := hPoly.convexHull_extremePoints; rw [hQe, convexHull_empty] at hEq
      obtain ⟨x, hx⟩ := hBody.nonempty; rw [← hEq] at hx; exact hx
    obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image V ℓ hVne
    have hv : v ∈ Q.extremePoints ℝ := hPoly.extremePoints_finite.mem_toFinset.mp hvV
    refine ⟨v, hv, fun w hw hne => ?_⟩
    have hle : ℓ w ≤ ℓ v := hvmax w (hPoly.extremePoints_finite.mem_toFinset.mpr hw)
    by_contra hnot; push Not at hnot
    have heq : ℓ w = ℓ v := le_antisymm hle hnot
    have hMle : ∀ x ∈ Q, ℓ x ≤ ℓ v := by
      have hc : Convex ℝ {x | ℓ x ≤ ℓ v} := by
        intro x hx y hy s t hs ht hst
        change ℓ (s • x + t • y) ≤ ℓ v
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have : ℓ v = s * ℓ v + t * ℓ v := by rw [← add_mul, hst, one_mul]
        linarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
      have hh := convexHull_min (show Q.extremePoints ℝ ⊆ {x | ℓ x ≤ ℓ v} from
        fun u hu => hvmax u (hPoly.extremePoints_finite.mem_toFinset.mpr hu)) hc
      rw [hPoly.convexHull_extremePoints] at hh; exact fun x hx => hh hx
    let F : Set (Fin k → ℝ) := {x ∈ Q | ℓ x = ℓ v}
    have hFexp : IsExposedFace Q F :=
      ⟨fun _ hx => hx.1, AffineMap.const ℝ _ (ℓ v) - ℓ.toAffineMap,
        fun x hx => by change 0 ≤ ℓ v - ℓ x; linarith [hMle x hx],
        by ext x; change x ∈ Q ∧ ℓ x = ℓ v ↔ x ∈ Q ∧ ℓ v - ℓ x = 0
           exact and_congr_right fun _ => by constructor <;> intro h <;> linarith⟩
    obtain ⟨hFext, hFpoly⟩ := exposedFace_extremePoints hPoly hFexp
    have hvF : v ∈ F.extremePoints ℝ := by rw [hFext]; exact ⟨⟨hv.1, rfl⟩, hv⟩
    have hwF : w ∈ F.extremePoints ℝ := by rw [hFext]; exact ⟨⟨hw.1, heq⟩, hw⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_strict_exposing_vertex hFpoly hwF
    obtain ⟨u, huF, hlu, hedge⟩ := exists_edge_increasing hFpoly hvF ℓ₀ ⟨w, hwF, hℓ₀ v hvF hne.symm⟩
    have huv : v ≠ u := fun h => by rw [h] at hlu; linarith
    have hEdgeQ : EdgeRel Q v u :=
      ⟨hv, (hFext ▸ huF).2, huv,
        ⟨isExposedFace_trans_of_isPolytope hPoly hFexp hedge.1, hedge.2.1, hedge.2.2⟩⟩
    obtain ⟨j, c, hcnz, hvu⟩ := hg_cov v u hEdgeQ
    have hℓ0 : ℓ (u - v) = 0 := by rw [map_sub, huF.1.2, sub_self]
    rw [hvu, map_smul, smul_eq_mul] at hℓ0
    exact hgen j ((mul_eq_zero.mp hℓ0).resolve_left hcnz)
  let vZ : ((Fin k → ℝ) →ₗ[ℝ] ℝ) → (Fin k → ℝ) := fun ℓ =>
    ∑ j : Fin m, if 0 < ℓ (g j) then g j else 0
  -- Step 4a: Same signs on all g j => same unique maximizer on Q (hence same vQ - vZ)
  have hsame_sign : ∀ (ℓ₁ ℓ₂ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (v₁ v₂ : Fin k → ℝ),
      IsGen ℓ₁ → IsGen ℓ₂ →
      (∀ j, (0 < ℓ₁ (g j)) ↔ (0 < ℓ₂ (g j))) →
      v₁ ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ v₁ → ℓ₁ w < ℓ₁ v₁) →
      v₂ ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ v₂ → ℓ₂ w < ℓ₂ v₂) →
      v₁ = v₂ := by
    intro ℓ₁ ℓ₂ v₁ v₂ hg₁ hg₂ hsign hv₁ h1 hv₂ h2
    let γ : ℝ → ((Fin k → ℝ) →ₗ[ℝ] ℝ) := fun t => (1 - t) • ℓ₁ + t • ℓ₂
    have hγ_gen : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsGen (γ t) := by
      intro t ⟨ht0, ht1⟩ j
      simp only [γ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne (hg₁ j) with hneg | hpos
      · have hneg2 : ℓ₂ (g j) < 0 := lt_of_le_of_ne (not_lt.mp fun h => not_lt.mpr hneg.le ((hsign j).mpr h)) (hg₂ j)
        have : (1 - t) * ℓ₁ (g j) + t * ℓ₂ (g j) < 0 := by
          rcases ht0.eq_or_lt with h0 | htp
          · rw [← h0]; linarith
          · nlinarith
        exact this.ne
      · have hpos2 : 0 < ℓ₂ (g j) := (hsign j).mp hpos
        have : 0 < (1 - t) * ℓ₁ (g j) + t * ℓ₂ (g j) := by
          rcases ht0.eq_or_lt with h0 | htp
          · rw [← h0]; linarith
          · nlinarith
        exact this.ne'
    let J : (Fin k → ℝ) → Set ℝ := fun v =>
      {t : ℝ | ∀ w ∈ Q.extremePoints ℝ, w ≠ v → γ t w < γ t v}
    have hJopen : ∀ v ∈ Q.extremePoints ℝ, IsOpen (J v) := fun v _ => by
      let S := V.erase v
      have hJeq : J v = ⋂ w ∈ S, {t : ℝ | (1 - t) * ℓ₁ w + t * ℓ₂ w <
          (1 - t) * ℓ₁ v + t * ℓ₂ v} := by
        ext t; simp only [J, γ, S, V, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase,
          hPoly.extremePoints_finite.mem_toFinset, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        exact ⟨fun h w hw => h w hw.2 hw.1, fun h w hw hne => h w ⟨hne, hw⟩⟩
      rw [hJeq]
      exact isOpen_biInter_finset fun w _ => isOpen_lt (by fun_prop) (by fun_prop)
    let O : Set ℝ := ⋃ w ∈ (Q.extremePoints ℝ \ {v₁}), J w
    have hOopen : IsOpen O := isOpen_biUnion fun w hw => hJopen w hw.1
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ J v₁ ∪ O := by
      intro t ht
      obtain ⟨w, hw, hγw⟩ := hex_unique_Q (γ t) (hγ_gen t ht)
      by_cases hw1 : w = v₁
      · subst hw1; left; exact hγw
      · right; exact Set.mem_biUnion ⟨hw, hw1⟩ hγw
    have hdisj : Disjoint (J v₁) O := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      obtain ⟨w, ⟨hwQ, hw1⟩, htw⟩ := Set.mem_iUnion₂.mp ht2
      linarith [ht1 w hwQ hw1, htw v₁ hv₁ (Ne.symm hw1)]
    have h0J : (0 : ℝ) ∈ J v₁ := fun w hw hne => by simpa [γ] using h1 w hw hne
    have hsub := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected.subset_left_of_subset_union
      (hJopen v₁ hv₁) hOopen hdisj hcov ⟨0, ⟨le_rfl, zero_le_one⟩, h0J⟩
    have h1J : (1 : ℝ) ∈ J v₁ := hsub ⟨zero_le_one, le_rfl⟩
    by_contra hne
    have hlt1 := h1J v₂ hv₂ (Ne.symm hne)
    have hlt2 := h2 v₁ hv₁ hne
    simp [γ] at hlt1; linarith
  -- Step 4b: Single-wall jump preserves vQ(ℓ) - vZ(ℓ)!
  have hsingle_wall : ∀ (j₀ : Fin m) (ℓ₁ ℓ₂ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (v₁ v₂ : Fin k → ℝ),
      IsGen ℓ₁ → IsGen ℓ₂ →
      ℓ₁ (g j₀) < 0 → 0 < ℓ₂ (g j₀) →
      (∀ j, j ≠ j₀ → ((0 < ℓ₁ (g j)) ↔ (0 < ℓ₂ (g j)))) →
      v₁ ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ v₁ → ℓ₁ w < ℓ₁ v₁) →
      v₂ ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ v₂ → ℓ₂ w < ℓ₂ v₂) →
      v₁ - vZ ℓ₁ = v₂ - vZ ℓ₂ := by
    intro j₀ ℓ₁ ℓ₂ v₁ v₂ hg₁ hg₂ hneg1 hpos2 hsame hv₁ h1 hv₂ h2
    let t₀ : ℝ := (-ℓ₁ (g j₀)) / (ℓ₂ (g j₀) - ℓ₁ (g j₀))
    have hdenom : 0 < ℓ₂ (g j₀) - ℓ₁ (g j₀) := by linarith
    have ht0_pos : 0 < t₀ := div_pos (by linarith) hdenom
    have ht0_lt1 : t₀ < 1 := (div_lt_one hdenom).mpr (by linarith)
    let ℓ₀ : (Fin k → ℝ) →ₗ[ℝ] ℝ := (1 - t₀) • ℓ₁ + t₀ • ℓ₂
    have hℓ₀_j0 : ℓ₀ (g j₀) = 0 := by
      simp only [ℓ₀, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t₀]
      field_simp [hdenom.ne']; ring
    have hℓ₀_same : ∀ j, j ≠ j₀ → ℓ₀ (g j) ≠ 0 ∧ ((0 < ℓ₀ (g j)) ↔ (0 < ℓ₁ (g j))) := by
      intro j hj
      simp only [ℓ₀, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne (hg₁ j) with hneg | hpos
      · have hneg2 : ℓ₂ (g j) < 0 := lt_of_le_of_ne
          (not_lt.mp fun h => not_lt.mpr hneg.le ((hsame j hj).mpr h)) (hg₂ j)
        have hlt : (1 - t₀) * ℓ₁ (g j) + t₀ * ℓ₂ (g j) < 0 := by nlinarith
        exact ⟨hlt.ne, ⟨fun h => absurd h (not_lt.mpr hlt.le), fun h => absurd h (not_lt.mpr hneg.le)⟩⟩
      · have hpos2' : 0 < ℓ₂ (g j) := (hsame j hj).mp hpos
        have hgt : 0 < (1 - t₀) * ℓ₁ (g j) + t₀ * ℓ₂ (g j) := by nlinarith
        exact ⟨hgt.ne', ⟨fun _ => hpos, fun _ => hgt⟩⟩
    obtain ⟨a, ha_ext, hag_ext, hℓ₀_le, hF₀_eq⟩ :=
      hbelt j₀ ℓ₀ hℓ₀_j0 (fun j hj => (hℓ₀_same j hj).1)
    -- Perturb ℓ₀ toward ℓ₁: unique maximizer is a, and same signs as ℓ₁ so v₁ = a!
    have hpert : ∀ (ℓ' : (Fin k → ℝ) →ₗ[ℝ] ℝ) (v' : Fin k → ℝ) (u_opt : Fin k → ℝ),
        IsGen ℓ' →
        (∀ j, j ≠ j₀ → ((0 < ℓ₀ (g j)) ↔ (0 < ℓ' (g j)))) →
        v' ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ v' → ℓ' w < ℓ' v') →
        u_opt ∈ ({a, a + g j₀} : Set (Fin k → ℝ)) →
        (∀ z ∈ ({a, a + g j₀} : Set (Fin k → ℝ)), z ≠ u_opt → ℓ' z < ℓ' u_opt) →
        v' = u_opt := by
      intro ℓ' v' u_opt hgen' hsame' hv' hstrict' hu_mem hu_strict
      have hu_ext : u_opt ∈ Q.extremePoints ℝ := by
        rcases hu_mem with rfl | rfl; exact ha_ext; exact hag_ext
      have hℓ₀_u : ℓ₀ u_opt = ℓ₀ a := by
        rcases hu_mem with rfl | rfl
        · rfl
        · rw [map_add, hℓ₀_j0, add_zero]
      let Voff := V.filter fun w => ℓ₀ w < ℓ₀ a
      let B : ℝ := 1 + ∑ w ∈ Voff, (|ℓ' w - ℓ' u_opt| + 1) / (ℓ₀ a - ℓ₀ w)
      have hBpos : 0 < B := by
        have hnn : 0 ≤ ∑ w ∈ Voff, (|ℓ' w - ℓ' u_opt| + 1) / (ℓ₀ a - ℓ₀ w) :=
          Finset.sum_nonneg fun w hw =>
            div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (sub_pos.mpr (Finset.mem_filter.mp hw).2).le
        linarith
      let ε : ℝ := B⁻¹
      have hεpos : 0 < ε := inv_pos.mpr hBpos
      let ℓp : (Fin k → ℝ) →ₗ[ℝ] ℝ := ℓ₀ + ε • ℓ'
      have hℓp_gen : IsGen ℓp := by
        intro j
        simp only [ℓp, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hj : j = j₀
        · subst hj; rw [hℓ₀_j0, zero_add]; exact mul_ne_zero hεpos.ne' (hgen' j)
        · rcases lt_or_gt_of_ne (hgen' j) with hneg | hpos
          · have hneg0 : ℓ₀ (g j) < 0 := lt_of_le_of_ne
              (not_lt.mp fun h => not_lt.mpr hneg.le ((hsame' j hj).mp h)) (hℓ₀_same j hj).1
            linarith [mul_neg_of_pos_of_neg hεpos hneg]
          · have hpos0 : 0 < ℓ₀ (g j) := (hsame' j hj).mpr hpos
            linarith [mul_pos hεpos hpos]
      have hℓp_same : ∀ j, (0 < ℓ' (g j)) ↔ (0 < ℓp (g j)) := by
        intro j
        simp only [ℓp, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hj : j = j₀
        · subst hj; rw [hℓ₀_j0, zero_add]; exact (mul_pos_iff_of_pos_left hεpos).symm
        · constructor
          · intro hp; have hp0 : 0 < ℓ₀ (g j) := (hsame' j hj).mpr hp; linarith [mul_pos hεpos hp]
          · intro hp; by_contra hle; push Not at hle
            have hneg : ℓ' (g j) < 0 := lt_of_le_of_ne hle (hgen' j)
            have hneg0 : ℓ₀ (g j) < 0 := lt_of_le_of_ne
              (not_lt.mp fun h => not_lt.mpr hneg.le ((hsame' j hj).mp h)) (hℓ₀_same j hj).1
            linarith [mul_neg_of_pos_of_neg hεpos hneg]
      have hℓp_opt : ∀ w ∈ Q.extremePoints ℝ, w ≠ u_opt → ℓp w < ℓp u_opt := by
        intro w hw hne
        by_cases hM : ℓ₀ w = ℓ₀ a
        · have hwF : w ∈ convexHull ℝ ({a, a + g j₀} : Set _) := by
            rw [← hF₀_eq]; exact ⟨hw.1, hM⟩
          have hw_pair : w ∈ ({a, a + g j₀} : Set _) := by
            have hw_ext : w ∈ (convexHull ℝ ({a, a + g j₀} : Set _)).extremePoints ℝ :=
              ⟨hwF, fun x hx y hy hseg => hw.2 (by rw [← hF₀_eq] at hx; exact hx.1)
                (by rw [← hF₀_eq] at hy; exact hy.1) hseg⟩
            exact extremePoints_convexHull_subset hw_ext
          simp only [ℓp, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hM, hℓ₀_u]
          have := hu_strict w hw_pair hne
          nlinarith
        · have hlt0 : ℓ₀ w < ℓ₀ a := lt_of_le_of_ne (hℓ₀_le w hw.1) hM
          have hwV : w ∈ Voff :=
            Finset.mem_filter.mpr ⟨hPoly.extremePoints_finite.mem_toFinset.mpr hw, hlt0⟩
          have hle : (|ℓ' w - ℓ' u_opt| + 1) / (ℓ₀ a - ℓ₀ w) ≤
              ∑ z ∈ Voff, (|ℓ' z - ℓ' u_opt| + 1) / (ℓ₀ a - ℓ₀ z) :=
            Finset.single_le_sum (f := fun z => (|ℓ' z - ℓ' u_opt| + 1) / (ℓ₀ a - ℓ₀ z))
              (fun z hz => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one)
                (sub_pos.mpr (Finset.mem_filter.mp hz).2).le) hwV
          have hltB : (|ℓ' w - ℓ' u_opt| + 1) / (ℓ₀ a - ℓ₀ w) < B := by linarith
          have hmul : |ℓ' w - ℓ' u_opt| + 1 < B * (ℓ₀ a - ℓ₀ w) := (div_lt_iff₀ (sub_pos.mpr hlt0)).mp hltB
          have hεmul : ε * (|ℓ' w - ℓ' u_opt| + 1) < ℓ₀ a - ℓ₀ w := by
            have := mul_lt_mul_of_pos_left hmul hεpos
            rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
          simp only [ℓp, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hℓ₀_u]
          have := le_abs_self (ℓ' w - ℓ' u_opt)
          nlinarith
      exact hsame_sign ℓ' ℓp v' u_opt hgen' hℓp_gen hℓp_same hv' hstrict' hu_ext hℓp_opt
    have hv₁_eq : v₁ = a := hpert ℓ₁ v₁ a hg₁ (fun j hj => (hℓ₀_same j hj).2) hv₁ h1
      (by simp) (by rintro z (rfl | rfl) hne; exact absurd rfl hne; rw [map_add]; linarith)
    have hv₂_eq : v₂ = a + g j₀ := hpert ℓ₂ v₂ (a + g j₀) hg₂
      (fun j hj => (hℓ₀_same j hj).2.trans (hsame j hj)) hv₂ h2
      (by simp) (by rintro z (rfl | rfl) hne; rw [map_add]; linarith; exact absurd rfl hne)
    have hvZ_diff : vZ ℓ₂ - vZ ℓ₁ = g j₀ := by
      dsimp [vZ]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos hpos2, ite_eq_right (not_lt.mpr hneg1.le), sub_zero]
      · intro j _ hj
        by_cases hp : 0 < ℓ₁ (g j)
        · rw [if_pos hp, if_pos ((hsame j hj).mp hp), sub_self]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hsame j hj).mpr h)), sub_self]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hv₁_eq, hv₂_eq]
    have : (a + g j₀) - vZ ℓ₂ = a - (vZ ℓ₂ - g j₀) := by abel
    rw [this]; congr 1
    have := eq_sub_of_add_eq (add_sub_cancel (vZ ℓ₁) (vZ ℓ₂))
    have hv1 : vZ ℓ₁ = vZ ℓ₂ - g j₀ := by rw [← hvZ_diff]; abel
    exact hv1
  -- Step 4c: Any segment [ℓa, ℓb] with distinct wall crossing times preserves vQ - vZ!
  have hseg_const : ∀ (n : ℕ) (ℓa ℓb : (Fin k → ℝ) →ₗ[ℝ] ℝ) (va vb : Fin k → ℝ),
      IsGen ℓa → IsGen ℓb →
      (Finset.univ.filter fun j : Fin m => (0 < ℓa (g j)) ≠ (0 < ℓb (g j))).card = n →
      (∀ i j : Fin m, i ≠ j → ℓa (g j) * ℓb (g i) ≠ ℓa (g i) * ℓb (g j)) →
      va ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ va → ℓa w < ℓa va) →
      vb ∈ Q.extremePoints ℝ → (∀ w ∈ Q.extremePoints ℝ, w ≠ vb → ℓb w < ℓb vb) →
      va - vZ ℓa = vb - vZ ℓb := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ℓa ℓb va vb hga hgb hcard hdist hva ha hvb hb
      let F : Finset (Fin m) := Finset.univ.filter fun j : Fin m => (0 < ℓa (g j)) ≠ (0 < ℓb (g j))
      by_cases hFempty : F = ∅
      · have hsame : ∀ j, (0 < ℓa (g j)) ↔ (0 < ℓb (g j)) := fun j => by
          by_contra hne
          have hm : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hne (by rw [h])⟩
          rw [hFempty] at hm; exact Finset.notMem_empty _ hm
        have hva_eq := hsame_sign ℓa ℓb va vb hga hgb hsame hva ha hvb hb
        have hvZ_eq : vZ ℓa = vZ ℓb := Finset.sum_congr rfl fun j _ => by
          by_cases hp : 0 < ℓa (g j)
          · rw [if_pos hp, if_pos ((hsame j).mp hp)]
          · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hsame j).mpr h))]
        rw [hva_eq, hvZ_eq]
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
        let crossTime : Fin m → ℝ := fun j => (-ℓa (g j)) / (ℓb (g j) - ℓa (g j))
        have hcross_bounds : ∀ j ∈ F, 0 < crossTime j ∧ crossTime j < 1 := by
          intro j hj
          have hflip : (0 < ℓa (g j)) ≠ (0 < ℓb (g j)) := (Finset.mem_filter.mp hj).2
          rcases lt_or_gt_of_ne (hga j) with hneg | hpos
          · have hposb : 0 < ℓb (g j) := by
              by_contra h; exact hflip (propext ⟨fun h1 => absurd h1 (not_lt.mpr hneg.le), fun h2 => absurd h2 h⟩)
            have hden : 0 < ℓb (g j) - ℓa (g j) := by linarith
            exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
          · have hnegb : ℓb (g j) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
              hflip (propext ⟨fun _ => h, fun _ => hpos⟩)) (hgb j)
            have hden : ℓb (g j) - ℓa (g j) < 0 := by linarith
            have h1 : 0 < (-ℓa (g j)) / (ℓb (g j) - ℓa (g j)) :=
              div_pos_of_neg_of_neg (by linarith) hden
            have h2 : (-ℓa (g j)) / (ℓb (g j) - ℓa (g j)) < 1 := by
              rw [div_lt_iff_of_neg hden]; linarith
            exact ⟨h1, h2⟩
        obtain ⟨j₀, hj₀F, hj₀min⟩ := Finset.exists_min_image F crossTime hFne
        let Frest := F.erase j₀
        let t_next : ℝ := if h : Frest.Nonempty then
          (Frest.image crossTime).min' (h.image _) else 1
        have ht0_lt_next : crossTime j₀ < t_next := by
          dsimp [t_next]; split_ifs with hne
          · rw [Finset.lt_min'_iff]
            intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
            have hj' := Finset.mem_erase.mp hj
            have hle := hj₀min j hj'.2
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hden1 : ℓb (g j₀) - ℓa (g j₀) ≠ 0 := by
              rcases lt_or_gt_of_ne (hga j₀) with h1 | h1
              · have h2 : 0 < ℓb (g j₀) := by
                  by_contra h; exact (Finset.mem_filter.mp hj₀F).2 (propext ⟨fun h' => absurd h' (not_lt.mpr h1.le), fun h' => absurd h' h⟩)
                linarith
              · have h2 : ℓb (g j₀) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
                  (Finset.mem_filter.mp hj₀F).2 (propext ⟨fun _ => h, fun _ => h1⟩)) (hgb j₀)
                linarith
            have hden2 : ℓb (g j) - ℓa (g j) ≠ 0 := by
              rcases lt_or_gt_of_ne (hga j) with h1 | h1
              · have h2 : 0 < ℓb (g j) := by
                  by_contra h; exact (Finset.mem_filter.mp hj'.2).2 (propext ⟨fun h' => absurd h' (not_lt.mpr h1.le), fun h' => absurd h' h⟩)
                linarith
              · have h2 : ℓb (g j) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
                  (Finset.mem_filter.mp hj'.2).2 (propext ⟨fun _ => h, fun _ => h1⟩)) (hgb j)
                linarith
            dsimp [crossTime] at heq
            field_simp [hden1, hden2] at heq
            exact hdist j₀ j hj'.1.symm (by linarith)
          · exact (hcross_bounds j₀ hj₀F).2
        let t_mid : ℝ := (crossTime j₀ + t_next) / 2
        have ht_mid_gt : crossTime j₀ < t_mid := by dsimp [t_mid]; linarith
        have ht_mid_lt_next : t_mid < t_next := by dsimp [t_mid]; linarith
        have ht_mid_lt1 : t_mid < 1 := by
          have hnext_le : t_next ≤ 1 := by
            dsimp [t_next]; split_ifs with hne
            · obtain ⟨j, hj⟩ := hne
              exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj))
                (hcross_bounds j (Finset.mem_erase.mp hj).2).2.le
            · exact le_rfl
          linarith
        have ht_mid_pos : 0 < t_mid := lt_trans (hcross_bounds j₀ hj₀F).1 ht_mid_gt
        let ℓm : (Fin k → ℝ) →ₗ[ℝ] ℝ := (1 - t_mid) • ℓa + t_mid • ℓb
        have hℓm_val : ∀ j, ℓm (g j) = (1 - t_mid) * ℓa (g j) + t_mid * ℓb (g j) := fun j => by
          simp [ℓm]
        have hℓm_j0_sign : (0 < ℓm (g j₀)) ↔ (0 < ℓb (g j₀)) := by
          rw [hℓm_val]
          have hflip := (Finset.mem_filter.mp hj₀F).2
          rcases lt_or_gt_of_ne (hga j₀) with hneg | hpos
          · have hposb : 0 < ℓb (g j₀) := by
              by_contra h; exact hflip (propext ⟨fun h1 => absurd h1 (not_lt.mpr hneg.le), fun h2 => absurd h2 h⟩)
            have hden : 0 < ℓb (g j₀) - ℓa (g j₀) := by linarith
            have hgt : -ℓa (g j₀) < t_mid * (ℓb (g j₀) - ℓa (g j₀)) := (div_lt_iff₀ hden).mp ht_mid_gt
            exact ⟨fun _ => hposb, fun _ => by nlinarith⟩
          · have hnegb : ℓb (g j₀) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
              hflip (propext ⟨fun _ => h, fun _ => hpos⟩)) (hgb j₀)
            have hden : ℓb (g j₀) - ℓa (g j₀) < 0 := by linarith
            have hlt : t_mid * (ℓb (g j₀) - ℓa (g j₀)) < -ℓa (g j₀) := (div_lt_iff_of_neg hden).mp ht_mid_gt
            have hm_neg : (1 - t_mid) * ℓa (g j₀) + t_mid * ℓb (g j₀) < 0 := by nlinarith
            exact ⟨fun h => absurd h (not_lt.mpr hm_neg.le), fun h => absurd h (not_lt.mpr hnegb.le)⟩
        have hℓm_other_sign : ∀ j, j ≠ j₀ → ℓm (g j) ≠ 0 ∧ ((0 < ℓm (g j)) ↔ (0 < ℓa (g j))) := by
          intro j hj
          rw [hℓm_val]
          by_cases hjF : j ∈ F
          · have hjrest : j ∈ Frest := Finset.mem_erase.mpr ⟨hj, hjF⟩
            have hnext_le : t_next ≤ crossTime j := by
              dsimp [t_next]; split_ifs with hne
              · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hjrest)
              · exact absurd ⟨j, hjrest⟩ hne
            have htm_lt : t_mid < crossTime j := lt_of_lt_of_le ht_mid_lt_next hnext_le
            have hflip := (Finset.mem_filter.mp hjF).2
            rcases lt_or_gt_of_ne (hga j) with hneg | hpos
            · have hposb : 0 < ℓb (g j) := by
                by_contra h; exact hflip (propext ⟨fun h1 => absurd h1 (not_lt.mpr hneg.le), fun h2 => absurd h2 h⟩)
              have hden : 0 < ℓb (g j) - ℓa (g j) := by linarith
              have hlt : t_mid * (ℓb (g j) - ℓa (g j)) < -ℓa (g j) := (lt_div_iff₀ hden).mp htm_lt
              have hm_neg : (1 - t_mid) * ℓa (g j) + t_mid * ℓb (g j) < 0 := by nlinarith
              exact ⟨hm_neg.ne, ⟨fun h => absurd h (not_lt.mpr hm_neg.le), fun h => absurd h (not_lt.mpr hneg.le)⟩⟩
            · have hnegb : ℓb (g j) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
                hflip (propext ⟨fun _ => h, fun _ => hpos⟩)) (hgb j)
              have hden : ℓb (g j) - ℓa (g j) < 0 := by linarith
              have hgt : -ℓa (g j) < t_mid * (ℓb (g j) - ℓa (g j)) := (lt_div_iff_of_neg hden).mp htm_lt
              have hm_pos : 0 < (1 - t_mid) * ℓa (g j) + t_mid * ℓb (g j) := by nlinarith
              exact ⟨hm_pos.ne', ⟨fun _ => hpos, fun _ => hm_pos⟩⟩
          · have hsame_j : (0 < ℓa (g j)) ↔ (0 < ℓb (g j)) := by
              by_contra hne; exact hjF (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hne (by rw [h])⟩)
            rcases lt_or_gt_of_ne (hga j) with hneg | hpos
            · have hnegb : ℓb (g j) < 0 := lt_of_le_of_ne
                (not_lt.mp fun h => not_lt.mpr hneg.le (hsame_j.mpr h)) (hgb j)
              have hm_neg : (1 - t_mid) * ℓa (g j) + t_mid * ℓb (g j) < 0 := by nlinarith
              exact ⟨hm_neg.ne, ⟨fun h => absurd h (not_lt.mpr hm_neg.le), fun h => absurd h (not_lt.mpr hneg.le)⟩⟩
            · have hposb : 0 < ℓb (g j) := hsame_j.mp hpos
              have hm_pos : 0 < (1 - t_mid) * ℓa (g j) + t_mid * ℓb (g j) := by nlinarith
              exact ⟨hm_pos.ne', ⟨fun _ => hpos, fun _ => hm_pos⟩⟩
        have hgm : IsGen ℓm := fun j => by
          by_cases hj : j = j₀
          · subst hj; rw [hℓm_val]
            have hflip := (Finset.mem_filter.mp hj₀F).2
            rcases lt_or_gt_of_ne (hga j) with hneg | hpos
            · have hposb : 0 < ℓb (g j) := by
                by_contra h; exact hflip (propext ⟨fun h1 => absurd h1 (not_lt.mpr hneg.le), fun h2 => absurd h2 h⟩)
              have hposm : 0 < ℓm (g j) := hℓm_j0_sign.mpr hposb
              rw [hℓm_val] at hposm; exact hposm.ne'
            · have hnegb : ℓb (g j) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
                hflip (propext ⟨fun _ => h, fun _ => hpos⟩)) (hgb j)
              have hden : ℓb (g j) - ℓa (g j) < 0 := by linarith
              have hlt : t_mid * (ℓb (g j) - ℓa (g j)) < -ℓa (g j) := (div_lt_iff_of_neg hden).mp ht_mid_gt
              have : (1 - t_mid) * ℓa (g j) + t_mid * ℓb (g j) < 0 := by nlinarith
              exact this.ne
          · exact (hℓm_other_sign j hj).1
        obtain ⟨vm, hvm, hm⟩ := hex_unique_Q ℓm hgm
        have hstep1 : va - vZ ℓa = vm - vZ ℓm := by
          rcases lt_or_gt_of_ne (hga j₀) with hneg | hpos
          · have hposb : 0 < ℓb (g j₀) := by
              by_contra h; exact (Finset.mem_filter.mp hj₀F).2 (propext ⟨fun h1 => absurd h1 (not_lt.mpr hneg.le), fun h2 => absurd h2 h⟩)
            exact hsingle_wall j₀ ℓa ℓm va vm hga hgm hneg (hℓm_j0_sign.mpr hposb)
              (fun j hj => (hℓm_other_sign j hj).2.symm) hva ha hvm hm
          · have hnegb : ℓb (g j₀) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
              (Finset.mem_filter.mp hj₀F).2 (propext ⟨fun _ => h, fun _ => hpos⟩)) (hgb j₀)
            have hnegm : ℓm (g j₀) < 0 := lt_of_le_of_ne (not_lt.mp fun h =>
              not_lt.mpr hnegb.le (hℓm_j0_sign.mp h)) (hgm j₀)
            exact (hsingle_wall j₀ ℓm ℓa vm va hgm hga hnegm hpos
              (fun j hj => (hℓm_other_sign j hj).2) hvm hm hva ha).symm
        have hF_mid : (Finset.univ.filter fun j : Fin m => (0 < ℓm (g j)) ≠ (0 < ℓb (g j))) = Frest := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Frest, Finset.mem_erase, F]
          by_cases hj : j = j₀
          · subst hj; simp [hℓm_j0_sign]
          · simp [hj, (hℓm_other_sign j hj).2]
        have hcard_mid : (Finset.univ.filter fun j : Fin m => (0 < ℓm (g j)) ≠ (0 < ℓb (g j))).card = n - 1 := by
          rw [hF_mid, Finset.card_erase_of_mem hj₀F, hcard]
        have hdist_mid : ∀ i j : Fin m, i ≠ j → ℓm (g j) * ℓb (g i) ≠ ℓm (g i) * ℓb (g j) := by
          intro i j hij heq
          rw [hℓm_val j, hℓm_val i] at heq
          have h1 : (1 - t_mid) * (ℓa (g j) * ℓb (g i) - ℓa (g i) * ℓb (g j)) = 0 := by linarith
          have h2 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr ht_mid_lt1.ne')
          exact hdist i j hij (sub_eq_zero.mp h2)
        have hpos_n : 0 < n := by rw [← hcard]; exact Finset.card_pos.mpr hFne
        have hstep2 := ih (n - 1) (by omega) ℓm ℓb vm vb hgm hgb hcard_mid hdist_mid hvm hm hvb hb
        exact hstep1.trans hstep2
  -- Step 5: Any two generic ℓ₁, ℓ₂ are joined by a 2-segment path via a generic ℓ₃!
  have hconst_all : ∃ c : Fin k → ℝ, ∀ ℓ, IsGen ℓ →
      ∀ v ∈ Q.extremePoints ℝ, (∀ w ∈ Q.extremePoints ℝ, w ≠ v → ℓ w < ℓ v) →
        v = c + vZ ℓ := by
    let Gfin : Finset (Fin k → ℝ) := Finset.univ.image g
    obtain ⟨ℓ₁, hℓ₁⟩ := exists_linear_avoiding_nonzero Gfin fun z hz => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hg_ne j
    have hg₁ : IsGen ℓ₁ := fun j => hℓ₁ (g j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    obtain ⟨v₁, hv₁, h1⟩ := hex_unique_Q ℓ₁ hg₁
    refine ⟨v₁ - vZ ℓ₁, fun ℓ₂ hg₂ v₂ hv₂ h2 => ?_⟩
    -- Pick ℓ₃ avoiding g j and all cross-vectors for both ℓ₁ and ℓ₂!
    let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
    let S₁ : Finset (Fin k → ℝ) := pairs.image fun p => ℓ₁ (g p.2) • g p.1 - ℓ₁ (g p.1) • g p.2
    let S₂ : Finset (Fin k → ℝ) := pairs.image fun p => ℓ₂ (g p.2) • g p.1 - ℓ₂ (g p.1) • g p.2
    have hSnz : ∀ ℓ, IsGen ℓ → ∀ p ∈ pairs, ℓ (g p.2) • g p.1 - ℓ (g p.1) • g p.2 ≠ 0 := by
      intro ℓ hgen ⟨i, j⟩ hp h0
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2
      have heq : ℓ (g j) • g i = ℓ (g i) • g j := sub_eq_zero.mp h0
      have h1 := congrArg (fun z => (ℓ (g j))⁻¹ • z) heq
      simp only [inv_smul_smul₀ (hgen j), smul_smul] at h1
      exact hg_np.2 i j hij ⟨(ℓ (g j))⁻¹ * ℓ (g i), h1⟩
    obtain ⟨ℓ₃, hℓ₃⟩ := exists_linear_avoiding_nonzero (Gfin ∪ S₁ ∪ S₂) fun z hz => by
      rcases Finset.mem_union.mp hz with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; exact hg_ne j
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2; exact hSnz ℓ₁ hg₁ p hp
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3; exact hSnz ℓ₂ hg₂ p hp
    have hg₃ : IsGen ℓ₃ := fun j => hℓ₃ (g j)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have hdist13 : ∀ i j : Fin m, i ≠ j → ℓ₁ (g j) * ℓ₃ (g i) ≠ ℓ₁ (g i) * ℓ₃ (g j) := by
      intro i j hij heq
      have hmem : ℓ₁ (g j) • g i - ℓ₁ (g i) • g j ∈ Gfin ∪ S₁ ∪ S₂ :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      have hnz := hℓ₃ _ hmem
      simp only [map_sub, map_smul, smul_eq_mul] at hnz
      exact hnz (sub_eq_zero.mpr heq)
    have hdist32 : ∀ i j : Fin m, i ≠ j → ℓ₃ (g j) * ℓ₂ (g i) ≠ ℓ₃ (g i) * ℓ₂ (g j) := by
      intro i j hij heq
      have hmem : ℓ₂ (g j) • g i - ℓ₂ (g i) • g j ∈ Gfin ∪ S₁ ∪ S₂ :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
      have hnz := hℓ₃ _ hmem
      simp only [map_sub, map_smul, smul_eq_mul] at hnz
      exact hnz (sub_eq_zero.mpr (by linarith))
    obtain ⟨v₃, hv₃, h3⟩ := hex_unique_Q ℓ₃ hg₃
    have heq13 := hseg_const _ ℓ₁ ℓ₃ v₁ v₃ hg₁ hg₃ rfl hdist13 hv₁ h1 hv₃ h3
    have heq32 := hseg_const _ ℓ₃ ℓ₂ v₃ v₂ hg₃ hg₂ rfl hdist32 hv₃ h3 hv₂ h2
    have heq12 := heq13.trans heq32
    rw [heq12]; abel
  obtain ⟨c, hc_gen⟩ := hconst_all
  -- Step 6: Deduce Q = (fun x => c + x) '' zonotopeFrom g!
  have hZ_conv : Convex ℝ (zonotopeFrom g) := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨fun j => a * t₁ j + b * t₂ j, fun j => ?_, ?_⟩
    · exact ⟨by nlinarith [(ht₁ j).1, (ht₂ j).1], by nlinarith [(ht₁ j).2, (ht₂ j).2]⟩
    · simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have hZ_poly : IsPolytope (zonotopeFrom g) := by
    let corners : Finset (Fin k → ℝ) := (Finset.univ : Finset (Fin m → Bool)).image
      fun b => ∑ j : Fin m, if b j then g j else 0
    refine ⟨corners, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      let w : (Fin m → Bool) → ℝ := fun b => ∏ j : Fin m, if b j then t j else 1 - t j
      have hw_nn : ∀ b, 0 ≤ w b := fun b =>
        Finset.prod_nonneg fun j _ => by split_ifs; exact (ht j).1; linarith [(ht j).2]
      have hw_sum : ∑ b : Fin m → Bool, w b = 1 := by
        have h := Fintype.prod_sum (fun (j : Fin m) (s : Bool) => if s then t j else 1 - t j)
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
          Finset.prod_const_one] at h
        exact h.symm
      have hw_pt : ∑ b : Fin m → Bool, w b • (∑ j : Fin m, if b j then g j else 0) =
          ∑ j : Fin m, t j • g j := by
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfactor : ∀ b : Fin m → Bool, w b • (if b j then g j else 0) =
            (w b * if b j then (1 : ℝ) else 0) • g j := fun b => by
          by_cases hb : b j <;> simp [hb]
        simp_rw [hfactor, ← Finset.sum_smul]
        congr 1
        have h := Fintype.prod_sum (fun (i : Fin m) (s : Bool) =>
          (if s then t i else 1 - t i) * (if i = j then (if s then (1 : ℝ) else 0) else 1))
        have hL : (∏ i : Fin m, ∑ s : Bool,
            (if s then t i else 1 - t i) * (if i = j then (if s then (1 : ℝ) else 0) else 1)) = t j := by
          rw [Finset.prod_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hL] at h; rw [h]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp [w]
        rw [Finset.prod_mul_distrib]; congr 1
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [← hw_pt]
      exact (convex_convexHull ℝ _).sum_mem (fun b _ => hw_nn b) hw_sum fun b _ =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    · refine convexHull_min ?_ hZ_conv
      intro z hz; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      refine ⟨fun j => if b j then 1 else 0, fun j => by dsimp only; split_ifs <;> simp, ?_⟩
      refine Finset.sum_congr rfl fun j _ => by by_cases hb : b j <;> simp [hb]
  have hvZ_mem : ∀ ℓ, vZ ℓ ∈ zonotopeFrom g := fun ℓ =>
    ⟨fun j => if 0 < ℓ (g j) then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
      Finset.sum_congr rfl fun j _ => by by_cases hp : 0 < ℓ (g j) <;> simp [hp]⟩
  have hvZ_unique : ∀ ℓ, IsGen ℓ → ∀ z ∈ zonotopeFrom g, z ≠ vZ ℓ → ℓ z < ℓ (vZ ℓ) := by
    rintro ℓ hgen _ ⟨t, ht, rfl⟩ hne
    rw [map_sum, map_sum]
    have hle_j : ∀ j : Fin m, ℓ (t j • g j) ≤ ℓ (if 0 < ℓ (g j) then g j else 0) := fun j => by
      rw [map_smul, smul_eq_mul]
      by_cases hp : 0 < ℓ (g j)
      · rw [if_pos hp]; nlinarith [(ht j).2]
      · rw [ite_eq_right hp, map_zero]
        have hneg : ℓ (g j) < 0 := lt_of_le_of_ne (not_lt.mp hp) (hgen j)
        nlinarith [(ht j).1]
    have hex_lt : ∃ j : Fin m, ℓ (t j • g j) < ℓ (if 0 < ℓ (g j) then g j else 0) := by
      by_contra hall; push Not at hall
      apply hne
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq := le_antisymm (hle_j j) (hall j)
      rw [map_smul, smul_eq_mul] at heq
      by_cases hp : 0 < ℓ (g j)
      · rw [ite_eq_left hp] at heq ⊢
        have ht1 : t j = 1 := by nlinarith
        rw [ht1, one_smul]
      · rw [ite_eq_right hp, map_zero] at heq
        rw [ite_eq_right hp]
        have hneg : ℓ (g j) < 0 := lt_of_le_of_ne (not_lt.mp hp) (hgen j)
        have ht0 : t j = 0 := by nlinarith
        rw [ht0, zero_smul]
    obtain ⟨j₀, hj₀⟩ := hex_lt
    exact Finset.sum_lt_sum (fun j _ => hle_j j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
  refine ⟨c, m, g, hg_np, fun j => ?_, ?_⟩
  · obtain ⟨a, b, hab, hba⟩ := hg_edge_rel j
    exact ⟨convexHull ℝ {a, b}, hab.2.2.2, a, subset_convexHull ℝ _ (by simp),
      b, subset_convexHull ℝ _ (by simp), hba⟩
  · apply Set.Subset.antisymm
    · have hverts : Q.extremePoints ℝ ⊆ (fun x => c + x) '' zonotopeFrom g := by
        intro v hv
        obtain ⟨ℓ₀, hℓ₀⟩ := exists_strict_exposing_vertex hPoly hv
        let A : Finset (Fin k → ℝ) := (V.erase v).image fun w => v - w
        let S : Finset (Fin k → ℝ) := Finset.univ.image g
        obtain ⟨ℓ, hℓA, hℓS⟩ := exists_linear_in_open_cone_avoiding A S ℓ₀
          (fun z hz => by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            have hw' := Finset.mem_erase.mp hw
            rw [map_sub]; exact sub_pos.mpr (hℓ₀ w (hPoly.extremePoints_finite.mem_toFinset.mp hw'.2) hw'.1))
          (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hg_ne j)
        have hgen : IsGen ℓ := fun j => hℓS (g j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hstrict : ∀ w ∈ Q.extremePoints ℝ, w ≠ v → ℓ w < ℓ v := fun w hw hne => by
          have hpos := hℓA (v - w) (Finset.mem_image.mpr
            ⟨w, Finset.mem_erase.mpr ⟨hne, hPoly.extremePoints_finite.mem_toFinset.mpr hw⟩, rfl⟩)
          rw [map_sub] at hpos; linarith
        have hv_eq := hc_gen ℓ hgen v hv hstrict
        exact ⟨vZ ℓ, hvZ_mem ℓ, hv_eq.symm⟩
      have hconv_img : Convex ℝ ((fun x => c + x) '' zonotopeFrom g) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
        refine ⟨a • x + b • y, hZ_conv hx hy ha hb hab, ?_⟩
        calc c + (a • x + b • y) = (a + b) • c + (a • x + b • y) := by rw [hab, one_smul]
          _ = a • (c + x) + b • (c + y) := by rw [add_smul, smul_add, smul_add]; abel
      have hh := convexHull_min hverts hconv_img
      rwa [hPoly.convexHull_extremePoints] at hh
    · have hvertsZ : (zonotopeFrom g).extremePoints ℝ ⊆ (fun x => c + x) ⁻¹' Q := by
        intro w hw
        obtain ⟨ℓ₀, hℓ₀⟩ := exists_strict_exposing_vertex hZ_poly hw
        let VZ := hZ_poly.extremePoints_finite.toFinset
        let A : Finset (Fin k → ℝ) := (VZ.erase w).image fun z => w - z
        let S : Finset (Fin k → ℝ) := Finset.univ.image g
        obtain ⟨ℓ, hℓA, hℓS⟩ := exists_linear_in_open_cone_avoiding A S ℓ₀
          (fun z hz => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            have hu' := Finset.mem_erase.mp hu
            rw [map_sub]; exact sub_pos.mpr (hℓ₀ u (hZ_poly.extremePoints_finite.mem_toFinset.mp hu'.2) hu'.1))
          (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hg_ne j)
        have hgen : IsGen ℓ := fun j => hℓS (g j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hw_max : ∀ z ∈ zonotopeFrom g, ℓ z ≤ ℓ w := by
          have hc' : Convex ℝ {z | ℓ z ≤ ℓ w} := by
            intro x hx y hy s t hs ht hst
            change ℓ (s • x + t • y) ≤ ℓ w
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have : ℓ w = s * ℓ w + t * ℓ w := by rw [← add_mul, hst, one_mul]
            linarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
          have hh := convexHull_min (show (zonotopeFrom g).extremePoints ℝ ⊆ {z | ℓ z ≤ ℓ w} from
            fun u hu => by
              change ℓ u ≤ ℓ w
              by_cases huw : u = w
              · rw [huw]
              · have hpos := hℓA (w - u) (Finset.mem_image.mpr
                  ⟨u, Finset.mem_erase.mpr ⟨huw, hZ_poly.extremePoints_finite.mem_toFinset.mpr hu⟩, rfl⟩)
                rw [map_sub] at hpos; linarith) hc'
          rw [hZ_poly.convexHull_extremePoints] at hh; exact fun z hz => hh hz
        have hw_eq : w = vZ ℓ := by
          by_contra hne
          have h1 := hvZ_unique ℓ hgen w hw.1 hne
          have h2 := hw_max (vZ ℓ) (hvZ_mem ℓ)
          linarith
        obtain ⟨v, hv, hstrict⟩ := hex_unique_Q ℓ hgen
        have hv_eq := hc_gen ℓ hgen v hv hstrict
        change c + w ∈ Q
        rw [hw_eq, ← hv_eq]; exact hv.1
      have hconv_pre : Convex ℝ ((fun x => c + x) ⁻¹' Q) := by
        intro x hx y hy a b ha hb hab
        change c + (a • x + b • y) ∈ Q
        have : c + (a • x + b • y) = a • (c + x) + b • (c + y) := by
          calc c + (a • x + b • y) = (a + b) • c + (a • x + b • y) := by rw [hab, one_smul]
            _ = a • (c + x) + b • (c + y) := by rw [add_smul, smul_add, smul_add]; abel
        rw [this]; exact hPoly.convex hx hy ha hb hab
      have hh := convexHull_min hvertsZ hconv_pre
      rw [hZ_poly.convexHull_extremePoints] at hh
      rintro _ ⟨z, hz, rfl⟩; exact hh hz

end Zonotope

/-- Lemma 5.1 (Polytopes with centrally symmetric 2-faces):
Let `Q ⊆ ℝ^k` (`k ≥ 1`) be a `k`-polytope all of whose 2-faces are centrally symmetric
(including `Q` itself when `k = 2`). Then `Q` is a translate of `zonotopeFrom g` for pairwise
nonparallel edge vectors `g_1, ..., g_m` of `Q`. -/
theorem lemma_5_1_zonotope {k : ℕ} (hk : 1 ≤ k)
    {Q : Set (Fin k → ℝ)} (hPoly : IsPolytope Q) (hBody : IsConvexBody Q)
    (hsym : ∀ F, IsTwoFace Q F → IsCentrallySymmetric F) :
    ∃ (c : Fin k → ℝ) (m : ℕ) (g : Fin m → (Fin k → ℝ)),
      PairwiseNonparallel g ∧
      (∀ j : Fin m, ∃ e, IsEdge Q e ∧ ∃ a ∈ e, ∃ b ∈ e, b - a = g j) ∧
      Q = (fun x => c + x) '' zonotopeFrom g := by
  by_cases h : k = 1
  · subst k
    exact zonotope_one hBody
  · exact zonotope_higher (by omega) hPoly hBody hsym

private lemma projection_no_triangles {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ) :
    HasNoTriangularTwoFaces (π '' K) := by
  intro T ⟨⟨hTexp, hTne, hTdim⟩, hTcard⟩
  have hQpoly : IsPolytope (π '' K) := poly_linear_image hPoly π
  obtain ⟨hText, hTpoly⟩ := exposedFace_extremePoints hQpoly hTexp
  have hTfin := hTpoly.extremePoints_finite
  have hcard_fin : hTfin.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hTfin]; exact hTcard
  obtain ⟨q₁, q₂, q₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard_fin
  have hText_eq : T.extremePoints ℝ = {q₁, q₂, q₃} := by
    ext x; rw [← hTfin.mem_toFinset, hset]; simp
  have hTeq : T = convexHull ℝ ({q₁, q₂, q₃} : Set (Fin k → ℝ)) := by
    rw [← hTpoly.convexHull_extremePoints, hText_eq]
  have hq_ext : ∀ i : Fin 3, ![q₁, q₂, q₃] i ∈ (π '' K).extremePoints ℝ := by
    intro i
    have hm : ![q₁, q₂, q₃] i ∈ T.extremePoints ℝ := by
      rw [hText_eq]; fin_cases i <;> simp
    exact (hText ▸ hm).2
  have hq_span : vectorSpan ℝ T = Submodule.span ℝ {q₂ - q₁, q₃ - q₁} := by
    rw [hTeq, vectorSpan_convexHull_eq]
    apply le_antisymm
    · apply span_le_of_differences
      rintro x (hx | hx | hx) y (hy | hy | hy)
      · rw [hx, hy]; simp
      · rw [hx, hy]; have : q₁ - q₂ = -(q₂ - q₁) := by abel
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [hx, hy]; have : q₁ - q₃ = -(q₃ - q₁) := by abel
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [hx, hy]; exact Submodule.subset_span (by simp)
      · rw [hx, hy]; simp
      · rw [hx, hy]; have : q₂ - q₃ = (q₂ - q₁) - (q₃ - q₁) := by abel
        rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hx, hy]; exact Submodule.subset_span (by simp)
      · rw [hx, hy]; have : q₃ - q₂ = (q₃ - q₁) - (q₂ - q₁) := by abel
        rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hx, hy]; simp
    · rw [Submodule.span_le]
      rintro x (hx | hx)
      · rw [hx]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
      · rw [hx]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hq_ind : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁] :=
    linearIndependent_pair_of_finrank_two (by rw [← hq_span]; exact hTdim)
  let Fs : Fin 3 → Set (LinearMap.ker π) := fun i => fiberInKer K π σ (![q₁, q₂, q₃] i)
  obtain ⟨lam, hlam⟩ := exists_unique_max_on_finset_polytopes Fs
    (fun i => vertex_fiber_polytope hPoly π σ hπσ (hq_ext i))
    (fun i => fiber_nonempty π σ hπσ (hq_ext i).1)
  choose u hu_ext hu_strict using hlam
  obtain ⟨α, hα1, hα2, hα3⟩ :=
    exists_affine_on_triple hq_ind (-lam (u 0)) (-lam (u 1)) (-lam (u 2))
  have ⟨hTsubQ, φT, hφTnn, hTeq'⟩ := hTexp
  let H : Set (Fin d → ℝ) := {x ∈ K | φT (π x) = 0}
  have hHexp : IsExposedFace K H := by
    refine ⟨fun _ hx => hx.1, φT.comp π.toAffineMap,
      fun x hx => hφTnn (π x) ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨hHext, hHpoly⟩ := exposedFace_extremePoints hPoly hHexp
  let R := residual π σ hπσ
  let ψ : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    -(α.comp π.toAffineMap + (lam.comp R).toAffineMap)
  have hψ_eval : ∀ x, ψ x = -(α (π x) + lam (R x)) := fun _ => rfl
  let w : Fin 3 → (Fin d → ℝ) := fun i => σ (![q₁, q₂, q₃] i) + (u i).1
  have hπw : ∀ i, π (w i) = ![q₁, q₂, q₃] i := fun i => by
    change π (σ (![q₁, q₂, q₃] i) + (u i).1) = ![q₁, q₂, q₃] i
    rw [map_add, right_inverse_apply π σ hπσ, show π (u i).1 = 0 from (u i).2, add_zero]
  have hw_mem : ∀ i, w i ∈ H := by
    intro i
    have hKmem : w i ∈ K := (hu_ext i).1
    have hTmem : ![q₁, q₂, q₃] i ∈ T := by
      have : ![q₁, q₂, q₃] i ∈ T.extremePoints ℝ := by
        rw [hText_eq]; fin_cases i <;> simp
      exact this.1
    exact ⟨hKmem, by rw [hπw i]; exact (hTeq' ▸ hTmem).2⟩
  have hψ_vert : ∀ v ∈ H.extremePoints ℝ, 0 ≤ ψ v ∧ (ψ v = 0 ↔ v ∈ ({w 0, w 1, w 2} : Set _)) := by
    intro v hv
    have hvK : v ∈ K.extremePoints ℝ := (hHext ▸ hv).2
    have hπv_T : π v ∈ T := by
      rw [hTeq']; exact ⟨⟨v, hvK.1, rfl⟩, hv.1.2⟩
    have hπv_ext : π v ∈ T.extremePoints ℝ := by
      rw [hText]; exact ⟨hπv_T, hvp v hvK⟩
    rw [hText_eq] at hπv_ext
    have hcase : ∃ i : Fin 3, π v = ![q₁, q₂, q₃] i := by
      rcases hπv_ext with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨i, hi⟩ := hcase
    have hRv_mem : R v ∈ Fs i := by
      dsimp [Fs]; rw [← hi]; exact residual_mem π σ hπσ hvK.1
    have hRv_ext : R v ∈ (Fs i).extremePoints ℝ := by
      refine extreme_of_left_aux hRv_mem fun y hy z hz a b ha hb hab he => ?_
      have hcomb : a • (σ (![q₁, q₂, q₃] i) + y.1) + b • (σ (![q₁, q₂, q₃] i) + z.1) = v := by
        have h1 : a • (σ (![q₁, q₂, q₃] i) + y.1) + b • (σ (![q₁, q₂, q₃] i) + z.1) =
            σ (![q₁, q₂, q₃] i) + (a • y + b • z).1 := by
          simp only [Submodule.coe_add, SetLike.val_smul, smul_add]
          have : a • σ (![q₁, q₂, q₃] i) + b • σ (![q₁, q₂, q₃] i) =
              σ (![q₁, q₂, q₃] i) := by rw [← add_smul, hab, one_smul]
          calc _ = (a • σ (![q₁, q₂, q₃] i) + b • σ (![q₁, q₂, q₃] i)) +
                (a • y.1 + b • z.1) := by abel
            _ = _ := by rw [this]
        rw [h1, he, ← hi]
        exact residual_reconstruct π σ hπσ v
      have heq := extreme_left_aux hvK hy hz ha hb hab hcomb
      have hsub := congrArg (residual π σ hπσ) heq
      rw [residual_mk] at hsub
      exact hsub
    have hα_val : α (![q₁, q₂, q₃] i) = -lam (u i) := by
      fin_cases i; exact hα1; exact hα2; exact hα3
    have hle : lam (R v) ≤ lam (u i) := by
      by_cases hEq : R v = u i
      · rw [hEq]
      · exact (hu_strict i (R v) hRv_ext hEq).le
    rw [hψ_eval, hi, hα_val]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h0
      have hEq : R v = u i := by
        by_contra hne
        have := hu_strict i (R v) hRv_ext hne
        linarith
      have hv_eq : v = w i := by
        dsimp [w]; rw [← hi, ← hEq]; exact (residual_reconstruct π σ hπσ v).symm
      rw [hv_eq]; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · have hπ0 : π (w 0) = q₁ := hπw 0
        have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exact absurd (hi.symm.trans hπ0) h12.symm
          · exact absurd (hi.symm.trans hπ0) h13.symm
        subst hi0
        have hR0 : R (w 0) = u 0 := residual_mk π σ hπσ q₁ (u 0)
        rw [hR0]; ring
      · have hπ1 : π (w 1) = q₂ := hπw 1
        have hi1 : i = 1 := by
          fin_cases i
          · exact absurd (hi.symm.trans hπ1) h12
          · rfl
          · exact absurd (hi.symm.trans hπ1) h23.symm
        subst hi1
        have hR1 : R (w 1) = u 1 := residual_mk π σ hπσ q₂ (u 1)
        rw [hR1]; ring
      · have hπ2 : π (w 2) = q₃ := hπw 2
        have hi2 : i = 2 := by
          fin_cases i
          · exact absurd (hi.symm.trans hπ2) h13
          · exact absurd (hi.symm.trans hπ2) h23
          · rfl
        subst hi2
        have hR2 : R (w 2) = u 2 := residual_mk π σ hπσ q₃ (u 2)
        rw [hR2]; ring
  have hψnn : ∀ x ∈ H, 0 ≤ ψ x := by
    have hc : Convex ℝ {x | 0 ≤ ψ x} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ ψ (a • x + b • y)
      rw [affine_mix ψ x y a b hab, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hh := convexHull_min (fun v hv => (hψ_vert v hv).1) hc
    rw [hHpoly.convexHull_extremePoints] at hh
    exact fun x hx => hh hx
  let T' : Set (Fin d → ℝ) := {x ∈ H | ψ x = 0}
  have hT'expH : IsExposedFace H T' := ⟨fun _ hx => hx.1, ψ, hψnn, rfl⟩
  have hT'expK : IsExposedFace K T' := isExposedFace_trans_of_isPolytope hPoly hHexp hT'expH
  obtain ⟨hT'ext, hT'poly⟩ := exposedFace_extremePoints hHpoly hT'expH
  have hw_ext_H : ∀ i, w i ∈ H.extremePoints ℝ := by
    intro i
    refine extreme_of_left_aux (hw_mem i) fun y hy z hz a b ha hb hab he => ?_
    have hπy : π y ∈ T := by rw [hTeq']; exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    have hπz : π z ∈ T := by rw [hTeq']; exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    have hπcomb : a • π y + b • π z = ![q₁, q₂, q₃] i := by
      rw [← hπw i, ← he, map_add, map_smul, map_smul]
    have hπy_eq : π y = ![q₁, q₂, q₃] i :=
      extreme_left_aux (hq_ext i) (hTsubQ hπy) (hTsubQ hπz) ha hb hab hπcomb
    have hπz_eq : π z = ![q₁, q₂, q₃] i :=
      extreme_left_aux (hq_ext i) (hTsubQ hπz) (hTsubQ hπy) hb ha (by linarith)
        (by rw [add_comm, hπcomb])
    have hRy : R y ∈ Fs i := by dsimp [Fs]; rw [← hπy_eq]; exact residual_mem π σ hπσ hy.1
    have hRz : R z ∈ Fs i := by dsimp [Fs]; rw [← hπz_eq]; exact residual_mem π σ hπσ hz.1
    have hRcomb : a • R y + b • R z = u i := by
      rw [← map_smul, ← map_smul, ← map_add, he]
      exact residual_mk π σ hπσ (![q₁, q₂, q₃] i) (u i)
    have hRy_eq : R y = u i := extreme_left_aux (hu_ext i) hRy hRz ha hb hab hRcomb
    dsimp [w]; rw [← hπy_eq, ← hRy_eq]; exact (residual_reconstruct π σ hπσ y).symm
  have hT'ext_eq : T'.extremePoints ℝ = {w 0, w 1, w 2} := by
    rw [hT'ext]
    ext v; constructor
    · rintro ⟨⟨_, hψv⟩, hvH⟩
      exact (hψ_vert v hvH).2.mp hψv
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨hw_mem 0, (hψ_vert (w 0) (hw_ext_H 0)).2.mpr (by simp)⟩, hw_ext_H 0⟩
      · exact ⟨⟨hw_mem 1, (hψ_vert (w 1) (hw_ext_H 1)).2.mpr (by simp)⟩, hw_ext_H 1⟩
      · exact ⟨⟨hw_mem 2, (hψ_vert (w 2) (hw_ext_H 2)).2.mpr (by simp)⟩, hw_ext_H 2⟩
  have hw_ind : LinearIndependent ℝ ![w 1 - w 0, w 2 - w 0] := by
    rw [linearIndependent_iff'] at hq_ind ⊢
    intro s g hsum i hi
    have hπsum : ∑ j ∈ s, g j • (![q₂ - q₁, q₃ - q₁] : Fin 2 → Fin k → ℝ) j = 0 := by
      have := congrArg π hsum
      rw [map_sum, map_zero] at this
      convert this using 2 with j _
      rw [map_smul]
      fin_cases j
      · simp [map_sub, hπw 0, hπw 1]
      · simp [map_sub, hπw 0, hπw 2]
    exact hq_ind s g hπsum i hi
  have hw01 : w 0 ≠ w 1 := fun h => h12 (by
    have h0 : π (w 0) = q₁ := hπw 0; have h1 : π (w 1) = q₂ := hπw 1; rw [← h0, ← h1, h])
  have hw02 : w 0 ≠ w 2 := fun h => h13 (by
    have h0 : π (w 0) = q₁ := hπw 0; have h2 : π (w 2) = q₃ := hπw 2; rw [← h0, ← h2, h])
  have hw12 : w 1 ≠ w 2 := fun h => h23 (by
    have h1 : π (w 1) = q₂ := hπw 1; have h2 : π (w 2) = q₃ := hπw 2; rw [← h1, ← h2, h])
  apply hnotri T'
  refine ⟨⟨hT'expK, ⟨w 0, hw_mem 0, (hψ_vert (w 0) (hw_ext_H 0)).2.mpr (by simp)⟩, ?_⟩, ?_⟩
  · rw [← hT'poly.convexHull_extremePoints, hT'ext_eq]
    exact affineDim_convexHull_triple hw_ind
  · rw [hT'ext_eq]
    rw [Set.ncard_insert_of_notMem (by simp [hw01, hw02]),
      Set.ncard_insert_of_notMem (by simp [hw12]), Set.ncard_singleton]

private lemma normalCone_eq_of_strict_cone_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A B : Set V} (hA : IsPolytope A) (hB : IsPolytope B)
    {v u : V} (hv : v ∈ A.extremePoints ℝ) (hu : u ∈ B.extremePoints ℝ)
    (heq : {lam : V →ₗ[ℝ] ℝ | ∀ w ∈ A.extremePoints ℝ, w ≠ v → lam w < lam v} =
      {lam : V →ₗ[ℝ] ℝ | ∀ w ∈ B.extremePoints ℝ, w ≠ u → lam w < lam u}) :
    normalCone A v = normalCone B u := by
  have hsub : ∀ (X Y : Set V), IsPolytope X → IsPolytope Y →
      ∀ (x y : V), x ∈ X.extremePoints ℝ → y ∈ Y.extremePoints ℝ →
      ({lam : V →ₗ[ℝ] ℝ | ∀ w ∈ X.extremePoints ℝ, w ≠ x → lam w < lam x} ⊆
        {lam : V →ₗ[ℝ] ℝ | ∀ w ∈ Y.extremePoints ℝ, w ≠ y → lam w < lam y}) →
      normalCone X x ⊆ normalCone Y y := by
    intro X Y hX hY x y hx hy hinc lam hlam
    obtain ⟨lam₀, hlam₀⟩ := exists_strict_exposing_vertex hX hx
    have hlam_vert : ∀ w ∈ Y.extremePoints ℝ, lam w ≤ lam y := by
      intro w hw
      by_cases hwy : w = y
      · rw [hwy]
      · by_contra hgt; push Not at hgt
        let gap : ℝ := lam w - lam y
        have hgap : 0 < gap := sub_pos.mpr hgt
        let t : ℝ := gap / (2 * (|lam₀ y - lam₀ w| + 1))
        have htpos : 0 < t := div_pos hgap (by positivity)
        have hmemX : lam + t • lam₀ ∈
            {f : V →ₗ[ℝ] ℝ | ∀ z ∈ X.extremePoints ℝ, z ≠ x → f z < f x} := by
          intro z hz hzx
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          have h1 : lam z ≤ lam x := hlam z hz.1
          have h2 : lam₀ z < lam₀ x := hlam₀ z hz hzx
          nlinarith
        have hmemY := hinc hmemX w hw hwy
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hmemY
        have hbound : t * (lam₀ y - lam₀ w) ≤ gap / 2 := by
          have h1 : lam₀ y - lam₀ w ≤ |lam₀ y - lam₀ w| + 1 := by
            linarith [le_abs_self (lam₀ y - lam₀ w)]
          have h2 : t * (lam₀ y - lam₀ w) ≤ t * (|lam₀ y - lam₀ w| + 1) :=
            mul_le_mul_of_nonneg_left h1 htpos.le
          have h3 : t * (|lam₀ y - lam₀ w| + 1) = gap / 2 := by
            dsimp [t]; field_simp [show |lam₀ y - lam₀ w| + 1 ≠ 0 by positivity]
          linarith
        dsimp [gap] at hbound; linarith
    have hc : Convex ℝ {z | lam z ≤ lam y} := by
      intro a ha b hb s t hs ht hst
      change lam (s • a + t • b) ≤ lam y
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have : lam y = s * lam y + t * lam y := by rw [← add_mul, hst, one_mul]
      linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
    have hh := convexHull_min (show Y.extremePoints ℝ ⊆ {z | lam z ≤ lam y} from hlam_vert) hc
    rw [hY.convexHull_extremePoints] at hh
    exact fun z hz => hh hz
  exact Set.Subset.antisymm
    (hsub A B hA hB v u hv hu heq.le)
    (hsub B A hB hA u v hu hv heq.ge)

private lemma projection_vertex_cones_edge {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ)
    {q₁ q₂ : Fin k → ℝ} (hedge : EdgeRel (π '' K) q₁ q₂) :
    vertexNormalCones (fiberInKer K π σ q₁) =
      vertexNormalCones (fiberInKer K π σ q₂) := by
  obtain ⟨hq₁, hq₂, hq12, he_exp, _, _⟩ := hedge
  let F₁ := fiberInKer K π σ q₁
  let F₂ := fiberInKer K π σ q₂
  have hF₁ : IsPolytope F₁ := vertex_fiber_polytope hPoly π σ hπσ hq₁
  have hF₂ : IsPolytope F₂ := vertex_fiber_polytope hPoly π σ hπσ hq₂
  have hF₁ne : F₁.Nonempty := fiber_nonempty π σ hπσ hq₁.1
  have hF₂ne : F₂.Nonempty := fiber_nonempty π σ hπσ hq₂.1
  let U : Set (LinearMap.ker π) → Set (LinearMap.ker π →ₗ[ℝ] ℝ) :=
    fun F => {lam | ∃ u ∈ F.extremePoints ℝ, ∀ w ∈ F.extremePoints ℝ, w ≠ u → lam w < lam u}
  have hdir : ∀ (p₁ p₂ : Fin k → ℝ),
      p₁ ∈ (π '' K).extremePoints ℝ → p₂ ∈ (π '' K).extremePoints ℝ → p₁ ≠ p₂ →
      IsExposedFace (π '' K) (convexHull ℝ ({p₁, p₂} : Set (Fin k → ℝ))) →
      U (fiberInKer K π σ p₁) ⊆ U (fiberInKer K π σ p₂) := by
    intro p₁ p₂ hp₁ hp₂ hp12 hexp lam ⟨x₁, hx₁, hx₁_strict⟩
    let G₁ := fiberInKer K π σ p₁
    let G₂ := fiberInKer K π σ p₂
    have hG₁ : IsPolytope G₁ := vertex_fiber_polytope hPoly π σ hπσ hp₁
    have hG₂ : IsPolytope G₂ := vertex_fiber_polytope hPoly π σ hπσ hp₂
    have hG₂ne : G₂.Nonempty := fiber_nonempty π σ hπσ hp₂.1
    let V₂ := hG₂.extremePoints_finite.toFinset
    have hV₂ne : V₂.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hpe : G₂.extremePoints ℝ = ∅ := by
        ext x; constructor
        · intro hx
          have hmem : x ∈ V₂ := hG₂.extremePoints_finite.mem_toFinset.mpr hx
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        · simp
      have hEq := hG₂.convexHull_extremePoints
      rw [hpe, convexHull_empty] at hEq
      obtain ⟨x, hx⟩ := hG₂ne; rw [← hEq] at hx; exact hx
    obtain ⟨y₁, hy₁V, hy₁max⟩ := Finset.exists_max_image V₂ lam hV₂ne
    have hy₁ : y₁ ∈ G₂.extremePoints ℝ := hG₂.extremePoints_finite.mem_toFinset.mp hy₁V
    by_cases huniq : ∀ w ∈ G₂.extremePoints ℝ, w ≠ y₁ → lam w < lam y₁
    · exact ⟨y₁, hy₁, huniq⟩
    · exfalso
      push Not at huniq
      obtain ⟨y₂', hy₂', hne', hge'⟩ := huniq
      have hlam_y₂' : lam y₂' = lam y₁ :=
        le_antisymm (hy₁max y₂' (hG₂.extremePoints_finite.mem_toFinset.mpr hy₂')) hge'
      let M₂ := lam y₁
      have hlam_le_G₂ : ∀ z ∈ G₂, lam z ≤ M₂ := by
        have hc : Convex ℝ {z | lam z ≤ M₂} := by
          intro x hx y hy a b ha hb hab
          change lam (a • x + b • y) ≤ M₂
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have : M₂ = a * M₂ + b * M₂ := by rw [← add_mul, hab, one_mul]
          linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
        have hh := convexHull_min
          (fun w hw => hy₁max w (hG₂.extremePoints_finite.mem_toFinset.mpr hw)) hc
        rw [hG₂.convexHull_extremePoints] at hh; exact fun z hz => hh hz
      let Mface : Set (LinearMap.ker π) := {z ∈ G₂ | lam z = M₂}
      have hMexp : IsExposedFace G₂ Mface :=
        ⟨fun _ hz => hz.1, AffineMap.const ℝ _ M₂ - lam.toAffineMap,
          fun z hz => by change 0 ≤ M₂ - lam z; linarith [hlam_le_G₂ z hz],
          by ext z; change z ∈ G₂ ∧ lam z = M₂ ↔ z ∈ G₂ ∧ M₂ - lam z = 0
             exact and_congr_right fun _ => by constructor <;> intro h <;> linarith⟩
      obtain ⟨hMext, hMpoly⟩ := exposedFace_extremePoints hG₂ hMexp
      have hy₁M : y₁ ∈ Mface.extremePoints ℝ := by rw [hMext]; exact ⟨⟨hy₁.1, rfl⟩, hy₁⟩
      have hy₂'M : y₂' ∈ Mface.extremePoints ℝ := by rw [hMext]; exact ⟨⟨hy₂'.1, hlam_y₂'⟩, hy₂'⟩
      obtain ⟨ℓ₀, hℓ₀⟩ := exists_strict_exposing_vertex hMpoly hy₂'M
      obtain ⟨y₂, hy₂M, hly₂, hy_edge⟩ :=
        exists_edge_increasing hMpoly hy₁M ℓ₀ ⟨y₂', hy₂'M, hℓ₀ y₁ hy₁M hne'.symm⟩
      have hy₁₂ : y₁ ≠ y₂ := fun h => by rw [h] at hly₂; linarith
      obtain ⟨_, φe, hφenn, hye_eq⟩ := hy_edge.1
      let ν : LinearMap.ker π →ₗ[ℝ] ℝ := -φe.linear
      have hν_eq : ∀ z, φe z = φe 0 - ν z := fun z => by
        have h := affine_origin φe z; dsimp [ν]; linarith
      have hν_max : ∀ z ∈ Mface, ν z ≤ φe 0 ∧ (ν z = φe 0 ↔ z ∈ convexHull ℝ ({y₁, y₂} : Set _)) := by
        intro z hz
        have hnn := hφenn z hz
        rw [hν_eq z] at hnn
        refine ⟨by linarith, ?_⟩
        constructor
        · intro heq; rw [hye_eq]; exact ⟨hz, by rw [hν_eq, heq, sub_self]⟩
        · intro hmem; have h0 := (hye_eq ▸ hmem).2; rw [hν_eq] at h0; linarith
      have hνy₁ : ν y₁ = φe 0 := (hν_max y₁ hy₁M.1).2.mpr (subset_convexHull ℝ _ (by simp))
      have hνy₂ : ν y₂ = φe 0 := (hν_max y₂ hy₂M.1).2.mpr (subset_convexHull ℝ _ (by simp))
      -- Choose tiny δ > 0 so lam' := lam + δ • ν preserves unique max x₁ on G₁ and exposes [y₁, y₂] on G₂
      let V₁off := hG₁.extremePoints_finite.toFinset.erase x₁
      let V₂off := V₂.filter fun w => lam w < M₂
      let B : ℝ := 1 + (∑ w ∈ V₁off, (|ν w - ν x₁| + 1) / (lam x₁ - lam w)) +
        (∑ w ∈ V₂off, (|ν w - ν y₁| + 1) / (M₂ - lam w))
      have hBpos : 0 < B := by
        have h1 : 0 ≤ ∑ w ∈ V₁off, (|ν w - ν x₁| + 1) / (lam x₁ - lam w) :=
          Finset.sum_nonneg fun w hw => by
            have hw' := Finset.mem_erase.mp hw
            exact div_nonneg (add_nonneg (abs_nonneg _) zero_le_one)
              (sub_pos.mpr (hx₁_strict w (hG₁.extremePoints_finite.mem_toFinset.mp hw'.2) hw'.1)).le
        have h2 : 0 ≤ ∑ w ∈ V₂off, (|ν w - ν y₁| + 1) / (M₂ - lam w) :=
          Finset.sum_nonneg fun w hw =>
            div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (sub_pos.mpr (Finset.mem_filter.mp hw).2).le
        linarith
      let δ : ℝ := B⁻¹
      have hδpos : 0 < δ := inv_pos.mpr hBpos
      let lam' : LinearMap.ker π →ₗ[ℝ] ℝ := lam + δ • ν
      have hlam'_G₁ : ∀ w ∈ G₁.extremePoints ℝ, w ≠ x₁ → lam' w < lam' x₁ := by
        intro w hw hne
        have hw' : w ∈ V₁off :=
          Finset.mem_erase.mpr ⟨hne, hG₁.extremePoints_finite.mem_toFinset.mpr hw⟩
        have hgap : 0 < lam x₁ - lam w := sub_pos.mpr (hx₁_strict w hw hne)
        have h2nn : 0 ≤ ∑ z ∈ V₂off, (|ν z - ν y₁| + 1) / (M₂ - lam z) :=
          Finset.sum_nonneg fun z hz =>
            div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (sub_pos.mpr (Finset.mem_filter.mp hz).2).le
        have hle : (|ν w - ν x₁| + 1) / (lam x₁ - lam w) ≤
            ∑ z ∈ V₁off, (|ν z - ν x₁| + 1) / (lam x₁ - lam z) :=
          Finset.single_le_sum (f := fun z => (|ν z - ν x₁| + 1) / (lam x₁ - lam z)) (fun z hz => by
            have hz' := Finset.mem_erase.mp hz
            exact div_nonneg (add_nonneg (abs_nonneg _) zero_le_one)
              (sub_pos.mpr (hx₁_strict z (hG₁.extremePoints_finite.mem_toFinset.mp hz'.2) hz'.1)).le) hw'
        have hlt : (|ν w - ν x₁| + 1) / (lam x₁ - lam w) < B := by linarith
        have hmul : |ν w - ν x₁| + 1 < B * (lam x₁ - lam w) := (div_lt_iff₀ hgap).mp hlt
        have hδmul : δ * (|ν w - ν x₁| + 1) < lam x₁ - lam w := by
          have := mul_lt_mul_of_pos_left hmul hδpos
          rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
        simp only [lam', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have := le_abs_self (ν w - ν x₁)
        nlinarith
      have hlam'_y : lam' y₂ = lam' y₁ := by
        simp only [lam', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hνy₁, hνy₂]
        have : lam y₂ = M₂ := hy₂M.1.2
        linarith
      have hlam'_G₂ : ∀ w ∈ G₂.extremePoints ℝ, w ≠ y₁ → w ≠ y₂ → lam' w < lam' y₁ := by
        intro w hw hne1 hne2
        by_cases hM : lam w = M₂
        · have hwM : w ∈ Mface := ⟨hw.1, hM⟩
          have hw_not_seg : w ∉ convexHull ℝ ({y₁, y₂} : Set _) := by
            intro hmem
            have hwM_ext : w ∈ Mface.extremePoints ℝ := by rw [hMext]; exact ⟨hwM, hw⟩
            have hseg_ext : w ∈ (convexHull ℝ ({y₁, y₂} : Set _)).extremePoints ℝ :=
              ⟨hmem, fun a ha b hb hseg => hwM_ext.2 (hy_edge.1.1 ha) (hy_edge.1.1 hb) hseg⟩
            have := extremePoints_convexHull_subset hseg_ext
            rcases this with rfl | rfl <;> contradiction
          have hνlt : ν w < φe 0 :=
            lt_of_le_of_ne (hν_max w hwM).1 (fun h => hw_not_seg ((hν_max w hwM).2.mp h))
          simp only [lam', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hM, hνy₁]
          change M₂ + δ * ν w < M₂ + δ * φe 0
          nlinarith
        · have hlt_M : lam w < M₂ := lt_of_le_of_ne (hlam_le_G₂ w hw.1) hM
          have hw' : w ∈ V₂off :=
            Finset.mem_filter.mpr ⟨hG₂.extremePoints_finite.mem_toFinset.mpr hw, hlt_M⟩
          have hgap : 0 < M₂ - lam w := sub_pos.mpr hlt_M
          have h1nn : 0 ≤ ∑ z ∈ V₁off, (|ν z - ν x₁| + 1) / (lam x₁ - lam z) :=
            Finset.sum_nonneg fun z hz => by
              have hz' := Finset.mem_erase.mp hz
              exact div_nonneg (add_nonneg (abs_nonneg _) zero_le_one)
                (sub_pos.mpr (hx₁_strict z (hG₁.extremePoints_finite.mem_toFinset.mp hz'.2) hz'.1)).le
          have hle : (|ν w - ν y₁| + 1) / (M₂ - lam w) ≤
              ∑ z ∈ V₂off, (|ν z - ν y₁| + 1) / (M₂ - lam z) :=
            Finset.single_le_sum (f := fun z => (|ν z - ν y₁| + 1) / (M₂ - lam z)) (fun z hz =>
              div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (sub_pos.mpr (Finset.mem_filter.mp hz).2).le) hw'
          have hlt : (|ν w - ν y₁| + 1) / (M₂ - lam w) < B := by linarith
          have hmul : |ν w - ν y₁| + 1 < B * (M₂ - lam w) := (div_lt_iff₀ hgap).mp hlt
          have hδmul : δ * (|ν w - ν y₁| + 1) < M₂ - lam w := by
            have := mul_lt_mul_of_pos_left hmul hδpos
            rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
          simp only [lam', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          have := le_abs_self (ν w - ν y₁)
          nlinarith
      -- Construct affine α on Fin k → ℝ with α p₁ = -lam' x₁, α p₂ = -lam' y₁
      obtain ⟨β, _, hβpos⟩ := annihilator_separation (⊥ : Submodule ℝ (Fin k → ℝ))
        (by simpa using sub_ne_zero.mpr hp12.symm)
      let c_scale : ℝ := (-lam' y₁ - (-lam' x₁)) / β (p₂ - p₁)
      let α : (Fin k → ℝ) →ᵃ[ℝ] ℝ :=
        (c_scale • β).toAffineMap + AffineMap.const ℝ _ (-lam' x₁ - c_scale * β p₁)
      have hα1 : α p₁ = -lam' x₁ := by
        change c_scale * β p₁ + (-lam' x₁ - c_scale * β p₁) = -lam' x₁; ring
      have hα2 : α p₂ = -lam' y₁ := by
        change c_scale * β p₂ + (-lam' x₁ - c_scale * β p₁) = -lam' y₁
        have hsub : β p₂ - β p₁ = β (p₂ - p₁) := (map_sub β p₂ p₁).symm
        have hmul : c_scale * β (p₂ - p₁) = -lam' y₁ - (-lam' x₁) :=
          div_mul_cancel₀ _ hβpos.ne'
        calc c_scale * β p₂ + (-lam' x₁ - c_scale * β p₁)
            = c_scale * (β p₂ - β p₁) - lam' x₁ := by ring
          _ = c_scale * β (p₂ - p₁) - lam' x₁ := by rw [hsub]
          _ = -lam' y₁ := by rw [hmul]; ring
      have ⟨_, φE, hφEnn, hEeq⟩ := hexp
      let H : Set (Fin d → ℝ) := {x ∈ K | φE (π x) = 0}
      have hHexp : IsExposedFace K H :=
        ⟨fun _ hx => hx.1, φE.comp π.toAffineMap,
          fun x hx => hφEnn (π x) ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hHext, hHpoly⟩ := exposedFace_extremePoints hPoly hHexp
      let R := residual π σ hπσ
      let ψ : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
        -(α.comp π.toAffineMap + (lam'.comp R).toAffineMap)
      have hψ_eval : ∀ x, ψ x = -(α (π x) + lam' (R x)) := fun _ => rfl
      let w₀ : Fin d → ℝ := σ p₁ + x₁.1
      let w₁ : Fin d → ℝ := σ p₂ + y₁.1
      let w₂ : Fin d → ℝ := σ p₂ + y₂.1
      have hπw₀ : π w₀ = p₁ := by
        change π (σ p₁ + x₁.1) = p₁; rw [map_add, right_inverse_apply π σ hπσ, show π x₁.1 = 0 from x₁.2, add_zero]
      have hπw₁ : π w₁ = p₂ := by
        change π (σ p₂ + y₁.1) = p₂; rw [map_add, right_inverse_apply π σ hπσ, show π y₁.1 = 0 from y₁.2, add_zero]
      have hπw₂ : π w₂ = p₂ := by
        change π (σ p₂ + y₂.1) = p₂; rw [map_add, right_inverse_apply π σ hπσ, show π y₂.1 = 0 from y₂.2, add_zero]
      have hw_mem : w₀ ∈ H ∧ w₁ ∈ H ∧ w₂ ∈ H := by
        have hp₁E : φE p₁ = 0 := (hEeq ▸ subset_convexHull ℝ _ (by simp)).2
        have hp₂E : φE p₂ = 0 := (hEeq ▸ subset_convexHull ℝ _ (by simp)).2
        exact ⟨⟨hx₁.1, by rw [hπw₀]; exact hp₁E⟩,
          ⟨hy₁.1, by rw [hπw₁]; exact hp₂E⟩,
          ⟨(hMext ▸ hy₂M).2.1, by rw [hπw₂]; exact hp₂E⟩⟩
      have hy₂_ext : y₂ ∈ G₂.extremePoints ℝ := (hMext ▸ hy₂M).2
      have hψ_vert : ∀ v ∈ H.extremePoints ℝ,
          0 ≤ ψ v ∧ (ψ v = 0 ↔ v ∈ ({w₀, w₁, w₂} : Set _)) := by
        intro v hv
        have hvK : v ∈ K.extremePoints ℝ := (hHext ▸ hv).2
        have hπv_E : π v ∈ convexHull ℝ ({p₁, p₂} : Set (Fin k → ℝ)) := by
          rw [hEeq]; exact ⟨⟨v, hvK.1, rfl⟩, hv.1.2⟩
        have hπv_ext : π v ∈ (convexHull ℝ ({p₁, p₂} : Set (Fin k → ℝ))).extremePoints ℝ := by
          have hQpoly := poly_linear_image hPoly π
          rw [(exposedFace_extremePoints hQpoly hexp).1]
          exact ⟨hπv_E, hvp v hvK⟩
        have hπv_pair : π v = p₁ ∨ π v = p₂ := extremePoints_convexHull_subset hπv_ext
        rcases hπv_pair with h1 | h2
        · have hRv : R v ∈ G₁.extremePoints ℝ := by
            refine extreme_of_left_aux (by dsimp [G₁]; rw [← h1]; exact residual_mem π σ hπσ hvK.1)
              fun a ha b hb s t hs ht hst hcomb => ?_
            have hKcomb : s • (σ p₁ + a.1) + t • (σ p₁ + b.1) = v := by
              have hA : s • (σ p₁ + a.1) + t • (σ p₁ + b.1) = σ p₁ + (s • a + t • b).1 := by
                simp only [Submodule.coe_add, SetLike.val_smul, smul_add]
                calc _ = (s • σ p₁ + t • σ p₁) + (s • a.1 + t • b.1) := by abel
                  _ = σ p₁ + (s • a.1 + t • b.1) := by rw [← add_smul, hst, one_smul]
              rw [hA, hcomb, ← h1]; exact residual_reconstruct π σ hπσ v
            have heq := extreme_left_aux hvK ha hb hs ht hst hKcomb
            have := congrArg (residual π σ hπσ) heq
            rwa [residual_mk] at this
          have hle : lam' (R v) ≤ lam' x₁ := by
            by_cases hEq : R v = x₁
            · rw [hEq]
            · exact (hlam'_G₁ (R v) hRv hEq).le
          rw [hψ_eval, h1, hα1]
          refine ⟨by linarith, ?_⟩
          constructor
          · intro h0
            have hEq : R v = x₁ := by
              by_contra hne; linarith [hlam'_G₁ (R v) hRv hne]
            left; dsimp [w₀]; rw [← h1, ← hEq]; exact (residual_reconstruct π σ hπσ v).symm
          · rintro (rfl | rfl | rfl)
            · have : R w₀ = x₁ := residual_mk π σ hπσ p₁ x₁
              rw [this]; ring
            · exact absurd (h1.symm.trans hπw₁) hp12
            · exact absurd (h1.symm.trans hπw₂) hp12
        · have hRv : R v ∈ G₂.extremePoints ℝ := by
            refine extreme_of_left_aux (by dsimp [G₂]; rw [← h2]; exact residual_mem π σ hπσ hvK.1)
              fun a ha b hb s t hs ht hst hcomb => ?_
            have hKcomb : s • (σ p₂ + a.1) + t • (σ p₂ + b.1) = v := by
              have hA : s • (σ p₂ + a.1) + t • (σ p₂ + b.1) = σ p₂ + (s • a + t • b).1 := by
                simp only [Submodule.coe_add, SetLike.val_smul, smul_add]
                calc _ = (s • σ p₂ + t • σ p₂) + (s • a.1 + t • b.1) := by abel
                  _ = σ p₂ + (s • a.1 + t • b.1) := by rw [← add_smul, hst, one_smul]
              rw [hA, hcomb, ← h2]; exact residual_reconstruct π σ hπσ v
            have heq := extreme_left_aux hvK ha hb hs ht hst hKcomb
            have := congrArg (residual π σ hπσ) heq
            rwa [residual_mk] at this
          have hle : lam' (R v) ≤ lam' y₁ := by
            by_cases hEq1 : R v = y₁
            · rw [hEq1]
            · by_cases hEq2 : R v = y₂
              · rw [hEq2, hlam'_y]
              · exact (hlam'_G₂ (R v) hRv hEq1 hEq2).le
          rw [hψ_eval, h2, hα2]
          refine ⟨by linarith, ?_⟩
          constructor
          · intro h0
            by_cases hEq1 : R v = y₁
            · right; left; dsimp [w₁]; rw [← h2, ← hEq1]; exact (residual_reconstruct π σ hπσ v).symm
            · have hEq2 : R v = y₂ := by
                by_contra hne2; linarith [hlam'_G₂ (R v) hRv hEq1 hne2]
              right; right; dsimp [w₂]; rw [← h2, ← hEq2]; exact (residual_reconstruct π σ hπσ v).symm
          · rintro (rfl | rfl | rfl)
            · exact absurd (h2.symm.trans hπw₀) hp12.symm
            · have : R w₁ = y₁ := residual_mk π σ hπσ p₂ y₁
              rw [this]; ring
            · have : R w₂ = y₂ := residual_mk π σ hπσ p₂ y₂
              rw [this, hlam'_y]; ring
      have hψnn : ∀ x ∈ H, 0 ≤ ψ x := by
        have hc : Convex ℝ {x | 0 ≤ ψ x} := by
          intro x hx y hy a b ha hb hab
          change 0 ≤ ψ (a • x + b • y)
          rw [affine_mix ψ x y a b hab, smul_eq_mul, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
        have hh := convexHull_min (fun v hv => (hψ_vert v hv).1) hc
        rw [hHpoly.convexHull_extremePoints] at hh; exact fun x hx => hh hx
      let T' : Set (Fin d → ℝ) := {x ∈ H | ψ x = 0}
      have hT'expH : IsExposedFace H T' := ⟨fun _ hx => hx.1, ψ, hψnn, rfl⟩
      have hT'expK : IsExposedFace K T' := isExposedFace_trans_of_isPolytope hPoly hHexp hT'expH
      obtain ⟨hT'ext, hT'poly⟩ := exposedFace_extremePoints hHpoly hT'expH
      have hw_ext_H : w₀ ∈ H.extremePoints ℝ ∧ w₁ ∈ H.extremePoints ℝ ∧ w₂ ∈ H.extremePoints ℝ := by
        have hlift_ext : ∀ (p : Fin k → ℝ) (u : LinearMap.ker π),
            p ∈ (π '' K).extremePoints ℝ → u ∈ (fiberInKer K π σ p).extremePoints ℝ →
            σ p + u.1 ∈ H → σ p + u.1 ∈ H.extremePoints ℝ := by
          intro p u hp hu hmem
          refine extreme_of_left_aux hmem fun a ha b hb s t hs ht hst hcomb => ?_
          have hπa : π a ∈ π '' K := ⟨a, ha.1, rfl⟩
          have hπb : π b ∈ π '' K := ⟨b, hb.1, rfl⟩
          have hπc : s • π a + t • π b = p := by
            have := congrArg π hcomb
            rw [map_add, map_smul, map_smul, map_add, right_inverse_apply π σ hπσ, u.2, add_zero] at this
            exact this
          have hπa_eq : π a = p := extreme_left_aux hp hπa hπb hs ht hst hπc
          have hπb_eq : π b = p :=
            extreme_left_aux hp hπb hπa ht hs (by linarith) (by rw [add_comm, hπc])
          have hRa : R a ∈ fiberInKer K π σ p := by rw [← hπa_eq]; exact residual_mem π σ hπσ ha.1
          have hRb : R b ∈ fiberInKer K π σ p := by rw [← hπb_eq]; exact residual_mem π σ hπσ hb.1
          have hRc : s • R a + t • R b = u := by
            rw [← map_smul, ← map_smul, ← map_add, hcomb]
            exact residual_mk π σ hπσ p u
          have hRa_eq := extreme_left_aux hu hRa hRb hs ht hst hRc
          rw [← hπa_eq, ← hRa_eq]; exact (residual_reconstruct π σ hπσ a).symm
        exact ⟨hlift_ext p₁ x₁ hp₁ hx₁ hw_mem.1,
          hlift_ext p₂ y₁ hp₂ hy₁ hw_mem.2.1,
          hlift_ext p₂ y₂ hp₂ hy₂_ext hw_mem.2.2⟩
      have hT'ext_eq : T'.extremePoints ℝ = {w₀, w₁, w₂} := by
        rw [hT'ext]
        ext v; constructor
        · rintro ⟨⟨_, hψv⟩, hvH⟩; exact (hψ_vert v hvH).2.mp hψv
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨hw_mem.1, (hψ_vert w₀ hw_ext_H.1).2.mpr (by simp)⟩, hw_ext_H.1⟩
          · exact ⟨⟨hw_mem.2.1, (hψ_vert w₁ hw_ext_H.2.1).2.mpr (by simp)⟩, hw_ext_H.2.1⟩
          · exact ⟨⟨hw_mem.2.2, (hψ_vert w₂ hw_ext_H.2.2).2.mpr (by simp)⟩, hw_ext_H.2.2⟩
      have hw_ind : LinearIndependent ℝ ![w₁ - w₀, w₂ - w₀] := by
        rw [linearIndependent_iff']
        intro s g hsum i hi
        have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        have hsum' : (if (0 : Fin 2) ∈ s then g 0 else 0) • (w₁ - w₀) +
            (if (1 : Fin 2) ∈ s then g 1 else 0) • (w₂ - w₀) = 0 := by
          have := Finset.sum_subset (Finset.subset_univ s) (f := fun j : Fin 2 =>
            (if j ∈ s then g j else 0) • (![w₁ - w₀, w₂ - w₀] : Fin 2 → Fin d → ℝ) j)
            (by intro j _ hj; simp [hj])
          have hEq : ∑ j ∈ s, (if j ∈ s then g j else 0) • (![w₁ - w₀, w₂ - w₀] : Fin 2 → Fin d → ℝ) j =
              ∑ j ∈ s, g j • (![w₁ - w₀, w₂ - w₀] : Fin 2 → Fin d → ℝ) j :=
            Finset.sum_congr rfl fun j hj => by simp [hj]
          rw [hEq, hsum] at this
          rw [h01, Finset.sum_pair (by decide)] at this; exact this.symm
        set a := if (0 : Fin 2) ∈ s then g 0 else 0
        set b := if (1 : Fin 2) ∈ s then g 1 else 0
        have hπ0 : (a + b) • (p₂ - p₁) = 0 := by
          have := congrArg π hsum'
          simp only [map_add, map_smul, map_sub, map_zero, hπw₀, hπw₁, hπw₂] at this
          rw [← add_smul] at this; exact this
        have hab0 : a + b = 0 := (smul_eq_zero.mp hπ0).resolve_right (sub_ne_zero.mpr hp12.symm)
        have ha_eq : a = -b := eq_neg_of_add_eq_zero_left hab0
        have hker : b • (y₂.1 - y₁.1) = 0 := by
          have : a • (w₁ - w₀) + b • (w₂ - w₀) = b • (y₂.1 - y₁.1) := by
            rw [ha_eq]
            dsimp [w₀, w₁, w₂]
            module
          rwa [this] at hsum'
        have hb0 : b = 0 := (smul_eq_zero.mp hker).resolve_right
          (sub_ne_zero.mpr fun h => hy₁₂ (Subtype.ext h.symm))
        have ha0 : a = 0 := by linarith
        fin_cases i
        · have hi' : (0 : Fin 2) ∈ s := hi
          have h0 := ha0; simp only [a, hi', ↓reduceIte] at h0; exact h0
        · have hi' : (1 : Fin 2) ∈ s := hi
          have h1 := hb0; simp only [b, hi', ↓reduceIte] at h1; exact h1
      have hw01 : w₀ ≠ w₁ := fun h => hp12 (by rw [← hπw₀, ← hπw₁, h])
      have hw02 : w₀ ≠ w₂ := fun h => hp12 (by rw [← hπw₀, ← hπw₂, h])
      have hw12 : w₁ ≠ w₂ := fun h => hy₁₂ (Subtype.ext (add_left_cancel h))
      apply hnotri T'
      refine ⟨⟨hT'expK, ⟨w₀, hw_mem.1, (hψ_vert w₀ hw_ext_H.1).2.mpr (by simp)⟩, ?_⟩, ?_⟩
      · rw [← hT'poly.convexHull_extremePoints, hT'ext_eq]
        exact affineDim_convexHull_triple hw_ind
      · rw [hT'ext_eq]
        rw [Set.ncard_insert_of_notMem (by simp [hw01, hw02]),
          Set.ncard_insert_of_notMem (by simp [hw12]), Set.ncard_singleton]
  have hUeq : U F₁ = U F₂ := Set.Subset.antisymm
    (hdir q₁ q₂ hq₁ hq₂ hq12 he_exp)
    (hdir q₂ q₁ hq₂ hq₁ hq12.symm (by rwa [Set.pair_comm]))
  have hseg_stay : ∀ (A B : Set (LinearMap.ker π)), IsPolytope A → IsPolytope B →
      U A = U B →
      ∀ (v : LinearMap.ker π), v ∈ A.extremePoints ℝ →
      ∀ (u : LinearMap.ker π), u ∈ B.extremePoints ℝ →
      ∀ (lam₀ lam₁ : LinearMap.ker π →ₗ[ℝ] ℝ),
      (∀ w ∈ A.extremePoints ℝ, w ≠ v → lam₀ w < lam₀ v) →
      (∀ w ∈ A.extremePoints ℝ, w ≠ v → lam₁ w < lam₁ v) →
      (∀ w ∈ B.extremePoints ℝ, w ≠ u → lam₀ w < lam₀ u) →
      (∀ w ∈ B.extremePoints ℝ, w ≠ u → lam₁ w < lam₁ u) := by
    intro A B hA hB hU v hv u hu lam₀ lam₁ h0A h1A h0B
    let γ : ℝ → (LinearMap.ker π →ₗ[ℝ] ℝ) := fun t => (1 - t) • lam₀ + t • lam₁
    let J : LinearMap.ker π → Set ℝ := fun w =>
      {t : ℝ | ∀ z ∈ B.extremePoints ℝ, z ≠ w → γ t z < γ t w}
    have hJopen : ∀ w ∈ B.extremePoints ℝ, IsOpen (J w) := by
      intro w _
      let S := hB.extremePoints_finite.toFinset.erase w
      have hJeq : J w = ⋂ z ∈ S, {t : ℝ | (1 - t) * lam₀ z + t * lam₁ z <
          (1 - t) * lam₀ w + t * lam₁ w} := by
        ext t; simp only [J, γ, S, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase,
          hB.extremePoints_finite.mem_toFinset, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        exact ⟨fun h z hz => h z hz.2 hz.1, fun h z hz hne => h z ⟨hne, hz⟩⟩
      rw [hJeq]
      exact isOpen_biInter_finset fun z _ => isOpen_lt (by fun_prop) (by fun_prop)
    let O : Set ℝ := ⋃ w ∈ (B.extremePoints ℝ \ {u}), J w
    have hOopen : IsOpen O := isOpen_biUnion fun w hw => hJopen w hw.1
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ J u ∪ O := by
      intro t ⟨ht0, ht1⟩
      have hγA : γ t ∈ U A := by
        refine ⟨v, hv, fun w hw hne => ?_⟩
        simp only [γ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases ht0.eq_or_lt with h0 | htpos
        · subst h0; simpa using h0A w hw hne
        · have h1 := mul_le_mul_of_nonneg_left (h0A w hw hne).le (sub_nonneg.mpr ht1)
          have h2 := mul_lt_mul_of_pos_left (h1A w hw hne) htpos
          linarith
      have hγB : γ t ∈ U B := by rwa [← hU]
      obtain ⟨w, hw, hγw⟩ := hγB
      by_cases hwu : w = u
      · subst hwu; left; exact hγw
      · right; exact Set.mem_biUnion ⟨hw, hwu⟩ hγw
    have hdisj : Disjoint (J u) O := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      obtain ⟨w, ⟨hwB, hwu⟩, htw⟩ := Set.mem_iUnion₂.mp ht2
      have h1 := ht1 w hwB hwu
      have h2 := htw u hu (Ne.symm hwu)
      linarith
    have h0Ju : (0 : ℝ) ∈ J u := by
      intro z hz hne; simpa [γ] using h0B z hz hne
    have hsub := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected.subset_left_of_subset_union
      (hJopen u hu) hOopen hdisj hcov ⟨0, ⟨le_rfl, zero_le_one⟩, h0Ju⟩
    have h1Ju : (1 : ℝ) ∈ J u := hsub ⟨zero_le_one, le_rfl⟩
    intro w hw hne
    simpa [γ] using h1Ju w hw hne
  have hsub_cones : ∀ (A B : Set (LinearMap.ker π)), IsPolytope A → IsPolytope B →
      U A = U B → vertexNormalCones A ⊆ vertexNormalCones B := by
    intro A B hA hB hU
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨lam₀, hlam₀⟩ := exists_strict_exposing_vertex hA hv
    have hlam₀_UB : lam₀ ∈ U B := by rw [← hU]; exact ⟨v, hv, hlam₀⟩
    obtain ⟨u, hu, hlam₀_B⟩ := hlam₀_UB
    have hCeq : {lam : LinearMap.ker π →ₗ[ℝ] ℝ | ∀ w ∈ A.extremePoints ℝ, w ≠ v → lam w < lam v} =
        {lam : LinearMap.ker π →ₗ[ℝ] ℝ | ∀ w ∈ B.extremePoints ℝ, w ≠ u → lam w < lam u} := by
      apply Set.Subset.antisymm
      · intro lam hlam; exact hseg_stay A B hA hB hU v hv u hu lam₀ lam hlam₀ hlam hlam₀_B
      · intro lam hlam; exact hseg_stay B A hB hA hU.symm u hu v hv lam₀ lam hlam₀_B hlam hlam₀
    exact ⟨u, hu, (normalCone_eq_of_strict_cone_eq hA hB hv hu hCeq).symm⟩
  exact Set.Subset.antisymm
    (hsub_cones F₁ F₂ hF₁ hF₂ hUeq)
    (hsub_cones F₂ F₁ hF₂ hF₁ hUeq.symm)

private lemma projection_vertex_cones {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ)
    {q₁ q₂ : Fin k → ℝ}
    (hq₁ : q₁ ∈ (π '' K).extremePoints ℝ)
    (hq₂ : q₂ ∈ (π '' K).extremePoints ℝ) :
    vertexNormalCones (fiberInKer K π σ q₁) =
      vertexNormalCones (fiberInKer K π σ q₂) := by
  have hpath := one_skeleton_connected (poly_linear_image hPoly π) hq₁ hq₂
  clear hq₂
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (projection_vertex_cones_edge hk hkd hPoly hBody hnotri π σ hπσ hvp hstep)

/-- Lemma 5.2 (Normal-fan propagation without triangular 2-faces):
Let `K ⊆ ℝ^d` be a `d`-polytope without triangular 2-faces, `π : ℝ^d →ₗ[ℝ] ℝ^k` (`1 ≤ k < d`)
a surjective linear projection with linear right-inverse `σ` (`π ∘ σ = id`), and `Q = π '' K`.
Suppose every vertex of `K` projects to a vertex of `Q`. Then:
1. `Q` is a `k`-polytope without triangular 2-faces.
2. All vertex fibers `fiberInKer K σ q` (`q ∈ vert Q`) have the exact same normal fan,
   the same vertex normal cones, and the same direction space `vectorSpan` in `ker π`.
3. If one vertex fiber `A = fiberInKer K σ q₀` has affine dimension `d - k`, then `A` is a
   convex body in `ker π` and `SubspaceNormalLift K (LinearMap.ker π) A` holds. -/
theorem lemma_5_2_normal_fan {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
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
      SubspaceNormalLift K (LinearMap.ker π) (fiberInKer K π σ q₀)) := by
  let Q := π '' K
  have hp : ∀ q ∈ Q.extremePoints ℝ, IsPolytope (fiberInKer K π σ q) :=
    fun _ hq => vertex_fiber_polytope hPoly π σ hπσ hq
  have hn : ∀ q ∈ Q.extremePoints ℝ, (fiberInKer K π σ q).Nonempty :=
    fun _ hq => fiber_nonempty π σ hπσ hq.1
  have hv : ∀ q₁ ∈ Q.extremePoints ℝ, ∀ q₂ ∈ Q.extremePoints ℝ,
      vertexNormalCones (fiberInKer K π σ q₁) =
        vertexNormalCones (fiberInKer K π σ q₂) :=
    fun _ h₁ _ h₂ =>
      projection_vertex_cones hk hkd hPoly hBody hnotri π σ hπσ hvp h₁ h₂
  have hf : ∀ q₁ ∈ Q.extremePoints ℝ, ∀ q₂ ∈ Q.extremePoints ℝ,
      normalFan (fiberInKer K π σ q₁) = normalFan (fiberInKer K π σ q₂) :=
    fun q₁ h₁ q₂ h₂ =>
      fan_eq_of_vertex_cones (hp q₁ h₁) (hp q₂ h₂) (hv q₁ h₁ q₂ h₂)
  refine ⟨poly_linear_image hPoly π, image_convexBody hBody π σ hπσ,
    projection_no_triangles hk hkd hPoly hBody hnotri π σ hπσ hvp, ?_, ?_⟩
  · intro q₁ h₁ q₂ h₂
    exact ⟨hf q₁ h₁ q₂ h₂, hv q₁ h₁ q₂ h₂,
      fan_span_eq (hn q₁ h₁) (hn q₂ h₂) (hf q₁ h₁ q₂ h₂)⟩
  · intro q₀ h₀ hd
    have hdim := ker_dimension π (surj_of_split π σ hπσ)
    refine ⟨full_dimensional_body (hp q₀ h₀) (hn q₀ h₀) (hd.trans hdim.symm),
      fan_lift hPoly hBody π σ hπσ hvp ?_⟩
    exact fun q hq => hf q hq q₀ h₀

/-- Theorem 1.4(1): Under the hypotheses of Lemma 5.2, if one vertex fiber `A = fiberInKer K σ q₀`
has dimension `d - k`, then `I(K) ≤ I(Q ×ˢ A) ≤ I(Q) * I(A)`, and `OrdinaryHadwiger Q →
OrdinaryHadwiger A → OrdinaryHadwiger K`. -/
theorem theorem_1_4_part1 {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ)
    {q₀ : Fin k → ℝ} (hq₀ : q₀ ∈ (π '' K).extremePoints ℝ)
    (hdimA : affineDim (fiberInKer K π σ q₀) = d - k) :
    let Q := π '' K
    let A := fiberInKer K π σ q₀
    illuminationNumber K ≤ illuminationNumber (Q ×ˢ A) ∧
    illuminationNumber (Q ×ˢ A) ≤ illuminationNumber Q * illuminationNumber A ∧
    (OrdinaryHadwiger Q → OrdinaryHadwiger A → OrdinaryHadwiger K) := by
  let Q := π '' K
  let A := fiberInKer K π σ q₀
  have hπ := surj_of_split π σ hπσ
  have hW : 0 < Module.finrank ℝ (LinearMap.ker π) := by
    rw [ker_dimension π hπ]
    omega
  have hF : 0 < Module.finrank ℝ (Fin k → ℝ) := by simp; omega
  obtain ⟨hA, hlift⟩ :=
    (lemma_5_2_normal_fan hk hkd hPoly hBody hnotri π σ hπσ hvp).2.2.2.2
      q₀ hq₀ hdimA
  obtain ⟨h₁, h₂, h₃⟩ := theorem_1_3_lifting hBody π hπ hW hF hA hlift
  let e : (LinearMap.ker π × (Fin k → ℝ)) ≃ᵃ[ℝ]
      ((Fin k → ℝ) × LinearMap.ker π) :=
    (LinearEquiv.prodComm ℝ (LinearMap.ker π) (Fin k → ℝ)).toAffineEquiv
  have he : e '' (A ×ˢ Q) = Q ×ˢ A := by
    ext p
    constructor
    · rintro ⟨⟨u, q⟩, ⟨hu, hq⟩, rfl⟩
      exact ⟨hq, hu⟩
    · rintro ⟨hq, hu⟩
      exact ⟨(p.2, p.1), ⟨hu, hq⟩, rfl⟩
  have hswap : illuminationNumber (Q ×ˢ A) = illuminationNumber (A ×ˢ Q) := by
    rw [← he]
    exact illuminationNumber_affineEquiv e
  change illuminationNumber K ≤ illuminationNumber (Q ×ˢ A) ∧
    illuminationNumber (Q ×ˢ A) ≤ illuminationNumber Q * illuminationNumber A ∧
    (OrdinaryHadwiger Q → OrdinaryHadwiger A → OrdinaryHadwiger K)
  rw [hswap, Nat.mul_comm (illuminationNumber Q)]
  exact ⟨h₁, h₂, fun hQ hA' => h₃ hA' hQ⟩

section BinarySupport

private lemma binary_image_eq_unitCube {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hbin : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ) :
    π '' K = unitCube k := by
  let Q := π '' K
  have hQpoly : IsPolytope Q := poly_linear_image hPoly π
  have hQbody : IsConvexBody Q := image_convexBody hBody π σ hπσ
  have hQsub : Q ⊆ unitCube k := by
    have hv : K.extremePoints ℝ ⊆ π ⁻¹' unitCube k := fun v hv => (hbin v hv).1
    have hh := convexHull_min hv
      (convex_affine_preimage_aux (unitCube_isConvexBody k).convex π.toAffineMap)
    rw [hPoly.convexHull_extremePoints] at hh
    rintro _ ⟨v, hv, rfl⟩; exact hh hv
  have hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ Q.extremePoints ℝ := fun v hv =>
    ⟨⟨v, hv.1, rfl⟩, fun x hx y hy hseg => (hbin v hv).2 (hQsub hx) (hQsub hy) hseg⟩
  have hQext_sub : Q.extremePoints ℝ ⊆ (unitCube k).extremePoints ℝ := by
    intro q hq
    have hV : Q = convexHull ℝ (π '' K.extremePoints ℝ) := by
      have h1 : Q ⊆ convexHull ℝ (π '' K.extremePoints ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        rw [← hPoly.convexHull_extremePoints] at hx
        have hpre : K.extremePoints ℝ ⊆ π ⁻¹' convexHull ℝ (π '' K.extremePoints ℝ) :=
          fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
        exact convexHull_min hpre
          (convex_affine_preimage_aux (convex_convexHull ℝ _) π.toAffineMap) hx
      have h2 : convexHull ℝ (π '' K.extremePoints ℝ) ⊆ Q :=
        convexHull_min (fun _ ⟨v, hv, h⟩ => h ▸ ⟨v, hv.1, rfl⟩) hQpoly.convex
      exact Set.Subset.antisymm h1 h2
    have hq' := hq
    rw [hV] at hq'
    obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hq'
    exact hbin v hv
  have hQnotri : HasNoTriangularTwoFaces Q :=
    projection_no_triangles hk hkd hPoly hBody hnotri π σ hπσ hvp
  have hsym : ∀ F, IsTwoFace Q F → IsCentrallySymmetric F := by
    intro F ⟨hFexp, hFne, hFdim⟩
    obtain ⟨hFext, hFpoly⟩ := exposedFace_extremePoints hQpoly hFexp
    have hFext_bin : ∀ v ∈ F.extremePoints ℝ, ∀ i : Fin k, v i = 0 ∨ v i = 1 := by
      intro v hv i
      have hvC : v ∈ (unitCube k).extremePoints ℝ := hQext_sub (hFext ▸ hv).2
      rw [unitCube_extremePoints_eq] at hvC
      obtain ⟨b, rfl⟩ := hvC
      by_cases hb : b i <;> simp [hb]
    -- Find two coordinates i₁, i₂ whose projection is injective on vectorSpan ℝ F
    have hex_coords : ∃ i₁ i₂ : Fin k,
        ∀ w ∈ vectorSpan ℝ F, w i₁ = 0 → w i₂ = 0 → w = 0 := by
      -- Pick a basis of vectorSpan ℝ F (dimension 2)
      let W := vectorSpan ℝ F
      have hWdim : Module.finrank ℝ W = 2 := hFdim
      let eW : (Fin 2 → ℝ) ≃ₗ[ℝ] W := (LinearEquiv.ofFinrankEq (Fin 2 → ℝ) W (by simp [hWdim]))
      let u₁ : Fin k → ℝ := (eW ![1, 0]).1
      let u₂ : Fin k → ℝ := (eW ![0, 1]).1
      have hu_ind : LinearIndependent ℝ ![u₁, u₂] := by
        rw [linearIndependent_iff']
        intro s g hsum i hi
        have h0 : ∑ j ∈ s, g j • (if j = 0 then (![1, 0] : Fin 2 → ℝ) else ![0, 1]) = 0 := by
          apply eW.injective
          apply Subtype.ext
          rw [map_sum, map_zero, ZeroMemClass.coe_zero, Submodule.coe_sum]
          convert hsum using 2 with j
          rw [map_smul, SetLike.val_smul]
          fin_cases j <;> rfl
        have hcoord := congrFun h0 i
        rw [Finset.sum_apply] at hcoord
        have hsingle : (∑ j ∈ s, (g j • if j = 0 then (![1, 0] : Fin 2 → ℝ) else ![0, 1]) i) = g i := by
          rw [Finset.sum_eq_single i]
          · fin_cases i <;> simp
          · intro j _ hji; fin_cases i <;> fin_cases j <;> simp_all
          · intro h; exact absurd hi h
        rw [hsingle] at hcoord; exact hcoord
      have hu1_ne : u₁ ≠ 0 := by
        intro h0
        have := (linearIndependent_iff'.mp hu_ind) {0} (fun _ => 1) (by simp [h0]) 0 (by simp)
        norm_num at this
      have hex1 : ∃ i₁ : Fin k, u₁ i₁ ≠ 0 := by
        by_contra hall; push Not at hall; exact hu1_ne (funext hall)
      obtain ⟨i₁, hi₁⟩ := hex1
      let v₂ : Fin k → ℝ := u₂ - (u₂ i₁ / u₁ i₁) • u₁
      have hv2_ne : v₂ ≠ 0 := by
        intro h0
        have hsum : (-(u₂ i₁ / u₁ i₁)) • u₁ + (1 : ℝ) • u₂ = 0 := by
          rw [one_smul, neg_smul]; dsimp [v₂] at h0; rw [← h0]; abel
        have h1 := (linearIndependent_iff'.mp hu_ind) Finset.univ ![-(u₂ i₁ / u₁ i₁), 1]
          (by rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
              exact hsum) 1 (Finset.mem_univ 1)
        norm_num at h1
      have hex2 : ∃ i₂ : Fin k, v₂ i₂ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv2_ne (funext hall)
      obtain ⟨i₂, hi₂⟩ := hex2
      refine ⟨i₁, i₂, fun w hw hw1 hw2 => ?_⟩
      let p := eW.symm ⟨w, hw⟩
      have hweq : w = p 0 • u₁ + p 1 • u₂ := by
        have hp : p = p 0 • ![1, 0] + p 1 • ![0, 1] := by
          ext j; fin_cases j <;> simp
        have h1 := congrArg (fun z => (eW z).1) hp
        simp only [map_add, map_smul, Submodule.coe_add, SetLike.val_smul] at h1
        have hp_eq : (eW p).1 = w := by dsimp [p]; rw [eW.apply_symm_apply]
        rw [hp_eq] at h1; exact h1
      have h1 : p 0 * u₁ i₁ + p 1 * u₂ i₁ = 0 := by
        have := congrFun hweq i₁; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
      have h2 : p 0 * u₁ i₂ + p 1 * u₂ i₂ = 0 := by
        have := congrFun hweq i₂; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
      have hp0_eq : p 0 = -(p 1 * (u₂ i₁ / u₁ i₁)) := by
        have : p 0 * u₁ i₁ = -(p 1 * u₂ i₁) := by linarith
        field_simp [hi₁]; linarith
      have hp1_mul : p 1 * v₂ i₂ = 0 := by
        have hv2_i2 : v₂ i₂ = u₂ i₂ - (u₂ i₁ / u₁ i₁) * u₁ i₂ := rfl
        rw [hv2_i2]; rw [hp0_eq] at h2; linarith
      have hp1 : p 1 = 0 := (mul_eq_zero.mp hp1_mul).resolve_right hi₂
      have hp0 : p 0 = 0 := by rw [hp0_eq, hp1]; ring
      rw [hweq, hp0, hp1, zero_smul, zero_smul, add_zero]
    obtain ⟨i₁, i₂, hinj_span⟩ := hex_coords
    let proj : (Fin k → ℝ) → (Bool × Bool) := fun x => (decide (x i₁ = 1), decide (x i₂ = 1))
    have hproj_inj : Set.InjOn proj (F.extremePoints ℝ) := by
      intro x hx y hy hxy
      have hx1 := hFext_bin x hx i₁; have hx2 := hFext_bin x hx i₂
      have hy1 := hFext_bin y hy i₁; have hy2 := hFext_bin y hy i₂
      have h1 : (x - y) i₁ = 0 := by
        have h := congrArg Prod.fst hxy; simp only [proj] at h
        rcases hx1 with hx1 | hx1 <;> rcases hy1 with hy1 | hy1 <;> simp_all
      have h2 : (x - y) i₂ = 0 := by
        have h := congrArg Prod.snd hxy; simp only [proj] at h
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp_all
      exact sub_eq_zero.mp (hinj_span (x - y) (vsub_mem_vectorSpan ℝ hx.1 hy.1) h1 h2)
    let Vfin := hFpoly.extremePoints_finite.toFinset
    have hVcard_le : Vfin.card ≤ 4 := by
      have h := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy hxy => hproj_inj (hFpoly.extremePoints_finite.mem_toFinset.mp hx)
          (hFpoly.extremePoints_finite.mem_toFinset.mp hy) hxy)
      simpa using h
    have hVcard_ge : 3 ≤ Vfin.card := by
      by_contra hlt; push Not at hlt
      have hdim_le : affineDim F ≤ 1 := by
        by_cases h0 : Vfin.card = 0
        · rw [Finset.card_eq_zero] at h0
          have hFe : F.extremePoints ℝ = ∅ := by
            ext x; constructor
            · intro hx; have hm : x ∈ Vfin := hFpoly.extremePoints_finite.mem_toFinset.mpr hx
              rw [h0] at hm; exact Finset.notMem_empty _ hm
            · simp
          have hFeq := hFpoly.convexHull_extremePoints
          rw [hFe, convexHull_empty] at hFeq
          obtain ⟨x, hx⟩ := hFne; rw [← hFeq] at hx; exact hx.elim
        · by_cases h1 : Vfin.card = 1
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
            have hFeq : F = {a} := by
              rw [← hFpoly.convexHull_extremePoints]
              have : F.extremePoints ℝ = {a} := by
                ext x; change x ∈ F.extremePoints ℝ ↔ x ∈ ({a} : Set _)
                rw [← hFpoly.extremePoints_finite.mem_toFinset]
                change x ∈ Vfin ↔ _; rw [ha]; simp
              rw [this, convexHull_singleton]
            rw [hFeq]; unfold affineDim; rw [vectorSpan_singleton]; simp
          · have h2 : Vfin.card = 2 := by omega
            obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h2
            have hFeq : F = convexHull ℝ ({a, b} : Set _) := by
              rw [← hFpoly.convexHull_extremePoints]
              have : F.extremePoints ℝ = {a, b} := by
                ext x; rw [← hFpoly.extremePoints_finite.mem_toFinset]
                change x ∈ Vfin ↔ _; rw [hset]; simp
              rw [this]
            rw [hFeq, affineDim_convexHull_pair hab]
      omega
    have hVcard_ne3 : Vfin.card ≠ 3 := by
      intro h3
      apply hQnotri F
      exact ⟨⟨hFexp, hFne, hFdim⟩, by rw [Set.ncard_eq_toFinset_card _ hFpoly.extremePoints_finite]; exact h3⟩
    have hVcard4 : Vfin.card = 4 := by omega
    have hbij : Set.BijOn proj (Vfin : Set (Fin k → ℝ)) (Finset.univ : Finset (Bool × Bool)) := by
      refine ⟨fun _ _ => Finset.mem_univ _,
        fun x hx y hy hxy => hproj_inj (hFpoly.extremePoints_finite.mem_toFinset.mp hx)
          (hFpoly.extremePoints_finite.mem_toFinset.mp hy) hxy, ?_⟩
      have hcard_img : (Vfin.image proj).card = (Finset.univ : Finset (Bool × Bool)).card := by
        rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
          hproj_inj (hFpoly.extremePoints_finite.mem_toFinset.mp hx)
            (hFpoly.extremePoints_finite.mem_toFinset.mp hy) hxy), hVcard4]
        decide
      have himg_eq : Vfin.image proj = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_img.ge
      intro b _
      have hb : b ∈ Vfin.image proj := by rw [himg_eq]; exact Finset.mem_univ b
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨x, hx, rfl⟩
    obtain ⟨v00, hv00, hp00⟩ := hbij.2.2 (Finset.mem_univ (false, false))
    obtain ⟨v10, hv10, hp10⟩ := hbij.2.2 (Finset.mem_univ (true, false))
    obtain ⟨v01, hv01, hp01⟩ := hbij.2.2 (Finset.mem_univ (false, true))
    obtain ⟨v11, hv11, hp11⟩ := hbij.2.2 (Finset.mem_univ (true, true))
    have hv_ext : v00 ∈ F.extremePoints ℝ ∧ v10 ∈ F.extremePoints ℝ ∧
        v01 ∈ F.extremePoints ℝ ∧ v11 ∈ F.extremePoints ℝ :=
      ⟨hFpoly.extremePoints_finite.mem_toFinset.mp hv00,
       hFpoly.extremePoints_finite.mem_toFinset.mp hv10,
       hFpoly.extremePoints_finite.mem_toFinset.mp hv01,
       hFpoly.extremePoints_finite.mem_toFinset.mp hv11⟩
    have hcoord : ∀ v ∈ F.extremePoints ℝ,
        (proj v).1 = false → v i₁ = 0 := fun v hv h => by
      rcases hFext_bin v hv i₁ with h0 | h1
      · exact h0
      · simp [proj, h1] at h
    have hcoord1 : ∀ v ∈ F.extremePoints ℝ,
        (proj v).1 = true → v i₁ = 1 := fun v hv h => by
      rcases hFext_bin v hv i₁ with h0 | h1
      · simp [proj, h0] at h
      · exact h1
    have hcoord20 : ∀ v ∈ F.extremePoints ℝ,
        (proj v).2 = false → v i₂ = 0 := fun v hv h => by
      rcases hFext_bin v hv i₂ with h0 | h1
      · exact h0
      · simp [proj, h1] at h
    have hcoord21 : ∀ v ∈ F.extremePoints ℝ,
        (proj v).2 = true → v i₂ = 1 := fun v hv h => by
      rcases hFext_bin v hv i₂ with h0 | h1
      · simp [proj, h0] at h
      · exact h1
    have hpar_eq : v00 + v11 = v10 + v01 := by
      have hdiff_mem : (v00 + v11) - (v10 + v01) ∈ vectorSpan ℝ F := by
        have : (v00 + v11) - (v10 + v01) = (v00 - v10) + (v11 - v01) := by abel
        rw [this]
        exact Submodule.add_mem _ (vsub_mem_vectorSpan ℝ hv_ext.1.1 hv_ext.2.1.1)
          (vsub_mem_vectorSpan ℝ hv_ext.2.2.2.1 hv_ext.2.2.1.1)
      have h00_1 := hcoord v00 hv_ext.1 (by simp [hp00])
      have h10_1 := hcoord1 v10 hv_ext.2.1 (by simp [hp10])
      have h01_1 := hcoord v01 hv_ext.2.2.1 (by simp [hp01])
      have h11_1 := hcoord1 v11 hv_ext.2.2.2 (by simp [hp11])
      have h00_2 := hcoord20 v00 hv_ext.1 (by simp [hp00])
      have h10_2 := hcoord20 v10 hv_ext.2.1 (by simp [hp10])
      have h01_2 := hcoord21 v01 hv_ext.2.2.1 (by simp [hp01])
      have h11_2 := hcoord21 v11 hv_ext.2.2.2 (by simp [hp11])
      exact sub_eq_zero.mp (hinj_span _ hdiff_mem
        (by simp [h00_1, h10_1, h01_1, h11_1])
        (by simp [h00_2, h10_2, h01_2, h11_2]))
    let c : Fin k → ℝ := (1 / 2 : ℝ) • (v00 + v11)
    have h2c : (2 : ℝ) • c = v00 + v11 := by
      dsimp [c]; rw [smul_smul]; norm_num
    have hVeq : F.extremePoints ℝ = {v00, v10, v01, v11} := by
      ext x; constructor
      · intro hx
        have hxV : x ∈ Vfin := hFpoly.extremePoints_finite.mem_toFinset.mpr hx
        rcases h1 : (proj x).1 <;> rcases h2 : (proj x).2
        · left; exact hproj_inj hx hv_ext.1 (by rw [hp00]; exact Prod.ext h1 h2)
        · right; right; left; exact hproj_inj hx hv_ext.2.2.1 (by rw [hp01]; exact Prod.ext h1 h2)
        · right; left; exact hproj_inj hx hv_ext.2.1 (by rw [hp10]; exact Prod.ext h1 h2)
        · right; right; right; exact hproj_inj hx hv_ext.2.2.2 (by rw [hp11]; exact Prod.ext h1 h2)
      · rintro (rfl | rfl | rfl | rfl)
        · exact hv_ext.1
        · exact hv_ext.2.1
        · exact hv_ext.2.2.1
        · exact hv_ext.2.2.2
    let inv : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
      (-LinearMap.id).toAffineMap + AffineMap.const ℝ _ ((2 : ℝ) • c)
    have hinv_eval : ∀ x, inv x = (2 : ℝ) • c - x := fun x => by
      change -x + (2 : ℝ) • c = (2 : ℝ) • c - x; abel
    have hinv_ext : ∀ v ∈ F.extremePoints ℝ, inv v ∈ F.extremePoints ℝ := by
      intro v hv
      rw [hVeq] at hv ⊢
      rw [hinv_eval, h2c]
      rcases hv with hv0 | hv1 | hv2 | hv3
      · rw [hv0]; right; right; right; exact Set.mem_singleton_iff.mpr (by abel)
      · rw [hv1]; right; right; left; rw [hpar_eq]; abel
      · rw [hv2]; right; left; rw [hpar_eq]; abel
      · rw [hv3]; left; abel
    have hinv_F : ∀ x ∈ F, (2 : ℝ) • c - x ∈ F := by
      have hpre : F.extremePoints ℝ ⊆ inv ⁻¹' F :=
        fun v hv => (hinv_ext v hv).1
      have hh := convexHull_min hpre (convex_affine_preimage_aux hFpoly.convex inv)
      rw [hFpoly.convexHull_extremePoints] at hh
      exact fun x hx => by rw [← hinv_eval]; exact hh hx
    refine ⟨c, fun x => ⟨hinv_F x, fun hx => ?_⟩⟩
    have h2 := hinv_F _ hx
    have : (2 : ℝ) • c - ((2 : ℝ) • c - x) = x := by abel
    rwa [this] at h2
  obtain ⟨c, m, g, ⟨hg_ne, hg_np⟩, _, hQeq⟩ :=
    lemma_5_1_zonotope hk hQpoly hQbody hsym
  -- Every g j has entries in {-1, 0, 1}: for each j₀, pick ℓ with ℓ (g j₀) = 0 and ℓ (g j) ≠ 0 (j ≠ j₀)
  have hg_entries : ∀ j₀ i, g j₀ i = -1 ∨ g j₀ i = 0 ∨ g j₀ i = 1 := by
    intro j₀ i
    obtain ⟨f₀, _, hf₀pos⟩ := annihilator_separation (⊥ : Submodule ℝ (Fin k → ℝ))
      (by simpa using hg_ne j₀)
    let f : (Fin k → ℝ) →ₗ[ℝ] ℝ := (f₀ (g j₀))⁻¹ • f₀
    have hfg : f (g j₀) = 1 := by
      change (f₀ (g j₀))⁻¹ * f₀ (g j₀) = 1; exact inv_mul_cancel₀ hf₀pos.ne'
    let W : Submodule ℝ (Fin k → ℝ) := LinearMap.ker f
    let proj_raw : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.id - f.smulRight (g j₀)
    let πW : (Fin k → ℝ) →ₗ[ℝ] W := proj_raw.codRestrict W fun x => by
      change f (x - f x • g j₀) = 0; rw [map_sub, map_smul, smul_eq_mul, hfg, mul_one, sub_self]
    let S : Finset W := (Finset.univ.erase j₀).image fun j => πW (g j)
    have hS : ∀ w ∈ S, w ≠ 0 := by
      intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      intro h0
      have h1 : g j - f (g j) • g j₀ = 0 := congrArg Subtype.val h0
      exact hg_np j j₀ hne ⟨f (g j), sub_eq_zero.mp h1⟩
    obtain ⟨ℓW, hℓW⟩ := exists_linear_avoiding_nonzero S hS
    let ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ := ℓW.comp πW
    have hℓ0 : ℓ (g j₀) = 0 := by
      have : πW (g j₀) = 0 := Subtype.ext (by change g j₀ - f (g j₀) • g j₀ = 0; rw [hfg, one_smul, sub_self])
      simp [ℓ, this]
    have hℓ_ne : ∀ j, j ≠ j₀ → ℓ (g j) ≠ 0 := fun j hj =>
      hℓW (πW (g j)) (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    let a : Fin k → ℝ := c + ∑ j ∈ Finset.univ.erase j₀, if 0 < ℓ (g j) then g j else 0
    let b : Fin k → ℝ := a + g j₀
    have ha_ext : a ∈ Q.extremePoints ℝ := by
      -- Unique maximizer of ℓ - ε • f on Q for tiny ε > 0
      let B : ℝ := 1 + ∑ j ∈ Finset.univ.erase j₀, (|f (g j)| + 1) / |ℓ (g j)|
      have hBpos : 0 < B := by
        have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, (|f (g j)| + 1) / |ℓ (g j)| :=
          Finset.sum_nonneg fun j _ => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (abs_nonneg _)
        linarith
      let ε : ℝ := B⁻¹
      have hεpos : 0 < ε := inv_pos.mpr hBpos
      let ℓa : (Fin k → ℝ) →ₗ[ℝ] ℝ := ℓ - ε • f
      have hℓa_sign : ∀ j, j ≠ j₀ → ((0 < ℓa (g j)) ↔ (0 < ℓ (g j))) ∧ ℓa (g j) ≠ 0 := by
        intro j hj
        have hj' : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hle : (|f (g j)| + 1) / |ℓ (g j)| ≤
            ∑ r ∈ Finset.univ.erase j₀, (|f (g r)| + 1) / |ℓ (g r)| :=
          Finset.single_le_sum (f := fun r => (|f (g r)| + 1) / |ℓ (g r)|)
            (fun r _ => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (abs_nonneg _)) hj'
        have hltB : (|f (g j)| + 1) / |ℓ (g j)| < B := by linarith
        have hmul := (div_lt_iff₀ (abs_pos.mpr (hℓ_ne j hj))).mp hltB
        have hεmul : ε * (|f (g j)| + 1) < |ℓ (g j)| := by
          have := mul_lt_mul_of_pos_left hmul hεpos
          rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
        simp only [ℓa, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (hℓ_ne j hj) with hneg | hpos
        · have habs : |ℓ (g j)| = -ℓ (g j) := abs_of_neg hneg
          have h1 : ℓ (g j) - ε * f (g j) < 0 := by
            have := neg_abs_le (f (g j)); nlinarith
          exact ⟨⟨fun h => absurd h (not_lt.mpr h1.le), fun h => absurd h (not_lt.mpr hneg.le)⟩, h1.ne⟩
        · have habs : |ℓ (g j)| = ℓ (g j) := abs_of_pos hpos
          have h1 : 0 < ℓ (g j) - ε * f (g j) := by
            have := le_abs_self (f (g j)); nlinarith
          exact ⟨⟨fun _ => hpos, fun _ => h1⟩, h1.ne'⟩
      have haQ : a ∈ Q := by
        rw [hQeq]
        refine ⟨∑ j : Fin m, (if j ≠ j₀ ∧ 0 < ℓ (g j) then (1 : ℝ) else 0) • g j,
          ⟨fun j => if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0, fun j => by dsimp only; split_ifs <;> simp, rfl⟩, ?_⟩
        dsimp [a]; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        by_cases hp : 0 < ℓ (g j) <;> simp [hne, hp]
      have ha_strict : ∀ x ∈ Q, x ≠ a → ℓa x < ℓa a := by
        intro x hx hne
        rw [hQeq] at hx; obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hx
        have hsub : ℓa (c + ∑ j, t j • g j) - ℓa a =
            ∑ j, (t j - (if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0)) * ℓa (g j) := by
          have ha_eq : a = c + ∑ j : Fin m, (if j ≠ j₀ ∧ 0 < ℓ (g j) then (1 : ℝ) else 0) • g j := by
            dsimp [a]; congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne' : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            by_cases hp : 0 < ℓ (g j) <;> simp [hne', hp]
          rw [ha_eq, map_add, map_add, map_sum, map_sum]
          simp_rw [map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]; ring
        have hterm_le : ∀ j : Fin m, (t j - (if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0)) * ℓa (g j) ≤ 0 := fun j => by
          by_cases hj : j = j₀
          · subst hj; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
            have hval : ℓa (g j) = -ε := by simp [ℓa, hℓ0, hfg]
            rw [hval]; nlinarith [(ht j).1]
          · by_cases hp : 0 < ℓ (g j)
            · simp only [hj, hp, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
              have hp' : 0 < ℓa (g j) := (hℓa_sign j hj).1.mpr hp
              nlinarith [(ht j).2]
            · simp only [hj, hp, and_false, ↓reduceIte, sub_zero, ne_eq, not_false_eq_true]
              have hn' : ℓa (g j) < 0 := lt_of_le_of_ne
                (not_lt.mp fun h => hp ((hℓa_sign j hj).1.mp h)) (hℓa_sign j hj).2
              nlinarith [(ht j).1]
        have hex_lt : ∃ j : Fin m, (t j - (if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0)) * ℓa (g j) < 0 := by
          by_contra hall; push Not at hall
          apply hne
          have ha_eq : a = c + ∑ j : Fin m, (if j ≠ j₀ ∧ 0 < ℓ (g j) then (1 : ℝ) else 0) • g j := by
            dsimp [a]; congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne' : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            by_cases hp : 0 < ℓ (g j) <;> simp [hne', hp]
          rw [ha_eq]; congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h0 := le_antisymm (hterm_le j) (hall j)
          have hnz : ℓa (g j) ≠ 0 := by
            by_cases hj : j = j₀
            · subst hj; simp [ℓa, hℓ0, hfg, hεpos.ne']
            · exact (hℓa_sign j hj).2
          have ht_eq : t j = if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnz)
          rw [ht_eq]
        obtain ⟨j₁, hj₁⟩ := hex_lt
        have hsum_neg : ∑ j, (t j - (if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0)) * ℓa (g j) < 0 := by
          have := Finset.sum_lt_sum (s := Finset.univ)
            (f := fun j => (t j - (if j ≠ j₀ ∧ 0 < ℓ (g j) then 1 else 0)) * ℓa (g j))
            (g := fun _ => (0 : ℝ)) (fun j _ => hterm_le j) ⟨j₁, Finset.mem_univ j₁, hj₁⟩
          simpa using this
        linarith
      refine extreme_of_left_aux haQ fun y hy z hz s t hs ht hst hcomb => ?_
      by_contra hya
      have h1 := ha_strict y hy hya
      have h2 : ℓa z ≤ ℓa a := by by_cases hza : z = a; rw [hza]; exact (ha_strict z hz hza).le
      have h3 := congrArg ℓa hcomb
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
      have : ℓa a = s * ℓa a + t * ℓa a := by rw [← add_mul, hst, one_mul]
      nlinarith
    have hb_ext : b ∈ Q.extremePoints ℝ := by
      let B : ℝ := 1 + ∑ j ∈ Finset.univ.erase j₀, (|f (g j)| + 1) / |ℓ (g j)|
      have hBpos : 0 < B := by
        have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, (|f (g j)| + 1) / |ℓ (g j)| :=
          Finset.sum_nonneg fun j _ => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (abs_nonneg _)
        linarith
      let ε : ℝ := B⁻¹
      have hεpos : 0 < ε := inv_pos.mpr hBpos
      let ℓb : (Fin k → ℝ) →ₗ[ℝ] ℝ := ℓ + ε • f
      have hℓb_sign : ∀ j, j ≠ j₀ → ((0 < ℓb (g j)) ↔ (0 < ℓ (g j))) ∧ ℓb (g j) ≠ 0 := by
        intro j hj
        have hj' : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hle : (|f (g j)| + 1) / |ℓ (g j)| ≤
            ∑ r ∈ Finset.univ.erase j₀, (|f (g r)| + 1) / |ℓ (g r)| :=
          Finset.single_le_sum (f := fun r => (|f (g r)| + 1) / |ℓ (g r)|)
            (fun r _ => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (abs_nonneg _)) hj'
        have hltB : (|f (g j)| + 1) / |ℓ (g j)| < B := by linarith
        have hmul := (div_lt_iff₀ (abs_pos.mpr (hℓ_ne j hj))).mp hltB
        have hεmul : ε * (|f (g j)| + 1) < |ℓ (g j)| := by
          have := mul_lt_mul_of_pos_left hmul hεpos
          rwa [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul] at this
        simp only [ℓb, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (hℓ_ne j hj) with hneg | hpos
        · have habs : |ℓ (g j)| = -ℓ (g j) := abs_of_neg hneg
          have h1 : ℓ (g j) + ε * f (g j) < 0 := by
            have := le_abs_self (f (g j)); nlinarith
          exact ⟨⟨fun h => absurd h (not_lt.mpr h1.le), fun h => absurd h (not_lt.mpr hneg.le)⟩, h1.ne⟩
        · have habs : |ℓ (g j)| = ℓ (g j) := abs_of_pos hpos
          have h1 : 0 < ℓ (g j) + ε * f (g j) := by
            have := neg_abs_le (f (g j)); nlinarith
          exact ⟨⟨fun _ => hpos, fun _ => h1⟩, h1.ne'⟩
      have hb_eq : b = c + ∑ j : Fin m, (if j = j₀ ∨ 0 < ℓ (g j) then (1 : ℝ) else 0) • g j := by
        dsimp [b, a]
        rw [add_assoc]; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [true_or, ↓reduceIte, one_smul]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        by_cases hp : 0 < ℓ (g j) <;> simp [hne, hp]
      have hbQ : b ∈ Q := by
        rw [hQeq]
        exact ⟨_, ⟨fun j => if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0, fun j => by dsimp only; split_ifs <;> simp, rfl⟩,
          hb_eq.symm⟩
      have hb_strict : ∀ x ∈ Q, x ≠ b → ℓb x < ℓb b := by
        intro x hx hne
        rw [hQeq] at hx; obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hx
        have hsub : ℓb (c + ∑ j, t j • g j) - ℓb b =
            ∑ j, (t j - (if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0)) * ℓb (g j) := by
          rw [hb_eq, map_add, map_add, map_sum, map_sum]
          simp_rw [map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]; ring
        have hterm_le : ∀ j : Fin m, (t j - (if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0)) * ℓb (g j) ≤ 0 := fun j => by
          by_cases hj : j = j₀
          · subst hj; simp only [true_or, ↓reduceIte]
            have hval : ℓb (g j) = ε := by simp [ℓb, hℓ0, hfg]
            rw [hval]; nlinarith [(ht j).2]
          · by_cases hp : 0 < ℓ (g j)
            · simp only [hj, hp, or_true, ↓reduceIte]
              have hp' : 0 < ℓb (g j) := (hℓb_sign j hj).1.mpr hp
              nlinarith [(ht j).2]
            · simp only [hj, hp, or_self, ↓reduceIte, sub_zero]
              have hn' : ℓb (g j) < 0 := lt_of_le_of_ne
                (not_lt.mp fun h => hp ((hℓb_sign j hj).1.mp h)) (hℓb_sign j hj).2
              nlinarith [(ht j).1]
        have hex_lt : ∃ j : Fin m, (t j - (if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0)) * ℓb (g j) < 0 := by
          by_contra hall; push Not at hall
          apply hne
          rw [hb_eq]; congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h0 := le_antisymm (hterm_le j) (hall j)
          have hnz : ℓb (g j) ≠ 0 := by
            by_cases hj : j = j₀
            · subst hj; simp [ℓb, hℓ0, hfg, hεpos.ne']
            · exact (hℓb_sign j hj).2
          have ht_eq : t j = if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnz)
          rw [ht_eq]
        obtain ⟨j₁, hj₁⟩ := hex_lt
        have hsum_neg : ∑ j, (t j - (if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0)) * ℓb (g j) < 0 := by
          have := Finset.sum_lt_sum (s := Finset.univ)
            (f := fun j => (t j - (if j = j₀ ∨ 0 < ℓ (g j) then 1 else 0)) * ℓb (g j))
            (g := fun _ => (0 : ℝ)) (fun j _ => hterm_le j) ⟨j₁, Finset.mem_univ j₁, hj₁⟩
          simpa using this
        linarith
      refine extreme_of_left_aux hbQ fun y hy z hz s t hs ht hst hcomb => ?_
      by_contra hyb
      have h1 := hb_strict y hy hyb
      have h2 : ℓb z ≤ ℓb b := by by_cases hzb : z = b; rw [hzb]; exact (hb_strict z hz hzb).le
      have h3 := congrArg ℓb hcomb
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
      have : ℓb b = s * ℓb b + t * ℓb b := by rw [← add_mul, hst, one_mul]
      nlinarith
    have ha_bin : a i = 0 ∨ a i = 1 := by
      have haC := hQext_sub ha_ext; rw [unitCube_extremePoints_eq] at haC
      obtain ⟨bt, hbt⟩ := haC; rw [← hbt]; by_cases h : bt i <;> simp [h]
    have hb_bin : b i = 0 ∨ b i = 1 := by
      have hbC := hQext_sub hb_ext; rw [unitCube_extremePoints_eq] at hbC
      obtain ⟨bt, hbt⟩ := hbC; rw [← hbt]; by_cases h : bt i <;> simp [h]
    have hg_diff : g j₀ i = b i - a i := by dsimp [b]; ring
    rw [hg_diff]
    rcases ha_bin with ha0 | ha1 <;> rcases hb_bin with hb0 | hb1
    · right; left; linarith
    · right; right; linarith
    · left; linarith
    · right; left; linarith
  -- Coordinate widths ∑_j |g j i| = 1 for every i : Fin k!
  have hwidth : ∀ i : Fin k, (∑ j : Fin m, |g j i|) = 1 ∧
      (c i + ∑ j : Fin m, if 0 ≤ g j i then 0 else g j i) = 0 := by
    intro i
    let x_max : Fin k → ℝ := c + ∑ j : Fin m, (if 0 ≤ g j i then (1 : ℝ) else 0) • g j
    let x_min : Fin k → ℝ := c + ∑ j : Fin m, (if 0 ≤ g j i then (0 : ℝ) else 1) • g j
    have hmaxQ : x_max ∈ Q := by
      rw [hQeq]; exact ⟨_, ⟨fun j => if 0 ≤ g j i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp, rfl⟩, rfl⟩
    have hminQ : x_min ∈ Q := by
      rw [hQeq]; exact ⟨_, ⟨fun j => if 0 ≤ g j i then 0 else 1, fun j => by dsimp only; split_ifs <;> simp, rfl⟩, rfl⟩
    have hdiff : x_max i - x_min i = ∑ j : Fin m, |g j i| := by
      dsimp [x_max, x_min]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hnn : 0 ≤ g j i
      · simp [hnn, abs_of_nonneg hnn]
      · simp [hnn, abs_of_neg (not_le.mp hnn)]
    have hle1 : ∑ j : Fin m, |g j i| ≤ 1 := by
      have h1 := (hQsub hmaxQ i).2; have h2 := (hQsub hminQ i).1; linarith
    have hpos : 0 < ∑ j : Fin m, |g j i| := by
      obtain ⟨p, hp⟩ := hQbody.interior_nonempty
      obtain ⟨t, ht, hpt⟩ := interior_step hp (Pi.single i 1)
      have hpQ : p ∈ Q := interior_subset hp
      rw [hQeq] at hpQ hpt
      obtain ⟨_, ⟨tp, htp, rfl⟩, rfl⟩ := hpQ
      obtain ⟨_, ⟨tq, htq, hq_eq⟩, hpt_eq⟩ := hpt
      have hbound : ∀ x ∈ Q, x_min i ≤ x i ∧ x i ≤ x_max i := by
        intro x hx; rw [hQeq] at hx; obtain ⟨_, ⟨tx, htx, rfl⟩, rfl⟩ := hx
        dsimp [x_min, x_max]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        constructor
        · exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => by
            by_cases hnn : 0 ≤ g j i
            · rw [ite_eq_left hnn, zero_mul]; exact mul_nonneg (htx j).1 hnn
            · rw [ite_eq_right hnn, one_mul]; nlinarith [(htx j).2, not_le.mp hnn])
        · exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => by
            by_cases hnn : 0 ≤ g j i
            · rw [ite_eq_left hnn, one_mul]; nlinarith [(htx j).2]
            · rw [ite_eq_right hnn, zero_mul]; nlinarith [(htx j).1, not_le.mp hnn])
      have hp_mem : c + ∑ j, tp j • g j ∈ Q := by rw [hQeq]; exact ⟨_, ⟨tp, htp, rfl⟩, rfl⟩
      have hpt_mem : c + ∑ j, tp j • g j + t • Pi.single i 1 ∈ Q := by
        rw [hQeq]; exact ⟨_, ⟨tq, htq, hq_eq⟩, hpt_eq⟩
      have h1 : x_min i ≤ c i + (∑ j, tp j • g j) i := (hbound _ hp_mem).1
      have h2 := (hbound _ hpt_mem).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h2
      linarith
    have habs_int : ∀ j : Fin m, |g j i| = 0 ∨ |g j i| = 1 := fun j => by
      rcases hg_entries j i with h | h | h <;> simp [h]
    have hsum_nat : ∑ j : Fin m, |g j i| = ((Finset.univ.filter fun j : Fin m => |g j i| = 1).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases habs_int j with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    have hcard1 : (Finset.univ.filter fun j : Fin m => |g j i| = 1).card = 1 := by
      rw [hsum_nat] at hpos hle1
      have h1 : 0 < (Finset.univ.filter fun j : Fin m => |g j i| = 1).card := by exact_mod_cast hpos
      have h2 : (Finset.univ.filter fun j : Fin m => |g j i| = 1).card ≤ 1 := by exact_mod_cast hle1
      omega
    have hsum1 : ∑ j : Fin m, |g j i| = 1 := by rw [hsum_nat, hcard1]; norm_num
    have hmin0 : x_min i = 0 := by
      have h1 := (hQsub hminQ i).1; have h2 := (hQsub hmaxQ i).2; linarith
    refine ⟨hsum1, ?_⟩
    have hmin_eq : c i + ∑ j : Fin m, (if 0 ≤ g j i then 0 else g j i) = x_min i := by
      dsimp [x_min]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => by by_cases h : 0 ≤ g j i <;> simp [h]
    rw [hmin_eq, hmin0]
  -- Each i : Fin k has a unique j(i) : Fin m with |g (j i) i| = 1; and m = k so j is a bijection!
  have hex_unique_j : ∀ i : Fin k, ∃! j : Fin m, |g j i| = 1 := by
    intro i
    have habs_int : ∀ j : Fin m, |g j i| = 0 ∨ |g j i| = 1 := fun j => by
      rcases hg_entries j i with h | h | h <;> simp [h]
    have hsum_nat : ∑ j : Fin m, |g j i| = ((Finset.univ.filter fun j : Fin m => |g j i| = 1).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases habs_int j with h0 | h1
      · simp [h0]
      · simp [h1]
    have hcard1 : (Finset.univ.filter fun j : Fin m => |g j i| = 1).card = 1 := by
      have h1 := (hwidth i).1; rw [hsum_nat] at h1; exact_mod_cast h1
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨j, ?_, fun j' hj' => ?_⟩
    · have hm : j ∈ Finset.univ.filter (fun r : Fin m => |g r i| = 1) := by rw [hj]; simp
      exact (Finset.mem_filter.mp hm).2
    · have hm : j' ∈ Finset.univ.filter (fun r : Fin m => |g r i| = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
      rw [hj] at hm; exact Finset.mem_singleton.mp hm
  choose idx hidx_eq hidx_uniq using hex_unique_j
  have hidx_surj : Function.Surjective idx := by
    intro j
    have hex_i : ∃ i : Fin k, g j i ≠ 0 := by
      by_contra hall; push Not at hall; exact hg_ne j (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    have h1 : |g j i| = 1 := by
      rcases hg_entries j i with h | h | h
      · simp [h]
      · exact absurd h hi
      · simp [h]
    exact ⟨i, (hidx_uniq i j h1).symm⟩
  have hspan_g : Submodule.span ℝ (Set.range g) = ⊤ := by
    apply top_unique
    rw [← body_span_top hQbody]
    apply span_le_of_differences
    intro x hx y hy
    rw [hQeq] at hx hy
    obtain ⟨_, ⟨tx, _, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨ty, _, rfl⟩, rfl⟩ := hy
    have hdiff : (c + ∑ j, tx j • g j) - (c + ∑ j, ty j • g j) =
        ∑ j, (tx j - ty j) • g j := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [sub_smul]
    rw [hdiff]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hk_le_m : k ≤ m := by
    have hrange_eq : Set.range g = ((Finset.univ.image g : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
      ext x; simp
    have h1 := finrank_span_le_card (R := ℝ) (Set.range g)
    rw [hspan_g, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (Set.range g).toFinset = Finset.univ.image g := by
      ext x; simp
    have h3 : (Finset.univ.image g).card ≤ m :=
      Finset.card_image_le.trans (by simp)
    rw [h2] at h1; omega
  have hm_le_k : m ≤ k := by
    have := Fintype.card_le_of_surjective idx hidx_surj
    simpa using this
  have hmk : m = k := le_antisymm hm_le_k hk_le_m
  have hidx_inj : Function.Injective idx := by
    have hcard_eq : Fintype.card (Fin k) = Fintype.card (Fin m) := by simp [hmk]
    exact (Fintype.bijective_iff_surjective_and_card idx).mpr ⟨hidx_surj, hcard_eq⟩ |>.1
  let eIdx : Fin k ≃ Fin m := Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩
  apply Set.Subset.antisymm hQsub
  intro y hy
  rw [hQeq]
  let t : Fin m → ℝ := fun j =>
    let i := eIdx.symm j
    if g j i = 1 then y i else 1 - y i
  refine ⟨∑ j : Fin m, t j • g j, ⟨t, fun j => ?_, rfl⟩, ?_⟩
  · dsimp [t]; split_ifs
    · exact hy (eIdx.symm j)
    · exact ⟨by linarith [(hy (eIdx.symm j)).2], by linarith [(hy (eIdx.symm j)).1]⟩
  · ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hother : ∀ j : Fin m, j ≠ idx i → g j i = 0 := fun j hj => by
      by_contra hnz
      have h1 : |g j i| = 1 := by rcases hg_entries j i with h | h | h <;> simp_all
      exact hj (hidx_uniq i j h1)
    rw [Finset.sum_eq_single (idx i) (fun j _ hj => by rw [hother j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hmin_i := (hwidth i).2
    rw [Finset.sum_eq_single (idx i) (fun j _ hj => by rw [hother j hj]; simp)
      (fun h => absurd (Finset.mem_univ _) h)] at hmin_i
    have hsymm : eIdx.symm (idx i) = i := eIdx.symm_apply_apply i
    have hgi_cases : g (idx i) i = 1 ∨ g (idx i) i = -1 := by
      have h1 : |g (idx i) i| = 1 := hidx_eq i
      rcases hg_entries (idx i) i with h | h | h
      · right; exact h
      · rw [h, abs_zero] at h1; norm_num at h1
      · left; exact h
    dsimp [t]; rw [hsymm]
    rcases hgi_cases with hg1 | hgm1
    · rw [hg1] at hmin_i ⊢; norm_num at hmin_i ⊢; linarith
    · rw [hgm1] at hmin_i ⊢; norm_num at hmin_i ⊢; linarith

private lemma binary_upper_face {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hbin : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ)
    (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      (∀ v ∈ K.extremePoints ℝ, l v ≤ s (π v)) ∧
      ∀ q ∈ (unitCube k).extremePoints ℝ, ∃ x ∈ K, π x = q ∧ l x = s q := by
  have hQeq : π '' K = unitCube k :=
    binary_image_eq_unitCube hk hkd hPoly hBody hnotri π σ hπσ hbin
  have hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ := by
    rw [hQeq]; exact hbin
  -- Define M (ℓ) q := max_{v ∈ V_q} ℓ v for each corner q ∈ {0, 1}^k
  let Vq : (Fin k → ℝ) → Finset (Fin d → ℝ) := fun q =>
    hPoly.extremePoints_finite.toFinset.filter fun v => π v = q
  have hVq_ne : ∀ q ∈ (unitCube k).extremePoints ℝ, (Vq q).Nonempty := by
    intro q hq
    have hqQ : q ∈ (π '' K).extremePoints ℝ := by rwa [hQeq]
    have hFpoly := vertex_fiber_polytope hPoly π σ hπσ hqQ
    have hFne := fiber_nonempty π σ hπσ hqQ.1
    obtain ⟨u, hu⟩ : (fiberInKer K π σ q).extremePoints ℝ |>.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hEq := hFpoly.convexHull_extremePoints
      rw [hemp, convexHull_empty] at hEq
      obtain ⟨x, hx⟩ := hFne; rw [← hEq] at hx; exact hx
    have hv_ext : σ q + u.1 ∈ K.extremePoints ℝ := by
      refine extreme_of_left_aux hu.1 fun a ha b hb s t hs ht hst hcomb => ?_
      have hπc : s • π a + t • π b = q := by
        have := congrArg π hcomb
        rw [map_add, map_smul, map_smul, map_add, right_inverse_apply π σ hπσ,
          show π u.1 = 0 from u.2, add_zero] at this
        exact this
      have hπa : π a = q := extreme_left_aux hqQ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hs ht hst hπc
      have hπb : π b = q :=
        extreme_left_aux hqQ ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ht hs (by linarith) (by rw [add_comm, hπc])
      have hRa : residual π σ hπσ a ∈ fiberInKer K π σ q := by
        rw [← hπa]; exact residual_mem π σ hπσ ha
      have hRb : residual π σ hπσ b ∈ fiberInKer K π σ q := by
        rw [← hπb]; exact residual_mem π σ hπσ hb
      have hRc : s • residual π σ hπσ a + t • residual π σ hπσ b = u := by
        rw [← map_smul, ← map_smul, ← map_add, hcomb]; exact residual_mk π σ hπσ q u
      have hRa_eq := extreme_left_aux hu hRa hRb hs ht hst hRc
      rw [← hπa, ← hRa_eq]; exact (residual_reconstruct π σ hπσ a).symm
    refine ⟨σ q + u.1, Finset.mem_filter.mpr ⟨hPoly.extremePoints_finite.mem_toFinset.mpr hv_ext, ?_⟩⟩
    rw [map_add, right_inverse_apply π σ hπσ, show π u.1 = 0 from u.2, add_zero]
  let M : ((Fin d → ℝ) →ₗ[ℝ] ℝ) → (Fin k → ℝ) → ℝ := fun ℓ q =>
    if hq : q ∈ (unitCube k).extremePoints ℝ then
      (Vq q).sup' (hVq_ne q hq) ℓ
    else 0
  have hM_att : ∀ ℓ, ∀ q ∈ (unitCube k).extremePoints ℝ,
      (∀ v ∈ K.extremePoints ℝ, π v = q → ℓ v ≤ M ℓ q) ∧
      ∃ v ∈ K.extremePoints ℝ, π v = q ∧ ℓ v = M ℓ q := by
    intro ℓ q hq
    simp only [M, dite_eq_left hq]
    constructor
    · intro v hv hπv
      exact Finset.le_sup' ℓ (Finset.mem_filter.mpr
        ⟨hPoly.extremePoints_finite.mem_toFinset.mpr hv, hπv⟩)
    · obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (Vq q) ℓ (hVq_ne q hq)
      have hv' := Finset.mem_filter.mp hv
      refine ⟨v, hPoly.extremePoints_finite.mem_toFinset.mp hv'.1, hv'.2, ?_⟩
      exact le_antisymm (Finset.le_sup' ℓ hv) (Finset.sup'_le _ _ fun u hu => hvmax u hu)
  -- Parallelogram identity on every coordinate 2-face for generic ℓ (unique maximizer in each Vq q)
  have hpara_generic : ∀ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ,
      (∀ q ∈ (unitCube k).extremePoints ℝ, ∀ v₁ ∈ Vq q, ∀ v₂ ∈ Vq q, v₁ ≠ v₂ → ℓ v₁ ≠ ℓ v₂) →
      ∀ (q00 : Fin k → ℝ) (i j : Fin k), i ≠ j →
        q00 ∈ (unitCube k).extremePoints ℝ → q00 i = 0 → q00 j = 0 →
        let q10 := Function.update q00 i 1
        let q01 := Function.update q00 j 1
        let q11 := Function.update (Function.update q00 i 1) j 1
        M ℓ q00 + M ℓ q11 = M ℓ q10 + M ℓ q01 := by
    intro ℓ hgen q00 i j hij hq00 hqi hqj q10 q01 q11
    have hq_bin : ∀ q ∈ (unitCube k).extremePoints ℝ, ∀ r, q r = 0 ∨ q r = 1 := by
      intro q hq r; rw [unitCube_extremePoints_eq] at hq; obtain ⟨b, rfl⟩ := hq
      by_cases hb : b r <;> simp [hb]
    have hq10 : q10 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
      by_cases hr : r = i
      · right; simp [q10, hr]
      · simp [q10, hr]; exact hq_bin q00 hq00 r
    have hq01 : q01 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
      by_cases hr : r = j
      · right; simp [q01, hr]
      · simp [q01, hr]; exact hq_bin q00 hq00 r
    have hq11 : q11 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
      by_cases hrj : r = j
      · right; simp [q11, hrj]
      · by_cases hri : r = i
        · subst hri; right; simp [q11, Function.update_of_ne hrj]
        · simp [q11, hrj, hri]; exact hq_bin q00 hq00 r
    -- Coordinate square S is an exposed face of unitCube k
    let φS : (Fin k → ℝ) →ᵃ[ℝ] ℝ :=
      ∑ r ∈ (Finset.univ.erase i).erase j,
        if q00 r = 0 then (LinearMap.proj r).toAffineMap
        else AffineMap.const ℝ _ (1 : ℝ) - (LinearMap.proj r).toAffineMap
    have hφS_eval : ∀ x : Fin k → ℝ, φS x =
        ∑ r ∈ (Finset.univ.erase i).erase j, if q00 r = 0 then x r else 1 - x r := fun x => by
      dsimp [φS]
      have hsum : ∀ (s : Finset (Fin k)) (f : Fin k → (Fin k → ℝ) →ᵃ[ℝ] ℝ),
          (∑ r ∈ s, f r) x = ∑ r ∈ s, f r x := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> rfl
    have hφS_nn : ∀ x ∈ unitCube k, 0 ≤ φS x := fun x hx => by
      rw [hφS_eval]
      exact Finset.sum_nonneg fun r _ => by
        split_ifs
        · exact (hx r).1
        · linarith [(hx r).2]
    let S : Set (Fin k → ℝ) := {x ∈ unitCube k | φS x = 0}
    have hS_verts : ∀ q ∈ (unitCube k).extremePoints ℝ,
        q ∈ S ↔ q = q00 ∨ q = q10 ∨ q = q01 ∨ q = q11 := by
      intro q hq
      constructor
      · intro ⟨hqC, hφ0⟩
        rw [hφS_eval] at hφ0
        have hzero : ∀ r ∈ (Finset.univ.erase i).erase j, q r = q00 r := by
          intro r hr
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
            split_ifs; exact (hqC t).1; linarith [(hqC t).2]).mp hφ0 r hr
          rcases hq_bin q00 hq00 r with h0 | h1
          · rw [if_pos h0] at hterm; rw [hterm, h0]
          · rw [if_neg (by linarith : q00 r ≠ 0)] at hterm; linarith
        rcases hq_bin q hq i with hi0 | hi1 <;> rcases hq_bin q hq j with hj0 | hj1
        · left; ext r
          by_cases hri : r = i; · rw [hri, hi0, hqi]
          by_cases hrj : r = j; · rw [hrj, hj0, hqj]
          exact hzero r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩)
        · right; right; left; ext r
          by_cases hrj : r = j; · rw [hrj, hj1]; simp [q01]
          by_cases hri : r = i; · rw [hri, hi0]; simp [q01, hij, hqi]
          have := hzero r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩)
          simp [q01, hrj, this]
        · right; left; ext r
          by_cases hri : r = i; · rw [hri, hi1]; simp [q10]
          by_cases hrj : r = j; · rw [hrj, hj0]; simp [q10, hij.symm, hqj]
          have := hzero r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩)
          simp [q10, hri, this]
        · right; right; right; ext r
          by_cases hrj : r = j; · rw [hrj, hj1]; simp [q11]
          by_cases hri : r = i; · rw [hri, hi1]; simp [q11, hij]
          have := hzero r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩)
          simp [q11, hrj, hri, this]
      · rintro (hq_eq | hq_eq | hq_eq | hq_eq)
        · subst hq_eq; refine ⟨hq.1, ?_⟩; rw [hφS_eval]
          refine Finset.sum_eq_zero fun r _ => ?_
          rcases hq_bin q hq r with h0 | h1
          · rw [if_pos h0]; exact h0
          · rw [ite_eq_right (by linarith : q r ≠ 0)]; linarith
        · subst hq_eq; refine ⟨hq.1, ?_⟩; rw [hφS_eval]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp only [q10, Function.update_of_ne hri]
          rcases hq_bin q00 hq00 r with h0 | h1
          · rw [if_pos h0]; exact h0
          · rw [ite_eq_right (by linarith : q00 r ≠ 0)]; linarith
        · subst hq_eq; refine ⟨hq.1, ?_⟩; rw [hφS_eval]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          simp only [q01, Function.update_of_ne hrj]
          rcases hq_bin q00 hq00 r with h0 | h1
          · rw [if_pos h0]; exact h0
          · rw [ite_eq_right (by linarith : q00 r ≠ 0)]; linarith
        · subst hq_eq; refine ⟨hq.1, ?_⟩; rw [hφS_eval]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp only [q11, Function.update_of_ne hrj, Function.update_of_ne hri]
          rcases hq_bin q00 hq00 r with h0 | h1
          · rw [if_pos h0]; exact h0
          · rw [ite_eq_right (by linarith : q00 r ≠ 0)]; linarith
    -- Helper: if 3 corners of S beat the 4th in affine lift, we get a triangular 2-face of K!
    have hno_tri_quad : ∀ (a b c d_pt : Fin k → ℝ),
        a ∈ (unitCube k).extremePoints ℝ → b ∈ (unitCube k).extremePoints ℝ →
        c ∈ (unitCube k).extremePoints ℝ → d_pt ∈ (unitCube k).extremePoints ℝ →
        ({a, b, c, d_pt} : Set (Fin k → ℝ)) = {q00, q10, q01, q11} →
        d_pt = b + c - a →
        LinearIndependent ℝ ![b - a, c - a] →
        M ℓ a + M ℓ d_pt ≤ M ℓ b + M ℓ c := by
      intro a b c d_pt ha hb hc hd_pt hset4 hd_eq hind_abc
      by_contra hlt; push Not at hlt
      -- Wait: if M a + M d_pt > M b + M c, then the affine function matching M at {a, b, d_pt}
      -- is strictly larger than M at c? Wait: d_pt = b + c - a => c = a + d_pt - b!
      -- Check α matching -M at {a, b, d_pt}: α c = α a + α d_pt - α b = -M a - M d_pt + M b < -M c!
      have hind_abd : LinearIndependent ℝ ![b - a, d_pt - a] := by
        rw [linearIndependent_iff'] at hind_abc ⊢
        intro s g hsum r hr
        have hd_sub : d_pt - a = (b - a) + (c - a) := by rw [hd_eq]; abel
        have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        have hsum' : (if (0 : Fin 2) ∈ s then g 0 else 0) • (b - a) +
            (if (1 : Fin 2) ∈ s then g 1 else 0) • (d_pt - a) = 0 := by
          have := Finset.sum_subset (Finset.subset_univ s) (f := fun t : Fin 2 =>
            (if t ∈ s then g t else 0) • (![b - a, d_pt - a] : Fin 2 → Fin k → ℝ) t)
            (by intro t _ ht; simp [ht])
          have hEq : ∑ t ∈ s, (if t ∈ s then g t else 0) • (![b - a, d_pt - a] : Fin 2 → Fin k → ℝ) t =
              ∑ t ∈ s, g t • (![b - a, d_pt - a] : Fin 2 → Fin k → ℝ) t :=
            Finset.sum_congr rfl fun t ht => by simp [ht]
          rw [hEq, hsum] at this
          rw [h01, Finset.sum_pair (by decide)] at this; exact this.symm
        set x0 := if (0 : Fin 2) ∈ s then g 0 else 0
        set x1 := if (1 : Fin 2) ∈ s then g 1 else 0
        have hrew : (x0 + x1) • (b - a) + x1 • (c - a) = 0 := by
          rw [hd_sub, smul_add] at hsum'
          rw [add_smul, ← hsum']; abel
        have hzero0 := hind_abc Finset.univ ![x0 + x1, x1]
          (by rw [h01, Finset.sum_pair (by decide)]; exact hrew) 0 (Finset.mem_univ 0)
        have hzero1 := hind_abc Finset.univ ![x0 + x1, x1]
          (by rw [h01, Finset.sum_pair (by decide)]; exact hrew) 1 (Finset.mem_univ 1)
        dsimp at hzero0 hzero1
        have hx1 : x1 = 0 := hzero1
        have hx0 : x0 = 0 := by linarith
        fin_cases r
        · have hr' : (0 : Fin 2) ∈ s := hr
          simp only [x0, hr', ↓reduceIte] at hx0; exact hx0
        · have hr' : (1 : Fin 2) ∈ s := hr
          simp only [x1, hr', ↓reduceIte] at hx1; exact hx1
      obtain ⟨α, hαa, hαb, hαd⟩ :=
        exists_affine_on_triple hind_abd (-M ℓ a) (-M ℓ b) (-M ℓ d_pt)
      have hαc : α c = -M ℓ a - M ℓ d_pt + M ℓ b := by
        have hc_eq : c = (1 : ℝ) • a + (1 : ℝ) • d_pt - (1 : ℝ) • b := by
          rw [hd_eq]; module
        have h1 : α c + α b = α a + α d_pt := by
          have hmid1 := affine_mix α c b (1 / 2) (1 / 2) (by norm_num)
          have hmid2 := affine_mix α a d_pt (1 / 2) (1 / 2) (by norm_num)
          have heq_pt : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • b = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • d_pt := by
            rw [hd_eq]; module
          rw [heq_pt] at hmid1
          simp only [smul_eq_mul] at hmid1 hmid2
          linarith
        linarith
      have hαc_strict : α c + M ℓ c < 0 := by linarith
      obtain ⟨va, hva_ext, hπva, hva_val⟩ := (hM_att ℓ a ha).2
      obtain ⟨vb, hvb_ext, hπvb, hvb_val⟩ := (hM_att ℓ b hb).2
      obtain ⟨vd, hvd_ext, hπvd, hvd_val⟩ := (hM_att ℓ d_pt hd_pt).2
      have huniq_pt : ∀ (q : Fin k → ℝ) (v₀ : Fin d → ℝ),
          q ∈ (unitCube k).extremePoints ℝ → v₀ ∈ K.extremePoints ℝ → π v₀ = q → ℓ v₀ = M ℓ q →
          ∀ v ∈ K.extremePoints ℝ, π v = q → ℓ v = M ℓ q → v = v₀ := by
        intro q v₀ hq hv₀ hπ0 hval0 v hv hπv hval
        by_contra hne
        exact hgen q hq v (Finset.mem_filter.mpr ⟨hPoly.extremePoints_finite.mem_toFinset.mpr hv, hπv⟩)
          v₀ (Finset.mem_filter.mpr ⟨hPoly.extremePoints_finite.mem_toFinset.mpr hv₀, hπ0⟩) hne (hval.trans hval0.symm)
      let H : Set (Fin d → ℝ) := {x ∈ K | φS (π x) = 0}
      have hHexp : IsExposedFace K H :=
        ⟨fun _ hx => hx.1, φS.comp π.toAffineMap,
          fun x hx => hφS_nn (π x) (hQeq ▸ ⟨x, hx, rfl⟩), rfl⟩
      obtain ⟨hHext, hHpoly⟩ := exposedFace_extremePoints hPoly hHexp
      let ψ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := -(α.comp π.toAffineMap + ℓ.toAffineMap)
      have hψ_eval : ∀ x, ψ x = -(α (π x) + ℓ x) := fun _ => rfl
      have hhab : a ≠ b := fun h => by
        have := (linearIndependent_iff'.mp hind_abd) {0} (fun _ => 1) (by simp [h]) 0 (by simp)
        norm_num at this
      have hhad : a ≠ d_pt := fun h => by
        have := (linearIndependent_iff'.mp hind_abd) {1} (fun _ => 1) (by simp [h]) 1 (by simp)
        norm_num at this
      have hhbd : b ≠ d_pt := fun h => by
        have := (linearIndependent_iff'.mp hind_abd) Finset.univ ![1, -1]
          (by rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
              simp [h]) 0 (Finset.mem_univ 0)
        norm_num at this
      have hψ_vert : ∀ v ∈ H.extremePoints ℝ,
          0 ≤ ψ v ∧ (ψ v = 0 ↔ v ∈ ({va, vb, vd} : Set _)) := by
        intro v hv
        have hvK : v ∈ K.extremePoints ℝ := (hHext ▸ hv).2
        have hπv_C : π v ∈ (unitCube k).extremePoints ℝ := hbin v hvK
        have hπv_S : π v ∈ S := ⟨hπv_C.1, hv.1.2⟩
        have hπv_4 : π v ∈ ({a, b, c, d_pt} : Set _) := by
          rw [hset4]; exact (hS_verts (π v) hπv_C).mp hπv_S
        rcases hπv_4 with h1 | h2 | h3 | h4
        · have hle := (hM_att ℓ a ha).1 v hvK h1
          rw [hψ_eval, h1, hαa]
          refine ⟨by linarith, ?_⟩
          constructor
          · intro h0; left; exact huniq_pt a va ha hva_ext hπva hva_val v hvK h1 (by linarith)
          · rintro (rfl | rfl | rfl)
            · rw [hva_val]; ring
            · exact absurd (h1.symm.trans hπvb) hhab
            · exact absurd (h1.symm.trans hπvd) hhad
        · have hle := (hM_att ℓ b hb).1 v hvK h2
          rw [hψ_eval, h2, hαb]
          refine ⟨by linarith, ?_⟩
          constructor
          · intro h0; right; left; exact huniq_pt b vb hb hvb_ext hπvb hvb_val v hvK h2 (by linarith)
          · rintro (rfl | rfl | rfl)
            · exact absurd (h2.symm.trans hπva) hhab.symm
            · rw [hvb_val]; ring
            · exact absurd (h2.symm.trans hπvd) hhbd
        · have hle := (hM_att ℓ c hc).1 v hvK h3
          rw [hψ_eval, h3]
          have hpos : 0 < -(α c + ℓ v) := by linarith
          refine ⟨hpos.le, ⟨fun h0 => absurd h0 hpos.ne', ?_⟩⟩
          rintro (rfl | rfl | rfl)
          · have : c ≠ a := fun h => by
              have := (linearIndependent_iff'.mp hind_abc) {1} (fun _ => 1) (by simp [h]) 1 (by simp)
              norm_num at this
            exact absurd (h3.symm.trans hπva) this
          · have : c ≠ b := fun h => by
              have := (linearIndependent_iff'.mp hind_abc) Finset.univ ![1, -1]
                (by rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
                    simp [h]) 0 (Finset.mem_univ 0)
              norm_num at this
            exact absurd (h3.symm.trans hπvb) this
          · have : c ≠ d_pt := fun h => by
              have hba0 : b - a = 0 := by
                have h1 : b - a = d_pt - c := by rw [hd_eq]; abel
                rw [h1, h, sub_self]
              have := (linearIndependent_iff'.mp hind_abc) {0} (fun _ => 1) (by simp [hba0]) 0 (by simp)
              norm_num at this
            exact absurd (h3.symm.trans hπvd) this
        · have hle := (hM_att ℓ d_pt hd_pt).1 v hvK h4
          rw [hψ_eval, h4, hαd]
          refine ⟨by linarith, ?_⟩
          constructor
          · intro h0; right; right; exact huniq_pt d_pt vd hd_pt hvd_ext hπvd hvd_val v hvK h4 (by linarith)
          · rintro (rfl | rfl | rfl)
            · exact absurd (h4.symm.trans hπva) hhad.symm
            · exact absurd (h4.symm.trans hπvb) hhbd.symm
            · rw [hvd_val]; ring
      have hψnn : ∀ x ∈ H, 0 ≤ ψ x := by
        have hc' : Convex ℝ {x | 0 ≤ ψ x} := by
          intro x hx y hy s t hs ht hst
          change 0 ≤ ψ (s • x + t • y)
          rw [affine_mix ψ x y s t hst, smul_eq_mul, smul_eq_mul]
          exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
        have hh := convexHull_min (fun v hv => (hψ_vert v hv).1) hc'
        rw [hHpoly.convexHull_extremePoints] at hh; exact fun x hx => hh hx
      let T' : Set (Fin d → ℝ) := {x ∈ H | ψ x = 0}
      have hT'expH : IsExposedFace H T' := ⟨fun _ hx => hx.1, ψ, hψnn, rfl⟩
      have hT'expK : IsExposedFace K T' := isExposedFace_trans_of_isPolytope hPoly hHexp hT'expH
      obtain ⟨hT'ext, hT'poly⟩ := exposedFace_extremePoints hHpoly hT'expH
      have hvaH : va ∈ H := ⟨hva_ext.1, by
        rw [hπva]
        exact ((hS_verts a ha).mpr (by
          have hm : a ∈ ({a, b, c, d_pt} : Set _) := by simp
          rw [hset4] at hm; exact hm)).2⟩
      have hvbH : vb ∈ H := ⟨hvb_ext.1, by
        rw [hπvb]
        exact ((hS_verts b hb).mpr (by
          have hm : b ∈ ({a, b, c, d_pt} : Set _) := by simp
          rw [hset4] at hm; exact hm)).2⟩
      have hvdH : vd ∈ H := ⟨hvd_ext.1, by
        rw [hπvd]
        exact ((hS_verts d_pt hd_pt).mpr (by
          have hm : d_pt ∈ ({a, b, c, d_pt} : Set _) := by simp
          rw [hset4] at hm; exact hm)).2⟩
      have hva_Hext : va ∈ H.extremePoints ℝ := by rw [hHext]; exact ⟨hvaH, hva_ext⟩
      have hvb_Hext : vb ∈ H.extremePoints ℝ := by rw [hHext]; exact ⟨hvbH, hvb_ext⟩
      have hvd_Hext : vd ∈ H.extremePoints ℝ := by rw [hHext]; exact ⟨hvdH, hvd_ext⟩
      have hT'ext_eq : T'.extremePoints ℝ = {va, vb, vd} := by
        rw [hT'ext]
        ext v; constructor
        · rintro ⟨⟨_, hψv⟩, hvH⟩; exact (hψ_vert v hvH).2.mp hψv
        · rintro (hv_eq | hv_eq | hv_eq)
          · rw [hv_eq]; exact ⟨⟨hvaH, (hψ_vert va hva_Hext).2.mpr (by simp)⟩, hva_Hext⟩
          · rw [hv_eq]; exact ⟨⟨hvbH, (hψ_vert vb hvb_Hext).2.mpr (by simp)⟩, hvb_Hext⟩
          · rw [hv_eq]; exact ⟨⟨hvdH, (hψ_vert vd hvd_Hext).2.mpr (by simp)⟩, hvd_Hext⟩
      have hv_ind : LinearIndependent ℝ ![vb - va, vd - va] := by
        rw [linearIndependent_iff'] at hind_abd ⊢
        intro s g hsum r hr
        have hπsum : ∑ t ∈ s, g t • (![b - a, d_pt - a] : Fin 2 → Fin k → ℝ) t = 0 := by
          have := congrArg π hsum
          rw [map_sum, map_zero] at this
          convert this using 2 with t _
          rw [map_smul]; fin_cases t
          · simp [map_sub, hπva, hπvb]
          · simp [map_sub, hπva, hπvd]
        exact hind_abd s g hπsum r hr
      have hvab : va ≠ vb := fun h => hhab (by rw [← hπva, ← hπvb, h])
      have hvad : va ≠ vd := fun h => hhad (by rw [← hπva, ← hπvd, h])
      have hvbd : vb ≠ vd := fun h => hhbd (by rw [← hπvb, ← hπvd, h])
      apply hnotri T'
      refine ⟨⟨hT'expK, ⟨va, hvaH, (hψ_vert va hva_Hext).2.mpr (by simp)⟩, ?_⟩, ?_⟩
      · rw [← hT'poly.convexHull_extremePoints, hT'ext_eq]
        exact affineDim_convexHull_triple hv_ind
      · rw [hT'ext_eq]
        rw [Set.ncard_insert_of_notMem (by simp [hvab, hvad]),
          Set.ncard_insert_of_notMem (by simp [hvbd]), Set.ncard_singleton]
    have hind1 : LinearIndependent ℝ ![q10 - q00, q01 - q00] := by
      rw [linearIndependent_iff']
      intro s g hsum r hr
      have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hsum' : (if (0 : Fin 2) ∈ s then g 0 else 0) • (q10 - q00) +
          (if (1 : Fin 2) ∈ s then g 1 else 0) • (q01 - q00) = 0 := by
        have := Finset.sum_subset (Finset.subset_univ s) (f := fun t : Fin 2 =>
          (if t ∈ s then g t else 0) • (![q10 - q00, q01 - q00] : Fin 2 → Fin k → ℝ) t)
          (by intro t _ ht; simp [ht])
        have hEq : ∑ t ∈ s, (if t ∈ s then g t else 0) • (![q10 - q00, q01 - q00] : Fin 2 → Fin k → ℝ) t =
            ∑ t ∈ s, g t • (![q10 - q00, q01 - q00] : Fin 2 → Fin k → ℝ) t :=
          Finset.sum_congr rfl fun t ht => by simp [ht]
        rw [hEq, hsum] at this; rw [h01, Finset.sum_pair (by decide)] at this; exact this.symm
      have hi_eval := congrFun hsum' i
      have hj_eval := congrFun hsum' j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        q10, q01, Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
        hqi, hqj, sub_zero, sub_self, mul_one, mul_zero, add_zero, zero_add] at hi_eval hj_eval
      fin_cases r
      · have hr' : (0 : Fin 2) ∈ s := hr; simp only [hr', ↓reduceIte] at hi_eval; exact hi_eval
      · have hr' : (1 : Fin 2) ∈ s := hr; simp only [hr', ↓reduceIte] at hj_eval; exact hj_eval
    have hind2 : LinearIndependent ℝ ![q00 - q10, q11 - q10] := by
      rw [linearIndependent_iff']
      intro s g hsum r hr
      have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hsum' : (if (0 : Fin 2) ∈ s then g 0 else 0) • (q00 - q10) +
          (if (1 : Fin 2) ∈ s then g 1 else 0) • (q11 - q10) = 0 := by
        have := Finset.sum_subset (Finset.subset_univ s) (f := fun t : Fin 2 =>
          (if t ∈ s then g t else 0) • (![q00 - q10, q11 - q10] : Fin 2 → Fin k → ℝ) t)
          (by intro t _ ht; simp [ht])
        have hEq : ∑ t ∈ s, (if t ∈ s then g t else 0) • (![q00 - q10, q11 - q10] : Fin 2 → Fin k → ℝ) t =
            ∑ t ∈ s, g t • (![q00 - q10, q11 - q10] : Fin 2 → Fin k → ℝ) t :=
          Finset.sum_congr rfl fun t ht => by simp [ht]
        rw [hEq, hsum] at this; rw [h01, Finset.sum_pair (by decide)] at this; exact this.symm
      have hi_eval := congrFun hsum' i
      have hj_eval := congrFun hsum' j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        q10, q11, Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
        hqi, hqj, zero_sub, sub_zero, sub_self, mul_neg, mul_one, mul_zero, add_zero, zero_add] at hi_eval hj_eval
      fin_cases r
      · have hr' : (0 : Fin 2) ∈ s := hr; simp only [hr', ↓reduceIte] at hi_eval
        change g 0 = 0; linarith
      · have hr' : (1 : Fin 2) ∈ s := hr; simp only [hr', ↓reduceIte] at hj_eval; exact hj_eval
    have hq11_eq : q11 = q10 + q01 - q00 := by
      ext r; by_cases hrj : r = j
      · subst hrj; simp [q11, q10, q01, hij.symm, hqj]
      · by_cases hri : r = i
        · subst hri; simp [q11, q10, q01, hrj, hqi]
        · simp [q11, q10, q01, hrj, hri]
    have hq01_eq : q01 = q00 + q11 - q10 := by rw [hq11_eq]; abel
    have hle1 := hno_tri_quad q00 q10 q01 q11 hq00 hq10 hq01 hq11 rfl hq11_eq hind1
    have hle2 := hno_tri_quad q10 q00 q11 q01 hq10 hq00 hq11 hq01
      (by ext x; simp; tauto) hq01_eq hind2
    linarith
  -- Extend parallelogram identity to arbitrary l by tiny generic perturbation
  have hpara : ∀ (q00 : Fin k → ℝ) (i j : Fin k), i ≠ j →
      q00 ∈ (unitCube k).extremePoints ℝ → q00 i = 0 → q00 j = 0 →
      let q10 := Function.update q00 i 1
      let q01 := Function.update q00 j 1
      let q11 := Function.update (Function.update q00 i 1) j 1
      M l q00 + M l q11 = M l q10 + M l q01 := by
    intro q00 i j hij hq00 hqi hqj q10 q01 q11
    let V := hPoly.extremePoints_finite.toFinset
    let S_diff : Finset (Fin d → ℝ) :=
      ((V ×ˢ V).filter fun p => p.1 ≠ p.2).image fun p => p.1 - p.2
    obtain ⟨l₀, hl₀⟩ := exists_linear_avoiding_nonzero S_diff fun z hz => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hab).2
    -- For sufficiently small t > 0, l + t • l₀ is generic on V!
    let B : ℝ := 1 + ∑ p ∈ ((V ×ˢ V).filter fun p => p.1 ≠ p.2),
      if l (p.1 - p.2) = 0 then 0 else |l₀ (p.1 - p.2)| / |l (p.1 - p.2)|
    have hBpos : 0 < B := by
      have hnn : 0 ≤ ∑ p ∈ ((V ×ˢ V).filter fun p => p.1 ≠ p.2),
          if l (p.1 - p.2) = 0 then 0 else |l₀ (p.1 - p.2)| / |l (p.1 - p.2)| :=
        Finset.sum_nonneg fun p _ => by split_ifs; exact le_rfl; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hgen_small : ∀ t : ℝ, 0 < t → t < B⁻¹ →
        ∀ q ∈ (unitCube k).extremePoints ℝ, ∀ v₁ ∈ Vq q, ∀ v₂ ∈ Vq q, v₁ ≠ v₂ →
          (l + t • l₀) v₁ ≠ (l + t • l₀) v₂ := by
      intro t htpos htlt q _ v₁ hv₁ v₂ hv₂ hne heq
      have hsub0 : (l + t • l₀) (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hsub0
      have hp_mem : (v₁, v₂) ∈ ((V ×ˢ V).filter fun p => p.1 ≠ p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hv₁).1, (Finset.mem_filter.mp hv₂).1⟩, hne⟩
      have hl₀_ne : l₀ (v₁ - v₂) ≠ 0 := hl₀ (v₁ - v₂) (Finset.mem_image.mpr ⟨(v₁, v₂), hp_mem, rfl⟩)
      by_cases hl0 : l (v₁ - v₂) = 0
      · rw [hl0, zero_add] at hsub0
        exact mul_ne_zero htpos.ne' hl₀_ne hsub0
      · have hle : (if l (v₁ - v₂) = 0 then 0 else |l₀ (v₁ - v₂)| / |l (v₁ - v₂)|) ≤
            ∑ p ∈ ((V ×ˢ V).filter fun p => p.1 ≠ p.2),
              if l (p.1 - p.2) = 0 then 0 else |l₀ (p.1 - p.2)| / |l (p.1 - p.2)| :=
          Finset.single_le_sum (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
            if l (p.1 - p.2) = 0 then 0 else |l₀ (p.1 - p.2)| / |l (p.1 - p.2)|)
            (fun p _ => by split_ifs; exact le_rfl; exact div_nonneg (abs_nonneg _) (abs_nonneg _)) hp_mem
        rw [ite_eq_right hl0] at hle
        have hltB : |l₀ (v₁ - v₂)| / |l (v₁ - v₂)| < B := by linarith
        have hmul : |l₀ (v₁ - v₂)| < B * |l (v₁ - v₂)| := (div_lt_iff₀ (abs_pos.mpr hl0)).mp hltB
        have htmul : t * |l₀ (v₁ - v₂)| < |l (v₁ - v₂)| := by
          calc t * |l₀ (v₁ - v₂)| ≤ B⁻¹ * |l₀ (v₁ - v₂)| :=
                mul_le_mul_of_nonneg_right htlt.le (abs_nonneg _)
            _ < B⁻¹ * (B * |l (v₁ - v₂)|) := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hBpos)
            _ = |l (v₁ - v₂)| := by rw [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
        have h1 : l (v₁ - v₂) = -(t * l₀ (v₁ - v₂)) := eq_neg_of_add_eq_zero_left hsub0
        have h2 : |l (v₁ - v₂)| = t * |l₀ (v₁ - v₂)| := by
          rw [h1, abs_neg, abs_mul, abs_of_pos htpos]
        linarith
    let C : ℝ := 1 + ∑ v ∈ V, |l₀ v|
    have hCpos : 0 < C := by
      have : 0 ≤ ∑ v ∈ V, |l₀ v| := Finset.sum_nonneg fun v _ => abs_nonneg _
      linarith
    have hM_approx : ∀ (t : ℝ), 0 < t → ∀ q ∈ (unitCube k).extremePoints ℝ,
        |M (l + t • l₀) q - M l q| ≤ t * C := by
      intro t ht q hq
      have hbound_v : ∀ v ∈ K.extremePoints ℝ, |l₀ v| ≤ C := fun v hv => by
        have hle : |l₀ v| ≤ ∑ u ∈ V, |l₀ u| :=
          Finset.single_le_sum (f := fun u => |l₀ u|) (fun u _ => abs_nonneg _)
            (hPoly.extremePoints_finite.mem_toFinset.mpr hv)
        linarith
      obtain ⟨v₁, hv₁, hπ₁, hval₁⟩ := (hM_att (l + t • l₀) q hq).2
      obtain ⟨v₂, hv₂, hπ₂, hval₂⟩ := (hM_att l q hq).2
      have h1 : M (l + t • l₀) q ≤ M l q + t * C := by
        have hle := (hM_att l q hq).1 v₁ hv₁ hπ₁
        have hb := hbound_v v₁ hv₁
        have := le_abs_self (l₀ v₁)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hval₁
        nlinarith
      have h2 : M l q ≤ M (l + t • l₀) q + t * C := by
        have hle := (hM_att (l + t • l₀) q hq).1 v₂ hv₂ hπ₂
        have hb := hbound_v v₂ hv₂
        have := neg_abs_le (l₀ v₂)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hle
        nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hq_bin : ∀ q ∈ (unitCube k).extremePoints ℝ, ∀ r, q r = 0 ∨ q r = 1 := by
      intro q hq r; rw [unitCube_extremePoints_eq] at hq; obtain ⟨b, rfl⟩ := hq
      by_cases hb : b r <;> simp [hb]
    have hq10 : q10 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
      by_cases hr : r = i
      · right; simp [q10, hr]
      · simp [q10, hr]; exact hq_bin q00 hq00 r
    have hq01 : q01 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
      by_cases hr : r = j
      · right; simp [q01, hr]
      · simp [q01, hr]; exact hq_bin q00 hq00 r
    have hq11 : q11 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
      by_cases hrj : r = j
      · right; simp [q11, hrj]
      · by_cases hri : r = i
        · subst hri; right; simp [q11, Function.update_of_ne hrj]
        · simp [q11, hrj, hri]; exact hq_bin q00 hq00 r
    by_contra hne
    let err : ℝ := |(M l q00 + M l q11) - (M l q10 + M l q01)|
    have herr_pos : 0 < err := abs_pos.mpr (sub_ne_zero.mpr hne)
    let t : ℝ := min ((2 * B)⁻¹) (err / (8 * C))
    have htpos : 0 < t := lt_min (inv_pos.mpr (by positivity)) (div_pos herr_pos (by positivity))
    have htB : t < B⁻¹ := lt_of_le_of_lt (min_le_left _ _)
      (inv_strictAnti₀ hBpos (by linarith))
    have heq_t := hpara_generic (l + t • l₀) (hgen_small t htpos htB) q00 i j hij hq00 hqi hqj
    have ha00 := abs_le.mp (hM_approx t htpos q00 hq00)
    have ha11 := abs_le.mp (hM_approx t htpos q11 hq11)
    have ha10 := abs_le.mp (hM_approx t htpos q10 hq10)
    have ha01 := abs_le.mp (hM_approx t htpos q01 hq01)
    have htC : 4 * (t * C) ≤ err / 2 := by
      have h1 : t ≤ err / (8 * C) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hCpos.le
      have h3 : err / (8 * C) * C = err / 8 := by field_simp [hCpos.ne']
      linarith
    have habs_le : err ≤ 4 * (t * C) := by
      dsimp [err]; rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    linarith
  -- Construct explicit affine function s matching M l at every corner of unitCube k!
  let q0 : Fin k → ℝ := 0
  let e_vec : Fin k → (Fin k → ℝ) := fun i => Pi.single i 1
  let L_s : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i : Fin k, (M l (e_vec i) - M l q0) • LinearMap.proj i
  let s : (Fin k → ℝ) →ᵃ[ℝ] ℝ := L_s.toAffineMap + AffineMap.const ℝ _ (M l q0)
  have hs_eval : ∀ x : Fin k → ℝ, s x = M l q0 + ∑ i : Fin k, (M l (e_vec i) - M l q0) * x i := by
    intro x
    change L_s x + M l q0 = _
    simp only [L_s, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    ring
  have hs_corner : ∀ q ∈ (unitCube k).extremePoints ℝ, s q = M l q := by
    have hwt : ∀ n : ℕ, ∀ q ∈ (unitCube k).extremePoints ℝ,
        (Finset.univ.filter fun i : Fin k => q i = 1).card = n → s q = M l q := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro q hq hcard
        have hq_bin : ∀ r, q r = 0 ∨ q r = 1 := by
          intro r; rw [unitCube_extremePoints_eq] at hq; obtain ⟨b, rfl⟩ := hq
          by_cases hb : b r <;> simp [hb]
        by_cases hn0 : n = 0
        · have hq_eq : q = q0 := by
            ext r; rcases hq_bin r with h0 | h1
            · exact h0
            · exfalso
              have hm : r ∈ Finset.univ.filter (fun i : Fin k => q i = 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩
              have hpos : 0 < (Finset.univ.filter fun i : Fin k => q i = 1).card :=
                Finset.card_pos.mpr ⟨r, hm⟩
              omega
          rw [hq_eq, hs_eval]; simp [q0]
        · by_cases hn1 : n = 1
          · obtain ⟨i, hi_set⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
            have hq_eq : q = e_vec i := by
              ext r; by_cases hr : r = i
              · subst hr
                have hm : r ∈ Finset.univ.filter (fun t : Fin k => q t = 1) := by rw [hi_set]; simp
                simp [e_vec, (Finset.mem_filter.mp hm).2]
              · have hnm : r ∉ Finset.univ.filter (fun t : Fin k => q t = 1) := by rw [hi_set]; simp [hr]
                rcases hq_bin r with h0 | h1
                · simp [e_vec, hr, h0]
                · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩) hnm
            rw [hq_eq, hs_eval]
            rw [Finset.sum_eq_single i]
            · simp [e_vec]
            · intro j _ hji; simp [e_vec, hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          · have hge2 : 1 < (Finset.univ.filter fun i : Fin k => q i = 1).card := by omega
            obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hge2
            have hqi : q i = 1 := (Finset.mem_filter.mp hi).2
            have hqj : q j = 1 := (Finset.mem_filter.mp hj).2
            let q00 := Function.update (Function.update q i 0) j 0
            let q10 := Function.update q00 i 1
            let q01 := Function.update q00 j 1
            let q11 := Function.update (Function.update q00 i 1) j 1
            have hq11_eq : q11 = q := by
              ext r; by_cases hrj : r = j
              · subst hrj; simp [q11, hqj]
              · by_cases hri : r = i
                · subst hri; simp [q11, hrj, hqi]
                · simp [q11, q00, hrj, hri]
            have hq00_ext : q00 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
              by_cases hrj : r = j; · left; simp [q00, hrj]
              by_cases hri : r = i; · subst hri; left; simp [q00, Function.update_of_ne hrj]
              simp [q00, hrj, hri]; exact hq_bin r
            have hq10_ext : q10 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
              by_cases hri : r = i; · right; simp [q10, hri]
              by_cases hrj : r = j; · subst hrj; left; simp [q10, q00, Function.update_of_ne hri]
              simp [q10, q00, hri, hrj]; exact hq_bin r
            have hq01_ext : q01 ∈ (unitCube k).extremePoints ℝ := cube_corner_of_binary fun r => by
              by_cases hrj : r = j; · right; simp [q01, hrj]
              by_cases hri : r = i; · subst hri; left; simp [q01, q00, Function.update_of_ne hrj]
              simp [q01, q00, hrj, hri]; exact hq_bin r
            have hS00 : (Finset.univ.filter fun r : Fin k => q00 r = 1) =
                ((Finset.univ.filter fun r : Fin k => q r = 1).erase i).erase j := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, q00]
              by_cases hrj : r = j
              · subst hrj; simp
              · by_cases hri : r = i
                · subst hri; simp [hrj]
                · simp [hrj, hri]
            have hS10 : (Finset.univ.filter fun r : Fin k => q10 r = 1) =
                (Finset.univ.filter fun r : Fin k => q r = 1).erase j := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, q10, q00]
              by_cases hrj : r = j
              · subst hrj; simp [hij.symm]
              · by_cases hri : r = i
                · subst hri; simp [hrj, hqi]
                · simp [hrj, hri]
            have hS01 : (Finset.univ.filter fun r : Fin k => q01 r = 1) =
                (Finset.univ.filter fun r : Fin k => q r = 1).erase i := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, q01, q00]
              by_cases hri : r = i
              · subst hri; simp [hij]
              · by_cases hrj : r = j
                · subst hrj; simp [hri, hqj]
                · simp [hri, hrj]
            have hc10 : (Finset.univ.filter fun r : Fin k => q10 r = 1).card = n - 1 := by
              rw [hS10, Finset.card_erase_of_mem hj, hcard]
            have hc01 : (Finset.univ.filter fun r : Fin k => q01 r = 1).card = n - 1 := by
              rw [hS01, Finset.card_erase_of_mem hi, hcard]
            have hc00 : (Finset.univ.filter fun r : Fin k => q00 r = 1).card = n - 2 := by
              rw [hS00, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
                Finset.card_erase_of_mem hi, hcard]; omega
            have hs00 := ih (n - 2) (by omega) q00 hq00_ext hc00
            have hs10 := ih (n - 1) (by omega) q10 hq10_ext hc10
            have hs01 := ih (n - 1) (by omega) q01 hq01_ext hc01
            have hpara_q := hpara q00 i j hij hq00_ext (by simp [q00, hij]) (by simp [q00])
            change M l q00 + M l q11 = M l q10 + M l q01 at hpara_q
            rw [hq11_eq] at hpara_q
            have hs_para : s q00 + s q = s q10 + s q01 := by
              have hmid1 := affine_mix s q00 q (1 / 2) (1 / 2) (by norm_num)
              have hmid2 := affine_mix s q10 q01 (1 / 2) (1 / 2) (by norm_num)
              have heq_pt : (1 / 2 : ℝ) • q00 + (1 / 2 : ℝ) • q =
                  (1 / 2 : ℝ) • q10 + (1 / 2 : ℝ) • q01 := by
                ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                by_cases hrj : r = j
                · subst hrj; simp [q00, q10, q01, hij.symm, hqj]
                · by_cases hri : r = i
                  · subst hri; simp [q00, q10, q01, hrj, hqi]
                  · simp [q00, q10, q01, hrj, hri]
              rw [heq_pt] at hmid1; simp only [smul_eq_mul] at hmid1 hmid2; linarith
            linarith
    intro q hq
    exact hwt _ q hq rfl
  refine ⟨s, ?_, ?_⟩
  · intro v hv
    rw [hs_corner (π v) (hbin v hv)]
    exact (hM_att l (π v) (hbin v hv)).1 v hv rfl
  · intro q hq
    obtain ⟨v, hv, hπv, hval⟩ := (hM_att l q hq).2
    exact ⟨v, hv.1, hπv, hval.trans (hs_corner q hq).symm⟩

private lemma binary_support {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hbin : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ) :
    π '' K = unitCube k ∧
    ∀ lam : (LinearMap.ker π) →ₗ[ℝ] ℝ,
      ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
        ∀ q ∈ unitCube k, IsGreatest (lam '' fiberInKer K π σ q) (s q) := by
  have hsub : π '' K ⊆ unitCube k := by
    have hv : K.extremePoints ℝ ⊆ π ⁻¹' unitCube k :=
      fun v hv => (hbin v hv).1
    have hh := convexHull_min hv
      (convex_affine_preimage_aux (unitCube_isConvexBody k).convex π.toAffineMap)
    rw [hPoly.convexHull_extremePoints] at hh
    rintro _ ⟨v, hv, rfl⟩
    exact hh hv
  have hcover : unitCube k ⊆ π '' K := by
    obtain ⟨s, _, hs⟩ :=
      binary_upper_face hk hkd hPoly hBody hnotri π σ hπσ hbin 0
    have hv : (unitCube k).extremePoints ℝ ⊆ π '' K := by
      intro q hq
      obtain ⟨x, hx, he, _⟩ := hs q hq
      exact ⟨x, hx, he⟩
    have hh := convexHull_min hv
      (convex_affine_image_aux hPoly.convex π.toAffineMap)
    rw [(unitCube_isPolytope k).convexHull_extremePoints] at hh
    exact hh
  refine ⟨Set.Subset.antisymm hsub hcover, ?_⟩
  intro lam
  let l := lam.comp (residual π σ hπσ)
  obtain ⟨s, hmaj, hcontact⟩ :=
    binary_upper_face hk hkd hPoly hBody hnotri π σ hπσ hbin l
  have hle : ∀ x ∈ K, l x ≤ s (π x) := by
    have hc : Convex ℝ {x | l x ≤ s (π x)} := by
      intro x hx y hy a b ha hb hab
      change l (a • x + b • y) ≤ s (π (a • x + b • y))
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        affine_mix s _ _ a b hab]
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    have hv : K.extremePoints ℝ ⊆ {x | l x ≤ s (π x)} := hmaj
    have hh := convexHull_min hv hc
    rw [hPoly.convexHull_extremePoints] at hh
    exact fun x hx => hh hx
  have hatt : ∀ q ∈ unitCube k, ∃ x ∈ K, π x = q ∧ l x = s q := by
    apply cube_hull_property _ hcontact
    rintro q ⟨x, hx, hxq, hxv⟩ p ⟨y, hy, hyp, hyv⟩ a b ha hb hab
    refine ⟨_, hPoly.convex hx hy ha hb hab, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hxq, hyp]
    · rw [map_add, map_smul, map_smul, hxv, hyv, affine_mix s q p a b hab]
  refine ⟨s, ?_⟩
  intro q hq
  constructor
  · obtain ⟨x, hx, hxq, hxl⟩ := hatt q hq
    refine ⟨residual π σ hπσ x, ?_, hxl⟩
    rw [← hxq]
    exact residual_mem π σ hπσ hx
  · rintro _ ⟨u, hu, rfl⟩
    have hh := hle (σ q + u.1) hu
    have he : π (σ q + u.1) = q := by
      rw [map_add, right_inverse_apply π σ hπσ, show π u.1 = 0 from u.2,
        add_zero]
    change lam (residual π σ hπσ (σ q + u.1)) ≤ s (π (σ q + u.1)) at hh
    rwa [residual_mk, he] at hh

private lemma full_corner_span {d k : ℕ}
    {K : Set (Fin d → ℝ)} (hBody : IsConvexBody K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hQ : π '' K = unitCube k)
    (hsup : ∀ lam : (LinearMap.ker π) →ₗ[ℝ] ℝ,
      ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
        ∀ q ∈ unitCube k, IsGreatest (lam '' fiberInKer K π σ q) (s q))
    {q₀ : Fin k → ℝ}
    (hspan : ∀ q ∈ (unitCube k).extremePoints ℝ,
      vectorSpan ℝ (fiberInKer K π σ q) = vectorSpan ℝ (fiberInKer K π σ q₀)) :
    vectorSpan ℝ (fiberInKer K π σ q₀) = ⊤ := by
  apply top_unique
  intro u _
  by_contra hu
  obtain ⟨lam, hlam, hpos⟩ :=
    annihilator_separation (vectorSpan ℝ (fiberInKer K π σ q₀)) hu
  obtain ⟨s, hs⟩ := hsup lam
  obtain ⟨t, ht⟩ := hsup (-lam)
  have hext : ∀ q ∈ (unitCube k).extremePoints ℝ, s q + t q = 0 := by
    intro q hq
    obtain ⟨x, hx, hxv⟩ := (hs q hq.1).1
    obtain ⟨y, hy, hyv⟩ := (ht q hq.1).1
    have hm : x - y ∈ vectorSpan ℝ (fiberInKer K π σ q₀) := by
      rw [← hspan q hq]
      exact vsub_mem_vectorSpan ℝ hx hy
    have hh := hlam (x - y) hm
    rw [map_sub] at hh
    change -lam y = t q at hyv
    linarith
  have he : ∀ q ∈ unitCube k, s q + t q = 0 := by
    apply cube_hull_property _ hext
    intro x hx y hy a b ha hb hab
    change s x + t x = 0 at hx
    change s y + t y = 0 at hy
    change s (a • x + b • y) + t (a • x + b • y) = 0
    rw [affine_mix s x y a b hab, affine_mix t x y a b hab]
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun z : ℝ => a * z) hx,
      congrArg (fun z : ℝ => b * z) hy]
  have hval : ∀ q ∈ unitCube k, ∀ x ∈ fiberInKer K π σ q, lam x = s q := by
    intro q hq x hx
    have h₁ := (hs q hq).2 (show lam x ∈ lam '' fiberInKer K π σ q from
      ⟨x, hx, rfl⟩)
    have h₂ := (ht q hq).2
      (show (-lam) x ∈ (-lam) '' fiberInKer K π σ q from ⟨x, hx, rfl⟩)
    change -lam x ≤ t q at h₂
    linarith [he q hq]
  obtain ⟨x, hx⟩ := hBody.interior_nonempty
  obtain ⟨a, ha, hax⟩ := interior_step hx u.1
  have hq : π x ∈ unitCube k := by
    rw [← hQ]
    exact ⟨x, interior_subset hx, rfl⟩
  let v := residual π σ hπσ x
  have hv : v ∈ fiberInKer K π σ (π x) :=
    residual_mem π σ hπσ (interior_subset hx)
  have hva : v + a • u ∈ fiberInKer K π σ (π x) := by
    change σ (π x) + (v.1 + a • u.1) ∈ K
    rw [← add_assoc]
    have hr : σ (π x) + v.1 = x := residual_reconstruct π σ hπσ x
    rwa [hr]
  have h₁ := hval (π x) hq v hv
  have h₂ := hval (π x) hq (v + a • u) hva
  rw [map_add, map_smul, smul_eq_mul] at h₂
  linarith [mul_pos ha hpos]

private lemma binary_corner_bodies {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hQ : π '' K = unitCube k)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ)
    (hsup : ∀ lam : (LinearMap.ker π) →ₗ[ℝ] ℝ,
      ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
        ∀ q ∈ unitCube k, IsGreatest (lam '' fiberInKer K π σ q) (s q)) :
    ∀ q ∈ (unitCube k).extremePoints ℝ,
      affineDim (fiberInKer K π σ q) = d - k ∧
      IsConvexBody (fiberInKer K π σ q) := by
  have hvp' : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ := by
    rw [hQ]
    exact hvp
  have hf := lemma_5_2_normal_fan hk hkd hPoly hBody hnotri π σ hπσ hvp'
  intro q hq
  have hq' : q ∈ (π '' K).extremePoints ℝ := by rwa [hQ]
  have hspan : ∀ p ∈ (unitCube k).extremePoints ℝ,
      vectorSpan ℝ (fiberInKer K π σ p) = vectorSpan ℝ (fiberInKer K π σ q) := by
    intro p hp
    have hp' : p ∈ (π '' K).extremePoints ℝ := by rwa [hQ]
    exact (hf.2.2.2.1 p hp' q hq').2.2
  have htop := full_corner_span hBody π σ hπσ hQ hsup hspan
  have hd : affineDim (fiberInKer K π σ q) = d - k := by
    unfold affineDim
    rw [htop]
    simpa using ker_dimension π (surj_of_split π σ hπσ)
  exact ⟨hd, (hf.2.2.2.2 q hq' hd).1⟩

end BinarySupport

section BoxConstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affine_equiv_of_formula {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (L : E →ₗ[ℝ] F)
    (hf : ∀ x y, f (x + y) = L x + f y)
    (hbij : Function.Bijective f) :
    ∃ e : E ≃ᵃ[ℝ] F, ∀ x, e x = f x := by
  have hL : Function.Bijective L := by
    constructor
    · intro x y he
      apply hbij.1
      have hx := hf x 0
      have hy := hf y 0
      rw [add_zero] at hx hy
      rw [hx, hy, he]
    · intro y
      obtain ⟨x, hx⟩ := hbij.2 (y + f 0)
      refine ⟨x, ?_⟩
      have hh := hf x 0
      rw [add_zero, hx] at hh
      exact (add_right_cancel hh).symm
  let e : E ≃ᵃ[ℝ] F :=
    { toEquiv := Equiv.ofBijective f hbij
      linear := LinearEquiv.ofBijective L hL
      map_vadd' := by
        intro x y
        exact hf y x }
  exact ⟨e, fun _ => rfl⟩

private lemma rank_one_parallelotope [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 1)
    {A : Set E} (hA : IsConvexBody A) : IsParallelotope A := by
  let e : E ≃ₗ[ℝ] (Fin 1 → ℝ) := by
    apply LinearEquiv.ofFinrankEq
    simp [hd]
  have hB := hA.affineEquiv e.toAffineEquiv
  obtain ⟨a, ha, b, hb, hab, hI⟩ := interval_one hB
  let c := b 0 - a 0
  have hc : 0 < c := sub_pos.mpr hab
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => c • x + a
  let L : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := c • LinearMap.id
  have hf : ∀ x y, f (x + y) = L x + f y := by
    intro x y
    change c • (x + y) + a = c • x + (c • y + a)
    rw [smul_add, add_assoc]
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have hxy : c • x = c • y := add_right_cancel h
      have hi := congrArg (fun z : Fin 1 → ℝ => c⁻¹ • z) hxy
      simpa [inv_smul_smul₀ hc.ne'] using hi
    · intro y
      refine ⟨c⁻¹ • (y - a), ?_⟩
      change c • c⁻¹ • (y - a) + a = y
      rw [smul_inv_smul₀ hc.ne', sub_add_cancel]
  obtain ⟨g, hg⟩ := affine_equiv_of_formula f L hf hbij
  have hpar : IsParallelotope (e.toAffineEquiv '' A) := by
    unfold IsParallelotope
    have hr : Module.finrank ℝ (Fin 1 → ℝ) = 1 := by simp
    rw [hr]
    refine ⟨g, ?_⟩
    rw [hI]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hg]
      change a 0 ≤ c * y 0 + a 0 ∧ c * y 0 + a 0 ≤ b 0
      have h₁ := mul_nonneg hc.le (hy 0).1
      have h₂ := mul_le_mul_of_nonneg_left (hy 0).2 hc.le
      dsimp [c] at *
      constructor <;> linarith
    · rintro ⟨hx, hx'⟩
      let y := c⁻¹ • (x - a)
      refine ⟨y, ?_, ?_⟩
      · intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        change c⁻¹ * (x 0 - a 0) ∈ Set.Icc (0 : ℝ) 1
        rw [← div_eq_inv_mul]
        exact ⟨div_nonneg (sub_nonneg.mpr hx) hc.le,
          (div_le_iff₀ hc).mpr (by dsimp [c]; linarith)⟩
      · rw [hg]
        change c • c⁻¹ • (x - a) + a = x
        rw [smul_inv_smul₀ hc.ne', sub_add_cancel]
  exact (isParallelotope_affineEquiv_iff e.toAffineEquiv).mp hpar

private lemma split_shear_equiv {d k r : ℕ}
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (B : (Fin r → ℝ) ≃ₗ[ℝ] LinearMap.ker π)
    (a : (Fin k → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    ∃ Φ : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ),
      ∀ q x, Φ (q, x) = σ q + (B (a q + x)).1 := by
  let f : ((Fin k → ℝ) × (Fin r → ℝ)) → (Fin d → ℝ) :=
    fun p => σ p.1 + (B (a p.1 + p.2)).1
  let L : ((Fin k → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun p => σ p.1 + (B (a.linear p.1 + p.2)).1
      map_add' := by
        intro p z
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          map_add, Submodule.coe_add, Submodule.coe_smul, smul_add] }
  have hf : ∀ x y, f (x + y) = L x + f y := by
    intro x y
    change σ (x.1 + y.1) + (B (a (x.1 + y.1) + (x.2 + y.2))).1 =
      (σ x.1 + (B (a.linear x.1 + x.2)).1) + (σ y.1 + (B (a y.1 + y.2)).1)
    have ha : a (x.1 + y.1) = a.linear x.1 + a y.1 := by
      have := a.map_vadd y.1 x.1
      simpa [vadd_eq_add] using this
    rw [ha]
    simp only [map_add, Submodule.coe_add]
    abel
  let g : (Fin d → ℝ) → ((Fin k → ℝ) × (Fin r → ℝ)) :=
    fun x => (π x, B.symm (residual π σ hπσ x) - a (π x))
  have hgf : Function.LeftInverse g f := by
    rintro ⟨q, x⟩
    have hq : π (σ q + (B (a q + x)).1) = q := by
      rw [map_add, right_inverse_apply π σ hπσ,
        show π (B (a q + x)).1 = 0 from (B (a q + x)).2, add_zero]
    change (π (σ q + (B (a q + x)).1),
      B.symm (residual π σ hπσ (σ q + (B (a q + x)).1)) -
        a (π (σ q + (B (a q + x)).1))) = (q, x)
    rw [hq, residual_mk, B.symm_apply_apply]
    congr 1
    abel
  have hfg : Function.RightInverse g f := by
    intro x
    change σ (π x) + (B (a (π x) +
      (B.symm (residual π σ hπσ x) - a (π x)))).1 = x
    rw [add_sub_cancel, B.apply_symm_apply]
    exact residual_reconstruct π σ hπσ x
  obtain ⟨Φ, hΦ⟩ := affine_equiv_of_formula f L hf ⟨hgf.injective, hfg.surjective⟩
  exact ⟨Φ, fun q x => hΦ (q, x)⟩

private lemma box_from_fan_and_support {d k r : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hQ : π '' K = unitCube k)
    (hsup : ∀ lam : (LinearMap.ker π) →ₗ[ℝ] ℝ,
      ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
        ∀ q ∈ unitCube k, IsGreatest (lam '' fiberInKer K π σ q) (s q))
    (e : (Fin r → ℝ) ≃ᵃ[ℝ] LinearMap.ker π)
    (hfan : ∀ q ∈ (unitCube k).extremePoints ℝ,
      normalFan (fiberInKer K π σ q) = normalFan (e '' unitCube r)) :
    ∃ (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
      (Φ : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ)),
      (∀ i, ∀ q ∈ unitCube k, 0 < f i q) ∧
      Φ '' affineWidthBox (unitCube k) f = K := by
  let B := e.linear
  let L : Fin r → (LinearMap.ker π →ₗ[ℝ] ℝ) :=
    fun i => (LinearMap.proj i).comp B.symm.toLinearMap
  have hL : ∀ i u, L i u = B.symm u i := fun _ _ => rfl
  have hc : ∀ x i, L i (e x) = x i + L i (e 0) := by
    intro x i
    have he : e x = B x + e 0 := by
      have h := e.map_vadd (0 : Fin r → ℝ) x
      simpa [B, vadd_eq_add] using h
    rw [he, map_add, hL, B.symm_apply_apply]
  choose hi hhi using fun i => hsup (L i)
  choose neg hneg using fun i => hsup (-L i)
  let lo : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun i => -neg i
  let f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun i => hi i - lo i
  let a : (Fin k → ℝ) →ᵃ[ℝ] (Fin r → ℝ) := AffineMap.pi lo
  have hbounds : ∀ q ∈ unitCube k, ∀ u ∈ fiberInKer K π σ q,
      ∀ i, lo i q ≤ L i u ∧ L i u ≤ hi i q := by
    intro q hq u hu i
    have h₁ := (hhi i q hq).2
      (show L i u ∈ L i '' fiberInKer K π σ q from ⟨u, hu, rfl⟩)
    have h₂ := (hneg i q hq).2
      (show (-L i) u ∈ (-L i) '' fiberInKer K π σ q from ⟨u, hu, rfl⟩)
    change -L i u ≤ neg i q at h₂
    change -neg i q ≤ L i u ∧ L i u ≤ hi i q
    exact ⟨by linarith, h₁⟩
  have hstrict : ∀ i, ∀ q ∈ (unitCube k).extremePoints ℝ,
      lo i q < hi i q := by
    intro i q hq
    obtain ⟨u, hu, huval⟩ := (hhi i q hq.1).1
    have hle := (hbounds q hq.1 u hu i).1
    by_contra hn
    have heq : hi i q = lo i q := by linarith
    have hmax : L i ∈ normalCone (fiberInKer K π σ q) u := by
      intro y hy
      exact (hbounds q hq.1 y hy i).2.trans_eq huval.symm
    have hmin : -L i ∈ normalCone (fiberInKer K π σ q) u := by
      intro y hy
      change -L i y ≤ -L i u
      linarith [(hbounds q hq.1 y hy i).1]
    have hm : normalCone (fiberInKer K π σ q) u ∈ normalFan (e '' unitCube r) := by
      rw [← hfan q hq]
      exact ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hev⟩ := hm
    dsimp only at hev
    have hvmax : L i ∈ normalCone (e '' unitCube r) v := by rwa [hev]
    have hvmin : -L i ∈ normalCone (e '' unitCube r) v := by rwa [hev]
    have hzero : (0 : Fin r → ℝ) ∈ unitCube r := by
      intro j
      simp
    have hone : (fun _ : Fin r => (1 : ℝ)) ∈ unitCube r := by
      intro j
      simp
    have h₁ := hvmax _ ⟨_, hone, rfl⟩
    have h₂ := hvmin _ ⟨_, hzero, rfl⟩
    change -L i (e 0) ≤ -L i v at h₂
    rw [hc] at h₁
    linarith
  have hf : ∀ i, ∀ q ∈ unitCube k, 0 < f i q := by
    intro i
    apply affine_positive_on_cube
    intro q hq
    exact sub_pos.mpr (hstrict i q hq)
  have hcorner : ∀ q ∈ (unitCube k).extremePoints ℝ,
      ∀ t ∈ (unitCube r).extremePoints ℝ,
      B (a q + fun i => t i * f i q) ∈ fiberInKer K π σ q := by
    intro q hq t ht
    have het : e t ∈ e '' unitCube r := ⟨t, ht.1, rfl⟩
    have hm : normalCone (e '' unitCube r) (e t) ∈ normalFan (fiberInKer K π σ q) := by
      rw [hfan q hq]
      exact ⟨e t, het, rfl⟩
    obtain ⟨u, hu, heu⟩ := hm
    dsimp only at heu
    have hcoords : B.symm u = a q + fun i => t i * f i q := by
      funext i
      have hbinary : t i = 0 ∨ t i = 1 := by
        rw [unitCube_extremePoints_eq] at ht
        obtain ⟨b, rfl⟩ := ht
        by_cases hb : b i <;> simp [hb]
      change L i u = lo i q + t i * (hi i q - lo i q)
      rcases hbinary with hzero | hone
      · have hmin : -L i ∈ normalCone (e '' unitCube r) (e t) := by
          rintro _ ⟨x, hx, rfl⟩
          change -L i (e x) ≤ -L i (e t)
          rw [hc x i, hc t i, hzero]
          linarith [(hx i).1]
        have hminu : -L i ∈ normalCone (fiberInKer K π σ q) u := by rwa [heu]
        obtain ⟨w, hw, hwv⟩ := (hneg i q hq.1).1
        have hh := hminu w hw
        change -L i w ≤ -L i u at hh
        change -L i w = neg i q at hwv
        rw [hzero, zero_mul, add_zero]
        have hl := (hbounds q hq.1 u hu i).1
        change -neg i q ≤ L i u at hl
        change L i u = -neg i q
        linarith
      · have hmax : L i ∈ normalCone (e '' unitCube r) (e t) := by
          rintro _ ⟨x, hx, rfl⟩
          rw [hc x i, hc t i, hone]
          linarith [(hx i).2]
        have hmaxu : L i ∈ normalCone (fiberInKer K π σ q) u := by rwa [heu]
        obtain ⟨w, hw, hwv⟩ := (hhi i q hq.1).1
        have hh := hmaxu w hw
        rw [hone, one_mul]
        linarith [(hbounds q hq.1 u hu i).2]
    rw [← hcoords, B.apply_symm_apply]
    exact hu
  obtain ⟨Φ, hΦ⟩ := split_shear_equiv π σ hπσ B a
  let G : (Fin k → ℝ) → (Fin r → ℝ) → ((Fin k → ℝ) × (Fin r → ℝ)) :=
    fun q t => (q, fun i => t i * f i q)
  have hmix : ∀ p z : (Fin k → ℝ) × (Fin r → ℝ),
      ∀ c d : ℝ, c + d = 1 →
        Φ (c • p + d • z) = c • Φ p + d • Φ z :=
    fun p z c d h => affine_mix Φ.toAffineMap p z c d h
  have hall : ∀ q ∈ unitCube k, ∀ t ∈ unitCube r, Φ (G q t) ∈ K := by
    have hvertex : ∀ q ∈ (unitCube k).extremePoints ℝ,
        ∀ t ∈ unitCube r, Φ (G q t) ∈ K := by
      intro q hq
      apply cube_hull_property
      · intro x hx y hy c d hc' hd' hcd
        change Φ (G q x) ∈ K at hx
        change Φ (G q y) ∈ K at hy
        change Φ (G q (c • x + d • y)) ∈ K
        have he : G q (c • x + d • y) = c • G q x + d • G q y := by
          apply Prod.ext
          · change q = c • q + d • q
            rw [← add_smul, hcd, one_smul]
          · funext i
            change (c * x i + d * y i) * f i q =
              c * (x i * f i q) + d * (y i * f i q)
            ring
        rw [he, hmix _ _ _ _ hcd]
        exact hK.convex hx hy hc' hd' hcd
      · intro t ht
        change Φ (q, fun i => t i * f i q) ∈ K
        rw [hΦ]
        exact hcorner q hq t ht
    intro q hq t ht
    have haux : ∀ p ∈ unitCube k, Φ (G p t) ∈ K := by
      apply cube_hull_property
      · intro x hx y hy c d hc' hd' hcd
        change Φ (G x t) ∈ K at hx
        change Φ (G y t) ∈ K at hy
        change Φ (G (c • x + d • y) t) ∈ K
        have he : G (c • x + d • y) t = c • G x t + d • G y t := by
          apply Prod.ext
          · rfl
          · funext i
            change t i * f i (c • x + d • y) =
              c * (t i * f i x) + d * (t i * f i y)
            rw [affine_mix (f i) x y c d hcd]
            simp only [smul_eq_mul]
            ring
        rw [he, hmix _ _ _ _ hcd]
        exact hK.convex hx hy hc' hd' hcd
      · exact fun p hp => hvertex p hp t ht
    exact haux q hq
  refine ⟨f, Φ, hf, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
    let t : Fin r → ℝ := fun i => x i / f i q
    have ht : t ∈ unitCube r := by
      intro i
      exact ⟨div_nonneg (hx i).1 (hf i q hq).le,
        (div_le_iff₀ (hf i q hq)).mpr (by simpa using (hx i).2)⟩
    have he : G q t = (q, x) := by
      apply Prod.ext
      · rfl
      · funext i
        exact div_mul_cancel₀ _ (hf i q hq).ne'
    have hh := hall q hq t ht
    rwa [he] at hh
  · intro y hy
    let q := π y
    let u := residual π σ hπσ y
    have hq : q ∈ unitCube k := by
      rw [← hQ]
      exact ⟨y, hy, rfl⟩
    have hu : u ∈ fiberInKer K π σ q := residual_mem π σ hπσ hy
    refine ⟨(q, B.symm u - a q), ⟨hq, ?_⟩, ?_⟩
    · intro i
      change 0 ≤ L i u - lo i q ∧ L i u - lo i q ≤ hi i q - lo i q
      exact ⟨sub_nonneg.mpr (hbounds q hq u hu i).1,
        sub_le_sub_left_or_right_aux (hbounds q hq u hu i).2⟩
    · rw [hΦ, add_sub_cancel, B.apply_symm_apply]
      exact residual_reconstruct π σ hπσ y
where
  sub_le_sub_left_or_right_aux {x y z : ℝ} (h : x ≤ y) :
      x - z ≤ y - z := sub_le_sub_right h z

private lemma linear_box_shear {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hQ : π '' K = unitCube k)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ)
    {q₀ : Fin k → ℝ} (hq₀ : q₀ ∈ (unitCube k).extremePoints ℝ)
    (hpar : IsParallelotope (fiberInKer K π σ q₀)) :
    ∃ (f : Fin (d - k) → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
      (Φ : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ)),
      (∀ i, ∀ q ∈ unitCube k, 0 < f i q) ∧
      Φ '' affineWidthBox (unitCube k) f = K := by
  have hvp' : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ := by
    rw [hQ]
    exact hvp
  have hq₀' : q₀ ∈ (π '' K).extremePoints ℝ := by rwa [hQ]
  have hfan := (lemma_5_2_normal_fan hk hkd hPoly hBody hnotri π σ hπσ hvp').2.2.2.1
  have hsup := (binary_support hk hkd hPoly hBody hnotri π σ hπσ hvp).2
  have hd := ker_dimension π (surj_of_split π σ hπσ)
  unfold IsParallelotope at hpar
  rw [hd] at hpar
  obtain ⟨e, he⟩ := hpar
  apply box_from_fan_and_support hBody π σ hπσ hQ hsup e
  intro q hq
  have hq' : q ∈ (π '' K).extremePoints ℝ := by rwa [hQ]
  rw [he]
  exact (hfan q hq' q₀ hq₀').1

private lemma box_illumination_bound {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)}
    (f : Fin (d - k) → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (Φ : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ))
    (hf : ∀ i, ∀ q ∈ unitCube k, 0 < f i q)
    (he : Φ '' affineWidthBox (unitCube k) f = K)
    (hn : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 3 * 2 ^ (d - 2) := by
  have hr : 1 ≤ d - k := by omega
  have hnz : ∀ i, ∃ q ∈ unitCube k, 0 < f i q := by
    intro i
    obtain ⟨q, hq⟩ := (unitCube_isConvexBody k).nonempty
    exact ⟨q, hq, hf i q hq⟩
  have hb := (theorem_1_4_part3_boxes hk hr (unitCube_isConvexBody k) f
    (fun i q hq => (hf i q hq).le) hnz).2.2.2.2 rfl
  have hnc : ¬ ∀ i, (f i).linear = 0 := by
    intro hc
    apply hn
    rw [← he]
    exact (isParallelotope_affineEquiv_iff Φ).mpr (hb.2.1 hc)
  have hsum : k + (d - k) = d := by omega
  rw [← he, illuminationNumber_affineEquiv]
  have hh := (hb.2.2 hnc).1
  rwa [hsum] at hh

private lemma low_codimension_bound {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {K : Set (Fin d → ℝ)} (hPoly : IsPolytope K) (hBody : IsConvexBody K)
    (hnotri : HasNoTriangularTwoFaces K)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (σ : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hπσ : π.comp σ = LinearMap.id)
    (hQ : π '' K = unitCube k)
    (hvp : ∀ v ∈ K.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ)
    (hbodies : ∀ q ∈ (unitCube k).extremePoints ℝ,
      affineDim (fiberInKer K π σ q) = d - k ∧
      IsConvexBody (fiberInKer K π σ q))
    (hsmall : d - k ≤ 2) (hn : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 3 * 2 ^ (d - 2) := by
  let q₀ : Fin k → ℝ := 0
  have hq₀ : q₀ ∈ (unitCube k).extremePoints ℝ :=
    cube_corner_of_binary (fun _ => Or.inl rfl)
  obtain ⟨hdimA, hA⟩ := hbodies q₀ hq₀
  have hd := ker_dimension π (surj_of_split π σ hπσ)
  by_cases hp : IsParallelotope (fiberInKer K π σ q₀)
  · obtain ⟨f, Φ, hf, he⟩ :=
      linear_box_shear hk hkd hPoly hBody hnotri π σ hπσ hQ hvp hq₀ hp
    exact box_illumination_bound hk hkd f Φ hf he hn
  · have hr : d - k = 2 := by
      by_contra h
      have hr' : d - k = 1 := by omega
      exact hp (rank_one_parallelotope (hd.trans hr') hA)
    have hdim : Module.finrank ℝ (LinearMap.ker π) = 2 := hd.trans hr
    have hOrd := planar_ordinaryHadwiger hdim hA
    have hI : illuminationNumber (fiberInKer K π σ q₀) ≤ 3 := by
      have hle := hOrd.1
      have hne := mt hOrd.2.mp hp
      rw [hdim] at hle hne
      dsimp [q₀] at hle hne ⊢
      omega
    have hvp' : ∀ v ∈ K.extremePoints ℝ, π v ∈ (π '' K).extremePoints ℝ := by
      rw [hQ]
      exact hvp
    have hq₀' : q₀ ∈ (π '' K).extremePoints ℝ := by rwa [hQ]
    obtain ⟨h₁, h₂, _⟩ :=
      theorem_1_4_part1 hk hkd hPoly hBody hnotri π σ hπσ hvp' hq₀' hdimA
    have hh := h₁.trans h₂
    rw [hQ, unitCube_illuminationNumber hk] at hh
    have hk' : d - 2 = k := by omega
    rw [hk', Nat.mul_comm 3]
    exact hh.trans (Nat.mul_le_mul_left _ hI)

end BoxConstruction

/-- Theorem 1.4(2): Suppose a triangle-free `d`-polytope `K` admits `k` affine functions
`φ_1, ..., φ_k` (`1 ≤ k < d`) with linearly independent linear parts taking only values `0` and
`1` on `K.extremePoints ℝ`. Forming the affine map `π_aff x i = φ i x` (with linear part `π` and
splitting `σ`), we have:
1. `π_aff '' K = unitCube k`.
2. Every corner fiber `F_q = {u ∈ ker π | σ (q - π_aff 0) + u.1 ∈ K}` (`q ∈ {0, 1}^k`) has
   dimension `d - k`.
3. For every `λ : (ker π) →ₗ[ℝ] ℝ`, there is an affine function `s : (Fin k → ℝ) →ᵃ[ℝ] ℝ`
   such that `IsGreatest (λ '' F_q) (s q)` for every `q ∈ unitCube k`.
4. `OrdinaryHadwiger` on one corner fiber implies `OrdinaryHadwiger K`, and when `d - k ≤ 2`,
   `¬ IsParallelotope K → I(K) ≤ 3 * 2 ^ (d - 2)`. -/
theorem theorem_1_4_part2 {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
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
    (d - k ≤ 2 → ¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (d - 2)) := by
  have _ := hlin
  let P : (Fin d → ℝ) →ᵃ[ℝ] (Fin k → ℝ) := AffineMap.pi φ
  let π := P.linear
  let t := σ (P 0)
  let τ := translationAux t
  let K' := τ '' K
  let F : (Fin k → ℝ) → Set (LinearMap.ker π) :=
    fun q => {u | σ (q - P 0) + u.1 ∈ K}
  have hPoly' : IsPolytope K' := poly_affine_image hPoly τ.toAffineMap
  have hBody' : IsConvexBody K' := hBody.affineEquiv τ
  have hnotri' : HasNoTriangularTwoFaces K' := translate_no_triangles hnotri t
  have hmap : ∀ x, π (τ x) = P x := by
    intro x
    change π (x + σ (P 0)) = P x
    rw [map_add, right_inverse_apply π σ hπσ]
    exact (affine_origin P x).symm
  have himage : π '' K' = P '' K := by
    ext q
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hmap x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨τ x, ⟨x, hx, rfl⟩, hmap x⟩
  have hvertices : K'.extremePoints ℝ = τ '' K.extremePoints ℝ :=
    translate_extreme_eq t K
  have hvp : ∀ v ∈ K'.extremePoints ℝ, π v ∈ (unitCube k).extremePoints ℝ := by
    rw [hvertices]
    rintro _ ⟨x, hx, rfl⟩
    rw [hmap]
    exact cube_corner_of_binary (hbin x hx)
  have hfiber : ∀ q, F q = fiberInKer K' π σ q := by
    intro q
    ext u
    constructor
    · intro hu
      change σ q + u.1 ∈ K'
      refine ⟨σ (q - P 0) + u.1, hu, ?_⟩
      change σ (q - P 0) + u.1 + σ (P 0) = σ q + u.1
      rw [map_sub]
      abel
    · intro hu
      change σ q + u.1 ∈ K' at hu
      obtain ⟨x, hx, he⟩ := hu
      change x + σ (P 0) = σ q + u.1 at he
      change σ (q - P 0) + u.1 ∈ K
      have hx' : σ (q - P 0) + u.1 = x := by
        have hsub : x = σ q + u.1 - σ (P 0) := eq_sub_iff_add_eq.mpr he
        rw [hsub, map_sub]
        abel
      rwa [hx']
  obtain ⟨hQ, hsup⟩ := binary_support hk hkd hPoly' hBody' hnotri' π σ hπσ hvp
  have hbodies := binary_corner_bodies hk hkd hPoly' hBody' hnotri' π σ hπσ
    hQ hvp hsup
  change P '' K = unitCube k ∧
    (∀ q ∈ (unitCube k).extremePoints ℝ, affineDim (F q) = d - k ∧ IsConvexBody (F q)) ∧
    (∀ lam : (LinearMap.ker π) →ₗ[ℝ] ℝ, ∃ s : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      ∀ q ∈ unitCube k, IsGreatest (lam '' F q) (s q)) ∧
    (∀ q₀ ∈ (unitCube k).extremePoints ℝ, OrdinaryHadwiger (F q₀) → OrdinaryHadwiger K) ∧
    (d - k ≤ 2 → ¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (d - 2))
  refine ⟨himage.symm.trans hQ, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hfiber]
    exact hbodies q hq
  · intro lam
    obtain ⟨s, hs⟩ := hsup lam
    refine ⟨s, ?_⟩
    intro q hq
    rw [hfiber]
    exact hs q hq
  · intro q₀ hq₀ hA
    rw [hfiber] at hA
    have hvp' : ∀ v ∈ K'.extremePoints ℝ, π v ∈ (π '' K').extremePoints ℝ := by
      rw [hQ]
      exact hvp
    have hq₀' : q₀ ∈ (π '' K').extremePoints ℝ := by rwa [hQ]
    have hQord : OrdinaryHadwiger (π '' K') := by
      rw [hQ]
      exact unitCube_ordinary hk
    have hK' : OrdinaryHadwiger K' :=
      (theorem_1_4_part1 hk hkd hPoly' hBody' hnotri' π σ hπσ hvp' hq₀'
        (hbodies q₀ hq₀).1).2.2 hQord hA
    exact (ordinaryHadwiger_affineEquiv_iff τ).mp hK'
  · intro hsmall hn
    have hn' : ¬ IsParallelotope K' := fun hp =>
      hn ((isParallelotope_affineEquiv_iff τ).mp hp)
    have hh := low_codimension_bound hk hkd hPoly' hBody' hnotri' π σ hπσ
      hQ hvp hbodies hsmall hn'
    have hi : illuminationNumber K' = illuminationNumber K :=
      illuminationNumber_affineEquiv τ
    rwa [hi] at hh

/-- Final claim of Theorem 1.4(3) (Box shear):
If `K` is a triangle-free `d`-polytope projecting linearly via `π` (with splitting `σ`) onto
`unitCube k` with every vertex over a corner and one corner fiber a parallelotope of dimension
`r = d - k`, then `K` is affinely equivalent to `affineWidthBox (unitCube k) f` for strictly
positive affine widths `f_i` (so the exact formula `(5)` determines `I(K)`). -/
theorem theorem_1_4_part3_box_shear {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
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
          2 ^ ((d - k) - maxCornerInc f (fun j => if q j then 1 else 0)) := by
  obtain ⟨f, Φ, hf, he⟩ :=
    linear_box_shear hk hkd hPoly hBody hnotri π σ hπσ hQ hvp hq₀ hpar
  refine ⟨f, Φ, hf, he, ?_⟩
  have hr : 1 ≤ d - k := by omega
  have hnz : ∀ i, ∃ q ∈ unitCube k, 0 < f i q := by
    intro i
    exact ⟨q₀, hq₀.1, hf i q₀ hq₀.1⟩
  have hformula :=
    ((theorem_1_4_part3_boxes hk hr (unitCube_isConvexBody k) f
      (fun i q hq => (hf i q hq).le) hnz).2.2.2.2 rfl).1
  rw [← he, illuminationNumber_affineEquiv]
  exact hformula

end CubeIllumination
