-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Defs
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Shared Convex Body, Normal Cone, Illumination, Polytope, and Parallelotope Toolkit

Provides the core Section 1 geometric lemmas shared across all five proof tracks:
- Convex body closure (`closure_interior_eq`), frontier, products, and affine invariance
  of illumination (`illuminationNumber_affineEquiv`).
- Illumination monotonicity (`Illuminates.mono`), openness of illuminated points and
  illuminating directions, convexity of illuminating directions, compactness finite covers,
  `minLights` attainment and monotonicity.
- Exact normal-cone illumination criterion (`illuminates_iff_normalCone`): for a convex body `K`,
  `x ∈ frontier K`, and `v ≠ 0`, `Illuminates K v x ↔ ∀ ℓ ∈ normalCone K x, ℓ ≠ 0 → ℓ v < 0`.
- Antipodality vs. compatibility (`not_areCompatible_iff_areAntipodal`) and pairwise antipodal
  lower bound (`card_le_minLights_of_pairwise_antipodal`).
- Polytope vertex reduction (`minLights_extremePoints_eq_illuminationNumber`).
- Unit cube and parallelotope facts (`unitCube_isConvexBody`, `unitCube_isPolytope`,
  `unitCube_illuminationNumber`, `IsParallelotope.illuminationNumber`).
- Compiled non-vacuous witnesses on `unitCube 2` and `unitCube 3`.
-/

open Set Finset
open scoped Pointwise BigOperators Classical

@[expose] public section

namespace CubeIllumination

section ConvexBodyBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsConvexBody.convex {K : Set E} (hK : IsConvexBody K) : Convex ℝ K := hK.1
theorem IsConvexBody.isCompact {K : Set E} (hK : IsConvexBody K) : IsCompact K := hK.2.1
theorem IsConvexBody.isClosed {K : Set E} (hK : IsConvexBody K) : IsClosed K := hK.2.1.isClosed
theorem IsConvexBody.interior_nonempty {K : Set E} (hK : IsConvexBody K) :
    (interior K).Nonempty := hK.2.2

theorem IsConvexBody.nonempty {K : Set E} (hK : IsConvexBody K) : K.Nonempty :=
  hK.2.2.mono interior_subset

theorem IsConvexBody.frontier_eq_sdiff {K : Set E} (hK : IsConvexBody K) :
    frontier K = K \ interior K := by
  rw [frontier, hK.isClosed.closure_eq]

theorem IsConvexBody.frontier_subset {K : Set E} (hK : IsConvexBody K) :
    frontier K ⊆ K := by
  rw [hK.frontier_eq_sdiff]; exact Set.sdiff_subset

theorem IsConvexBody.closure_interior_eq {K : Set E} (hK : IsConvexBody K) :
    closure (interior K) = K := by
  apply Set.Subset.antisymm
  · exact hK.isClosed.closure_subset_iff.mpr interior_subset
  · intro z hz
    obtain ⟨p₀, hp₀⟩ := hK.2.2
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (1 / 2 : ℝ) (ε / (2 * (‖p₀ - z‖ + 1)))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - δ) • z + δ • p₀, ?_, ?_⟩
    · have hseg : (1 - δ) • z + δ • p₀ ∈ openSegment ℝ p₀ z :=
        ⟨δ, 1 - δ, hδpos, sub_pos.mpr hδlt1, by ring, by abel⟩
      exact hK.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hz) hseg
    · rw [dist_eq_norm]
      have hsub : z - ((1 - δ) • z + δ • p₀) = (-δ) • (p₀ - z) := by
        rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
      rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hδpos.le]
      calc δ * ‖p₀ - z‖ ≤ (ε / (2 * (‖p₀ - z‖ + 1))) * ‖p₀ - z‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * (‖p₀ - z‖ + 1))) * (‖p₀ - z‖ + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp [show ‖p₀ - z‖ + 1 ≠ 0 by positivity]
        _ < ε := half_lt_self hε

theorem IsConvexBody.prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) : IsConvexBody (K₁ ×ˢ K₂) :=
  ⟨hK₁.1.prod hK₂.1, hK₁.2.1.prod hK₂.2.1, by rw [interior_prod_eq]; exact hK₁.2.2.prod hK₂.2.2⟩

theorem IsConvexBody.extremePoints_subset_frontier [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) :
    K.extremePoints ℝ ⊆ frontier K := by
  intro x hx
  rw [hK.frontier_eq_sdiff]
  refine ⟨hx.1, fun hxint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ε : ℝ := r / (2 * ‖v‖)
  have hε : 0 < ε := div_pos hr (mul_pos two_pos hvpos)
  have hεv : ε * ‖v‖ = r / 2 := by dsimp [ε]; field_simp [hvpos.ne']
  have h1 : x + ε • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le, hεv]
    exact half_lt_self hr
  have h2 : x - ε • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε.le, hεv]
    exact half_lt_self hr
  have hmem : x ∈ openSegment ℝ (x + ε • v) (x - ε • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := hx.2 h1 h2 hmem
  have : ε • v = 0 := by
    have := sub_eq_zero.mpr heq.symm
    simpa using this
  rcases smul_eq_zero.mp this with hε0 | hv0
  · exact hε.ne' hε0
  · exact hv hv0

end ConvexBodyBasics

section IlluminationBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Illuminates.mono {K : Set E} (hconv : Convex ℝ K) {x u : E} {s t : ℝ}
    (hx : x ∈ K) (hs : 0 < s) (hxs : x + s • u ∈ interior K) (ht0 : 0 < t) (hts : t ≤ s) :
    x + t • u ∈ interior K := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact hxs
  · have hmem : x + t • u ∈ openSegment ℝ (x + s • u) x := by
      refine ⟨t / s, 1 - t / s, div_pos ht0 hs, sub_pos.mpr ((div_lt_one hs).mpr hlt),
        by ring, ?_⟩
      rw [smul_add, smul_smul, div_mul_cancel₀ t hs.ne']
      module
    exact hconv.openSegment_interior_closure_subset_interior hxs (subset_closure hx) hmem

theorem isOpen_illuminated_points (K : Set E) (u : E) :
    IsOpen {x : E | Illuminates K u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hu, s, hs, hxs⟩
  have hcont : Continuous fun y : E => y + s • u := continuous_id.add continuous_const
  have hopen : IsOpen ((fun y : E => y + s • u) ⁻¹' interior K) := isOpen_interior.preimage hcont
  exact Filter.mem_of_superset (hopen.mem_nhds hxs) fun y hy => ⟨hu, s, hs, hy⟩

theorem isOpen_illuminating_dirs (K : Set E) (x : E) :
    IsOpen {u : E | Illuminates K u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hu, s, hs, hxs⟩
  have h1 : IsOpen ({v : E | v ≠ 0} : Set E) := isOpen_ne
  have h2 : IsOpen ((fun v : E => x + s • v) ⁻¹' interior K) :=
    isOpen_interior.preimage (continuous_const.add (continuous_const.smul continuous_id))
  exact Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨hu, hxs⟩) fun v hv => ⟨hv.1, s, hs, hv.2⟩

theorem convex_illuminating_dirs {K : Set E} (hconv : Convex ℝ K) {x : E}
    (hx : x ∈ frontier K) (hK : IsClosed K) :
    Convex ℝ {u : E | Illuminates K u x} := by
  have hxK : x ∈ K := by rw [frontier, hK.closure_eq] at hx; exact hx.1
  have hxnot : x ∉ interior K := hx.2
  rintro u₁ ⟨_, s₁, hs₁, h₁⟩ u₂ ⟨_, s₂, hs₂, h₂⟩ a b ha hb hab
  let s := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  have h₁' : x + s • u₁ ∈ interior K := Illuminates.mono hconv hxK hs₁ h₁ hs (min_le_left _ _)
  have h₂' : x + s • u₂ ∈ interior K := Illuminates.mono hconv hxK hs₂ h₂ hs (min_le_right _ _)
  have hcomb : x + s • (a • u₁ + b • u₂) ∈ interior K := by
    have : x + s • (a • u₁ + b • u₂) = a • (x + s • u₁) + b • (x + s • u₂) := by
      calc x + s • (a • u₁ + b • u₂)
          = (a + b) • x + (a • (s • u₁) + b • (s • u₂)) := by
              rw [hab, one_smul, smul_add, smul_comm s a u₁, smul_comm s b u₂]
        _ = a • (x + s • u₁) + b • (x + s • u₂) := by
              rw [add_smul, smul_add, smul_add]; abel
    rw [this]
    exact hconv.interior h₁' h₂' ha hb hab
  refine ⟨?_, s, hs, hcomb⟩
  intro h0
  rw [h0, smul_zero, add_zero] at hcomb
  exact hxnot hcomb

theorem illuminates_smul_pos {K : Set E} {u x : E} {c : ℝ} (hc : 0 < c)
    (h : Illuminates K u x) : Illuminates K (c • u) x := by
  rcases h with ⟨hu, s, hs, hxs⟩
  refine ⟨smul_ne_zero hc.ne' hu, s / c, div_pos hs hc, ?_⟩
  rw [smul_smul, div_mul_cancel₀ s hc.ne']
  exact hxs

theorem illuminates_of_mem_interior {K : Set E} {u x : E} (hu : u ≠ 0) (hx : x ∈ interior K) :
    Illuminates K u x := by
  have hcont : Continuous (fun s : ℝ => x + s • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun s : ℝ => x + s • u) ⁻¹' interior K) := isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun s : ℝ => x + s • u) ⁻¹' interior K := by simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨hu, ε / 2, half_pos hε, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem illuminates_sub_of_mem_interior {K : Set E} {x t : E} (hxt : x ≠ t)
    (ht : t ∈ interior K) : Illuminates K (t - x) x :=
  ⟨sub_ne_zero.mpr hxt.symm, 1, one_pos, by simpa using ht⟩

/-- Section 1 normal-cone illumination criterion: for a convex body `K` in a finite-dimensional
real normed space `E`, `x ∈ frontier K`, and `v ≠ 0`, `v` illuminates `x` if and only if
`ℓ v < 0` for every nonzero `ℓ ∈ normalCone K x`. -/
theorem illuminates_iff_normalCone [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x : E} (hx : x ∈ frontier K) {v : E} (hv : v ≠ 0) :
    Illuminates K v x ↔ ∀ ℓ ∈ normalCone K x, ℓ ≠ 0 → ℓ v < 0 := by
  constructor
  · rintro ⟨_, s, hs, hxs⟩ ℓ hℓ hℓ0
    obtain ⟨w, hw⟩ : ∃ w : E, ℓ w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hℓ0 (LinearMap.ext hall)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + s • v) hxs
    let w' : E := if 0 < ℓ w then w else -w
    have hw'_pos : 0 < ℓ w' := by
      dsimp [w']; split_ifs with h
      · exact h
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)
    have hw'_ne : w' ≠ 0 := fun h0 => hw'_pos.ne' (by rw [h0, map_zero])
    have hw'_norm : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
    let t : ℝ := r / (2 * ‖w'‖)
    have ht : 0 < t := div_pos hr (mul_pos two_pos hw'_norm)
    have hzK : x + s • v + t • w' ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      have : t * ‖w'‖ = r / 2 := by dsimp [t]; field_simp [hw'_norm.ne']
      rw [this]; exact half_lt_self hr
    have hle := hℓ _ hzK
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
    have htw : 0 < t * ℓ w' := mul_pos ht hw'_pos
    nlinarith
  · intro hall
    by_contra hnot
    let R : Set E := {y | ∃ s : ℝ, 0 ≤ s ∧ y = x + s • v}
    have hRconv : Convex ℝ R := by
      rintro y₁ ⟨s₁, hs₁, rfl⟩ y₂ ⟨s₂, hs₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α * s₁ + β * s₂, by positivity, ?_⟩
      calc α • (x + s₁ • v) + β • (x + s₂ • v)
          = (α + β) • x + (α * s₁ + β * s₂) • v := by
            rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
        _ = x + (α * s₁ + β * s₂) • v := by rw [hαβ, one_smul]
    have hdisj : Disjoint (interior K) R := by
      rw [Set.disjoint_left]
      rintro y hyint ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hspos
      · rw [zero_smul, add_zero] at hyint; exact hx.2 hyint
      · exact hnot ⟨hv, s, hspos, hyint⟩
    obtain ⟨f, u, hf_int, hf_R⟩ :=
      geometric_hahn_banach_open hK.1.interior isOpen_interior hRconv hdisj
    have hfx : u ≤ f x := hf_R x ⟨0, le_rfl, by simp⟩
    have hf_ne : f.toLinearMap ≠ 0 := by
      intro h0
      obtain ⟨p₀, hp₀⟩ := hK.2.2
      have h1 := hf_int p₀ hp₀
      have hp0 : f p₀ = 0 := by change f.toLinearMap p₀ = 0; rw [h0]; rfl
      have hx0 : f x = 0 := by change f.toLinearMap x = 0; rw [h0]; rfl
      linarith
    have hf_mem : f.toLinearMap ∈ normalCone K x := by
      intro z hz
      have hmem : z ∈ closure (interior K) := by rw [hK.closure_interior_eq]; exact hz
      have hsub : interior K ⊆ {w | f w ≤ u} := fun w hw => (hf_int w hw).le
      have hzu : f z ≤ u := (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hsub hmem
      change f z ≤ f x; linarith
    have hfv_lt : f v < 0 := hall f.toLinearMap hf_mem hf_ne
    let s : ℝ := (f x - u + 1) / (-f v)
    have hspos : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hle := hf_R (x + s • v) ⟨s, hspos, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hcalc : s * f v = -(f x - u + 1) := by
      dsimp [s]; have hne : f v ≠ 0 := hfv_lt.ne; field_simp [hne]
    linarith

theorem areCompatible_iff_sub_mem_interior_sub {K : Set E} (hK : IsConvexBody K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    AreCompatible K x y ↔ x - y ∈ interior K - interior K := by
  constructor
  · rintro ⟨_, u, ⟨_, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
    let s := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have h₁' := Illuminates.mono hK.1 hx hs₁ h₁ hs (min_le_left _ _)
    have h₂' := Illuminates.mono hK.1 hy hs₂ h₂ hs (min_le_right _ _)
    exact Set.mem_sub.mpr ⟨x + s • u, h₁', y + s • u, h₂', by abel⟩
  · intro hsub
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp hsub
    refine ⟨hxy, ?_⟩
    by_cases hpx : p = x
    · subst hpx
      have hqy : q = y := by
        have := congr_arg (fun z => p - z) hpq
        simpa using this
      subst hqy
      exact ⟨p - q, illuminates_of_mem_interior (sub_ne_zero.mpr hxy) hp,
        illuminates_of_mem_interior (sub_ne_zero.mpr hxy) hq⟩
    · refine ⟨p - x, ⟨sub_ne_zero.mpr hpx, 1, one_pos, by simpa using hp⟩,
        ⟨sub_ne_zero.mpr hpx, 1, one_pos, ?_⟩⟩
      have : y + (1 : ℝ) • (p - x) = q := by
        rw [one_smul]
        have h1 : p - x = q - y := by
          calc p - x = (p - q) + (q - x) := by abel
            _ = (x - y) + (q - x) := by rw [hpq]
            _ = q - y := by abel
        rw [h1]; abel
      rw [this]; exact hq

theorem not_areCompatible_of_areAntipodal {K : Set E} {x y : E}
    (h : AreAntipodal K x y) : ¬ AreCompatible K x y := by
  rcases h with ⟨_, _, ℓ, hlt, hbound⟩
  rintro ⟨_, u, ⟨_, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
  have hstrict : ∀ p ∈ interior K, ℓ x < ℓ p ∧ ℓ p < ℓ y := by
    intro p hp
    have hdiff : ℓ (y - x) ≠ 0 := by rw [map_sub]; linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hvne : y - x ≠ 0 := fun h0 => hdiff (by rw [h0, map_zero])
    let ε := r / (2 * ‖y - x‖)
    have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hvne))
    have hplus : p + ε • (y - x) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖y - x‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hvne]
      rw [this]; exact half_lt_self hr
    have hminus : p - ε • (y - x) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      have : ε * ‖y - x‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hvne]
      rw [this]; exact half_lt_self hr
    have h1 := (hbound _ hplus).2
    have h2 := (hbound _ hminus).1
    rw [map_add, map_smul, map_sub, smul_eq_mul] at h1
    rw [map_sub, map_smul, map_sub, smul_eq_mul] at h2
    have hpos : 0 < ε * (ℓ y - ℓ x) := mul_pos hε (sub_pos.mpr hlt)
    exact ⟨by linarith, by linarith⟩
  have h1' := (hstrict _ h₁).1
  have h2' := (hstrict _ h₂).2
  rw [map_add, map_smul, smul_eq_mul] at h1' h2'
  have hu1 : 0 < ℓ u := by nlinarith
  have hu2 : ℓ u < 0 := by nlinarith
  linarith

theorem not_areCompatible_iff_areAntipodal [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsConvexBody K) {x y : E} (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hxy : x ≠ y) :
    ¬ AreCompatible K x y ↔ AreAntipodal K x y := by
  constructor
  · intro hnot
    have hxK : x ∈ K := hK.frontier_subset hx
    have hyK : y ∈ K := hK.frontier_subset hy
    have hdisj : x - y ∉ interior K - interior K := by
      rwa [← areCompatible_iff_sub_mem_interior_sub hK hxK hyK hxy]
    have hconv_sub : Convex ℝ (interior K - interior K) := hK.1.interior.sub hK.1.interior
    have hopen_sub : IsOpen (interior K - interior K) := by
      have : interior K - interior K = ⋃ b ∈ interior K, (fun a => a - b) '' interior K := by
        ext z; constructor
        · rintro ⟨a, ha, b, hb, rfl⟩; exact Set.mem_biUnion hb ⟨a, ha, rfl⟩
        · intro hz; obtain ⟨b, hb, a, ha, rfl⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
      rw [this]
      exact isOpen_biUnion fun b _ => (Homeomorph.subRight b).isOpenMap _ isOpen_interior
    obtain ⟨ℓ, hlt⟩ := geometric_hahn_banach_open_point hconv_sub hopen_sub hdisj
    have hle_K : ∀ p ∈ K, ∀ q ∈ K, ℓ (p - q) ≤ ℓ (x - y) := by
      intro p hp q hq
      have hcont : Continuous fun z : E × E => ℓ (z.1 - z.2) :=
        ℓ.continuous.comp (continuous_fst.sub continuous_snd)
      have hmem : (p, q) ∈ closure (interior K ×ˢ interior K) := by
        rw [closure_prod_eq, hK.closure_interior_eq]; exact ⟨hp, hq⟩
      have hsub : (interior K ×ˢ interior K) ⊆ {z : E × E | ℓ (z.1 - z.2) ≤ ℓ (x - y)} := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact (hlt (a - b) (Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩)).le
      exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hsub hmem
    refine ⟨hxK, hyK, (-ℓ).toLinearMap, ?_, ?_⟩
    · obtain ⟨p₀, hp₀⟩ := hK.2.2
      have hpos : 0 < ℓ (x - y) := by
        have h0 := hlt (p₀ - p₀) (Set.mem_sub.mpr ⟨p₀, hp₀, p₀, hp₀, rfl⟩)
        simpa using h0
      rw [map_sub] at hpos; change -ℓ x < -ℓ y; linarith
    · intro z hz
      have h1 := hle_K x hxK z hz
      have h2 := hle_K z hz y hyK
      rw [map_sub, map_sub] at h1 h2
      change -ℓ x ≤ -ℓ z ∧ -ℓ z ≤ -ℓ y
      exact ⟨by linarith, by linarith⟩
  · exact not_areCompatible_of_areAntipodal

theorem minLights_le_of_illuminatesSet {K X : Set E} {U : Finset E}
    (h : IlluminatesSet K U X) : minLights K X ≤ U.card :=
  Nat.sInf_le ⟨U, le_rfl, h⟩

theorem exists_finset_illuminates_subset [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K X : Set E} (hK : IsConvexBody K) (hX : X ⊆ K) :
    ∃ U : Finset E, IlluminatesSet K U X := by
  obtain ⟨p, hp⟩ := hK.2.2
  have hFcomp : IsCompact (frontier K) :=
    hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset
  have hne : ∃ v : E, v ≠ 0 := by
    by_contra hall; push Not at hall
    have : Subsingleton E := subsingleton_iff.mpr (fun a b => by rw [hall a, hall b])
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E)
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have hcover : frontier K ⊆ ⋃ x ∈ frontier K, {y : E | Illuminates K (p - x) y} := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    exact illuminates_sub_of_mem_interior (fun h => hx.2 (h ▸ hp)) hp
  obtain ⟨t, _, htfin, htcov⟩ := hFcomp.elim_finite_subcover_image
    (fun x _ => isOpen_illuminated_points K (p - x)) hcover
  refine ⟨insert v₀ (htfin.toFinset.image (fun x => p - x)), ?_⟩
  intro x hx
  have hxK := hX hx
  by_cases hxint : x ∈ interior K
  · exact ⟨v₀, Finset.mem_insert_self _ _, illuminates_of_mem_interior hv₀ hxint⟩
  · have hxF : x ∈ frontier K := by rw [hK.frontier_eq_sdiff]; exact ⟨hxK, hxint⟩
    obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (htcov hxF)
    exact ⟨p - y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (htfin.mem_toFinset.mpr hy)), hyx⟩

theorem exists_minLights_attained [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K X : Set E} (hK : IsConvexBody K) (hX : X ⊆ K) :
    ∃ U : Finset E, U.card = minLights K X ∧ IlluminatesSet K U X := by
  obtain ⟨U₀, hU₀⟩ := exists_finset_illuminates_subset hdim hK hX
  have hne : {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}.Nonempty :=
    ⟨U₀.card, U₀, le_rfl, hU₀⟩
  obtain ⟨U, hUle, hUill⟩ := Nat.sInf_mem hne
  exact ⟨U, le_antisymm hUle (minLights_le_of_illuminatesSet hUill), hUill⟩

theorem minLights_mono [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E)
    {K X₁ X₂ : Set E} (hK : IsConvexBody K) (hX₂ : X₂ ⊆ K) (h12 : X₁ ⊆ X₂) :
    minLights K X₁ ≤ minLights K X₂ := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hdim hK hX₂
  rw [← hcard]
  exact minLights_le_of_illuminatesSet (fun x hx => hU x (h12 hx))

theorem card_le_minLights_of_pairwise_antipodal [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ K)
    (hant : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → AreAntipodal K x y) :
    S.card ≤ minLights K (S : Set E) := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hdim hK hS
  rw [← hcard]
  have hpick : ∀ x : S, ∃ u ∈ U, Illuminates K u x.1 := fun x => hU x.1 x.2
  choose f hfU hfill using hpick
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hcompat : AreCompatible K x.1 y.1 :=
      ⟨hne', f x, hfill x, hxy ▸ hfill y⟩
    exact not_areCompatible_of_areAntipodal (hant x.1 x.2 y.1 y.2 hne') hcompat
  have hle := Fintype.card_le_of_injective (fun x : S => (⟨f x, hfU x⟩ : U)) (fun x y h =>
    hinj (congr_arg Subtype.val h))
  simpa using hle

end IlluminationBasics

section AffineInvariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def affineEquivHomeo (e : E ≃ᵃ[ℝ] F) : E ≃ₜ F where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_of_finiteDimensional
  continuous_invFun := e.symm.continuous_of_finiteDimensional

theorem IsConvexBody.affineEquiv {K : Set E} (hK : IsConvexBody K) (e : E ≃ᵃ[ℝ] F) :
    IsConvexBody (e '' K) := by
  refine ⟨hK.1.affine_image e.toAffineMap, hK.2.1.image e.continuous_of_finiteDimensional, ?_⟩
  obtain ⟨p, hp⟩ := hK.2.2
  refine ⟨e p, ?_⟩
  have hopen := (affineEquivHomeo e).isOpenMap _ (isOpen_interior (s := K))
  exact interior_maximal (Set.image_mono interior_subset) hopen ⟨p, hp, rfl⟩

theorem illuminates_affineEquiv_iff {K : Set E} (e : E ≃ᵃ[ℝ] F) (u x : E) :
    Illuminates (e '' K) (e.linear u) (e x) ↔ Illuminates K u x := by
  have he_int : interior (e '' K) = e '' interior K :=
    ((affineEquivHomeo e).image_interior K).symm
  have hlin : ∀ (s : ℝ), e (x + s • u) = e x + s • e.linear u := fun s => by
    have := e.toAffineMap.map_vadd x (s • u)
    simpa [vadd_eq_add, map_smul, add_comm] using this
  constructor
  · rintro ⟨hu, s, hs, hmem⟩
    refine ⟨fun h0 => hu (by rw [h0, map_zero]), s, hs, ?_⟩
    rw [he_int, ← hlin s] at hmem
    exact (e.injective.mem_set_image).mp hmem
  · rintro ⟨hu, s, hs, hmem⟩
    refine ⟨fun h0 => hu (e.linear.injective (by simpa using h0)), s, hs, ?_⟩
    rw [he_int, ← hlin s]
    exact Set.mem_image_of_mem e hmem

theorem illuminationNumber_affineEquiv {K : Set E} (e : E ≃ᵃ[ℝ] F) :
    illuminationNumber (e '' K) = illuminationNumber K := by
  have he_fr : frontier (e '' K) = e '' frontier K :=
    ((affineEquivHomeo e).image_frontier K).symm
  unfold illuminationNumber minLights
  congr 1; ext n; constructor
  · rintro ⟨U, hUcard, hU⟩
    refine ⟨U.image e.linear.symm, Finset.card_image_le.trans hUcard, fun x hx => ?_⟩
    obtain ⟨v, hvU, hvill⟩ := hU (e x) (he_fr ▸ Set.mem_image_of_mem e hx)
    refine ⟨e.linear.symm v, Finset.mem_image_of_mem _ hvU, ?_⟩
    have hv_eq : e.linear (e.linear.symm v) = v := LinearEquiv.apply_symm_apply e.linear v
    exact (illuminates_affineEquiv_iff e (e.linear.symm v) x).mp (hv_eq.symm ▸ hvill)
  · rintro ⟨U, hUcard, hU⟩
    refine ⟨U.image e.linear, Finset.card_image_le.trans hUcard, fun y hy => ?_⟩
    rw [he_fr] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨u, huU, huill⟩ := hU x hx
    exact ⟨e.linear u, Finset.mem_image_of_mem _ huU, (illuminates_affineEquiv_iff e u x).mpr huill⟩

theorem isParallelotope_affineEquiv_iff {K : Set E} (e : E ≃ᵃ[ℝ] F) :
    IsParallelotope (e '' K) ↔ IsParallelotope K := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.linear.finrank_eq.symm
  constructor
  · rintro ⟨f, hf⟩
    let eqv : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵃ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim)).toAffineEquiv
    refine ⟨eqv.trans (f.trans e.symm), ?_⟩
    ext y
    simp only [AffineEquiv.trans_apply, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hfu : f (eqv u) ∈ e '' K := by
        rw [← hf]
        refine ⟨eqv u, ?_, rfl⟩
        intro i; exact hu (finCongr hdim i)
      obtain ⟨z, hz, hze⟩ := hfu
      rw [← hze, e.symm_apply_apply]; exact hz
    · intro hy
      have hey : e y ∈ f '' unitCube (Module.finrank ℝ F) := hf.symm ▸ Set.mem_image_of_mem e hy
      obtain ⟨w, hw, hwf⟩ := hey
      refine ⟨eqv.symm w, fun i => ?_, ?_⟩
      · exact hw ((finCongr hdim).symm i)
      · rw [eqv.apply_symm_apply, hwf, e.symm_apply_apply]
  · rintro ⟨f, hf⟩
    let eqv : (Fin (Module.finrank ℝ F) → ℝ) ≃ᵃ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim.symm)).toAffineEquiv
    refine ⟨eqv.trans (f.trans e), ?_⟩
    ext y
    simp only [AffineEquiv.trans_apply, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨f (eqv u), ?_, rfl⟩
      rw [← hf]
      exact ⟨eqv u, fun i => hu (finCongr hdim.symm i), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hf] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨eqv.symm w, fun i => hw ((finCongr hdim.symm).symm i), ?_⟩
      rw [eqv.apply_symm_apply]

theorem ordinaryHadwiger_affineEquiv_iff {K : Set E} (e : E ≃ᵃ[ℝ] F) :
    OrdinaryHadwiger (e '' K) ↔ OrdinaryHadwiger K := by
  unfold OrdinaryHadwiger
  rw [illuminationNumber_affineEquiv e, isParallelotope_affineEquiv_iff e, e.linear.finrank_eq]

end AffineInvariance

section PolytopeAndUnitCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPolytope.convex {K : Set E} (h : IsPolytope K) : Convex ℝ K := by
  rcases h with ⟨S, rfl⟩; exact convex_convexHull ℝ (S : Set E)

theorem IsPolytope.isCompact {K : Set E} (h : IsPolytope K) : IsCompact K := by
  rcases h with ⟨S, rfl⟩; exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem IsPolytope.extremePoints_finite {K : Set E} (h : IsPolytope K) :
    (K.extremePoints ℝ).Finite := by
  rcases h with ⟨S, rfl⟩
  exact S.finite_toSet.subset extremePoints_convexHull_subset

theorem IsPolytope.convexHull_extremePoints [FiniteDimensional ℝ E] {K : Set E}
    (h : IsPolytope K) : convexHull ℝ (K.extremePoints ℝ) = K := by
  have hcl := closure_convexHull_extremePoints h.isCompact h.convex
  have hcomp : IsCompact (convexHull ℝ (K.extremePoints ℝ)) :=
    h.extremePoints_finite.isCompact_convexHull (𝕜 := ℝ)
  rw [← hcomp.isClosed.closure_eq, hcl]

/-- Section 1 polytope vertex reduction: for a full-dimensional polytope `K`, a finite set of
directions illuminates `K` iff it illuminates all vertices, so `I(K) = minLights K (vert K)`. -/
theorem minLights_extremePoints_eq_illuminationNumber [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K) (hPoly : IsPolytope K) :
    minLights K (K.extremePoints ℝ) = illuminationNumber K := by
  have : Nontrivial E := by
    rw [nontrivial_iff_exists_ne (0 : E)]
    by_contra hall; push Not at hall
    have : Subsingleton E := subsingleton_iff.mpr (fun a b => by rw [hall a, hall b])
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E); omega
  apply le_antisymm
  · exact minLights_mono hdim hK hK.frontier_subset hK.extremePoints_subset_frontier
  · obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hdim hK
      (hK.extremePoints_subset_frontier.trans hK.frontier_subset)
    rw [← hcard]
    refine minLights_le_of_illuminatesSet fun x hx => ?_
    have hxK : x ∈ K := hK.frontier_subset hx
    rw [← hPoly.convexHull_extremePoints] at hxK
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxK
    have hpos : ∃ i, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw₀ i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos
    obtain ⟨u, huU, hu_ne, s, hs, hs_int⟩ := hU (z i₀) (hz i₀)
    refine ⟨u, huU, hu_ne, w i₀ * s, mul_pos hi₀ hs, ?_⟩
    by_cases hw1 : w i₀ = 1
    · have hrest : ∀ i, i ≠ i₀ → w i = 0 := by
        intro i hi
        have hle : w i₀ + w i ≤ ∑ j, w j := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₀, i}) (t := Finset.univ)
            (Finset.subset_univ _) (fun j _ _ => hw₀ j)
          rwa [Finset.sum_pair hi.symm] at this
        linarith [hw₀ i]
      have hx_eq : x = z i₀ := by
        rw [← hsum]
        calc ∑ i, w i • z i = w i₀ • z i₀ :=
              Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrest i hi, zero_smul])
                (fun h => absurd (Finset.mem_univ i₀) h)
          _ = z i₀ := by rw [hw1, one_smul]
      rw [hx_eq, hw1, one_mul]; exact hs_int
    · have hwlt : w i₀ < 1 := lt_of_le_of_ne
        (by calc w i₀ ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw₀ i) (Finset.mem_univ i₀)
              _ = 1 := hw₁) hw1
      have h1m : 0 < 1 - w i₀ := sub_pos.mpr hwlt
      let y : E := (1 - w i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, w i • z i
      have hyK : y ∈ K := by
        have hsum_er : ∑ i ∈ Finset.univ.erase i₀, (1 - w i₀)⁻¹ * w i = 1 := by
          rw [← Finset.mul_sum]
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
          have : ∑ i ∈ Finset.univ.erase i₀, w i = 1 - w i₀ := by linarith
          rw [this, inv_mul_cancel₀ h1m.ne']
        have hy_eq : y = ∑ i ∈ Finset.univ.erase i₀, ((1 - w i₀)⁻¹ * w i) • z i := by
          dsimp [y]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
        rw [hy_eq]
        exact hK.1.sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hw₀ i)) hsum_er
          (fun i _ => extremePoints_subset (hz i))
      have hseg : x + (w i₀ * s) • u ∈ openSegment ℝ (z i₀ + s • u) y := by
        refine ⟨w i₀, 1 - w i₀, hi₀, h1m, by ring, ?_⟩
        have hsum' := Finset.add_sum_erase Finset.univ (fun i => w i • z i) (Finset.mem_univ i₀)
        dsimp [y]
        rw [smul_add, smul_smul, ← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, ← hsum, ← hsum']
        abel
      exact hK.1.openSegment_interior_closure_subset_interior hs_int (subset_closure hyK) hseg

theorem unitCube_isConvexBody (d : ℕ) : IsConvexBody (unitCube d) := by
  have hpi : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  rw [hpi]
  refine ⟨convex_pi fun _ _ => convex_Icc 0 1, isCompact_univ_pi fun _ => isCompact_Icc, ?_⟩
  rw [interior_pi_set Set.finite_univ]
  refine ⟨fun _ => (1 / 2 : ℝ), fun _ _ => ?_⟩
  dsimp only; rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩

theorem unitCube_isParallelotope (d : ℕ) : IsParallelotope (unitCube d) := by
  have hdim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim.symm)).toAffineEquiv, ?_⟩
  ext x; simp only [Set.mem_image, unitCube, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i; exact hy (finCongr hdim.symm i)
  · intro hx
    refine ⟨fun i => x ((finCongr hdim.symm).symm i), fun i => hx _, ?_⟩
    ext j; simp

theorem unitCube_isPolytope (d : ℕ) : IsPolytope (unitCube d) := by
  refine ⟨(Finset.univ : Finset (Fin d → Bool)).image (fun b i => if b i then (1 : ℝ) else 0), ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    let w : (Fin d → Bool) → ℝ := fun b => ∏ i : Fin d, if b i then x i else 1 - x i
    have hw_nn : ∀ b, 0 ≤ w b := fun b =>
      Finset.prod_nonneg fun i _ => by split_ifs; exact (hx i).1; linarith [(hx i).2]
    have hw_sum : ∑ b : Fin d → Bool, w b = 1 := by
      have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) => if t then x i else 1 - x i)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
        Finset.prod_const_one] at h
      exact h.symm
    have hw_pt : ∑ b : Fin d → Bool, w b • (fun i => if b i then (1 : ℝ) else 0) = x := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
      have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) =>
        (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1))
      have hL : (∏ i : Fin d, ∑ t : Bool,
          (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1)) = x j := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hL] at h; rw [h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← hw_pt]
    exact (convex_convexHull ℝ _).sum_mem (fun b _ => hw_nn b) hw_sum fun b _ =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  · refine convexHull_min ?_ (unitCube_isConvexBody d).1
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨b, _, rfl⟩ := hz
    intro i; dsimp only; split_ifs <;> simp

theorem unitCube_extremePoints_eq (d : ℕ) :
    (unitCube d).extremePoints ℝ =
      Set.range (fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else 0) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxK : x ∈ unitCube d := hx.1
    have hbin : ∀ i, x i = 0 ∨ x i = 1 := by
      intro i; by_contra h; push Not at h
      have h0 : 0 < x i := lt_of_le_of_ne (hxK i).1 (Ne.symm h.1)
      have h1 : x i < 1 := lt_of_le_of_ne (hxK i).2 h.2
      let ε := min (x i) (1 - x i)
      have hε : 0 < ε := lt_min h0 (sub_pos.mpr h1)
      let y := Function.update x i (x i + ε)
      let z := Function.update x i (x i - ε)
      have hy : y ∈ unitCube d := by
        intro j; dsimp [y]; by_cases hj : j = i
        · subst hj; simp
          exact ⟨by linarith [min_le_left (x j) (1 - x j)], by linarith [min_le_right (x j) (1 - x j)]⟩
        · simp [hj]; exact hxK j
      have hz : z ∈ unitCube d := by
        intro j; dsimp [z]; by_cases hj : j = i
        · subst hj; simp
          exact ⟨by linarith [min_le_left (x j) (1 - x j)], by linarith [min_le_right (x j) (1 - x j)]⟩
        · simp [hj]; exact hxK j
      have hseg : x ∈ openSegment ℝ y z := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j; dsimp [y, z]; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]; ring
      have hi := congr_fun (hx.2 hy hz hseg) i
      simp [y] at hi; linarith
    refine ⟨fun i => decide (x i = 1), ?_⟩
    ext i
    rcases hbin i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro _ ⟨b, rfl⟩
    refine ⟨fun i => by dsimp only; split_ifs <;> simp, ?_⟩
    intro x hx y hy hmem
    obtain ⟨a, c, ha, hc, hac, hcomb⟩ := hmem
    ext i
    have hi := congr_fun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hx0 := (hx i).1; have hx1 := (hx i).2
    have hy0 := (hy i).1; have hy1 := (hy i).2
    by_cases hbi : b i = true
    · simp [hbi] at hi ⊢; nlinarith
    · simp [hbi] at hi ⊢; nlinarith

theorem unitCube_illuminationNumber {d : ℕ} (hd : 1 ≤ d) :
    illuminationNumber (unitCube d) = 2 ^ d := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simp; omega
  rw [← minLights_extremePoints_eq_illuminationNumber hdim (unitCube_isConvexBody d)
    (unitCube_isPolytope d)]
  let corner : (Fin d → Bool) → (Fin d → ℝ) := fun b i => if b i then 1 else 0
  let V : Finset (Fin d → ℝ) := Finset.univ.image corner
  have hVeq : (V : Set (Fin d → ℝ)) = (unitCube d).extremePoints ℝ := by
    rw [unitCube_extremePoints_eq]; ext x; simp [V, corner]
  have hVinj : Function.Injective corner := by
    intro b₁ b₂ h; ext i; have hi := congr_fun h i
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [corner, hb1, hb2] at hi ⊢
  have hVcard : V.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ hVinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  apply le_antisymm
  · let dir : (Fin d → Bool) → (Fin d → ℝ) := fun b i => if b i then -1 else 1
    let D : Finset (Fin d → ℝ) := Finset.univ.image dir
    have hDcard : D.card ≤ 2 ^ d :=
      Finset.card_image_le.trans (by simp [Fintype.card_bool, Fintype.card_fin])
    refine (minLights_le_of_illuminatesSet (U := D) ?_).trans hDcard
    intro x hx
    rw [unitCube_extremePoints_eq] at hx
    obtain ⟨b, rfl⟩ := hx
    refine ⟨dir b, Finset.mem_image_of_mem _ (Finset.mem_univ b), ?_, 1 / 2, by norm_num, ?_⟩
    · intro h0
      have := congr_fun h0 ⟨0, hd⟩
      dsimp [dir] at this; split_ifs at this <;> norm_num at this
    · have hpi : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
        ext z; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      rw [hpi, interior_pi_set Set.finite_univ]
      intro i _; dsimp [dir]; rw [interior_Icc]
      cases hb : b i <;> simp <;> norm_num
  · rw [← hVeq, ← hVcard]
    refine card_le_minLights_of_pairwise_antipodal hdim (unitCube_isConvexBody d)
      (by rw [hVeq]; exact extremePoints_subset) ?_
    intro x hx y hy hxy
    rw [← Finset.mem_coe, hVeq, unitCube_extremePoints_eq] at hx hy
    obtain ⟨bx, rfl⟩ := hx; obtain ⟨by_, rfl⟩ := hy
    have hdiff : ∃ i, bx i ≠ by_ i := by
      by_contra hall; push Not at hall
      exact hxy (funext fun i => by dsimp only; rw [hall i])
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨fun j => by dsimp only; split_ifs <;> simp,
      fun j => by dsimp only; split_ifs <;> simp, ?_⟩
    cases hbx : bx i <;> cases hby : by_ i
    · exact absurd (hbx.trans hby.symm) hi
    · exact ⟨LinearMap.proj i, by simp [hbx, hby], fun z hz => by simp [hbx, hby]; exact hz i⟩
    · exact ⟨-LinearMap.proj i, by simp [hbx, hby], fun z hz => by
        simp [hbx, hby]; exact ⟨(hz i).2, (hz i).1⟩⟩
    · exact absurd (hbx.trans hby.symm) hi

theorem IsParallelotope.isConvexBody [FiniteDimensional ℝ E] {K : Set E}
    (h : IsParallelotope K) : IsConvexBody K := by
  obtain ⟨e, rfl⟩ := h
  exact (unitCube_isConvexBody _).affineEquiv e

theorem IsParallelotope.isPolytope [FiniteDimensional ℝ E] {K : Set E}
    (h : IsParallelotope K) : IsPolytope K := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨S, hS⟩ := unitCube_isPolytope (Module.finrank ℝ E)
  refine ⟨S.image e, ?_⟩
  rw [Finset.coe_image, hS]
  exact e.toAffineMap.image_convexHull (S : Set _)

theorem IsParallelotope.illuminationNumber [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (h : IsParallelotope K) :
    CubeIllumination.illuminationNumber K = 2 ^ Module.finrank ℝ E := by
  obtain ⟨e, rfl⟩ := h
  rw [illuminationNumber_affineEquiv e, unitCube_illuminationNumber hdim]

end PolytopeAndUnitCube

section NonVacuousWitnesses

/-- Non-vacuous witness: `[0, 1]^2` is a combinatorial 2-cube, a normalized anti-blocking body,
a parallelotope, satisfies the ordinary Hadwiger assertion, and has `I([0, 1]^2) = 4`. -/
theorem witness_unitCube2 :
    IsCombinatorialCube (unitCube 2) ∧
    IsNormalizedAntiBlocking (unitCube 2) ∧
    IsParallelotope (unitCube 2) ∧
    OrdinaryHadwiger (unitCube 2) ∧
    illuminationNumber (unitCube 2) = 4 := by
  refine ⟨⟨unitCube_isPolytope 2, unitCube_isConvexBody 2, ⟨OrderIso.refl _⟩⟩,
    ⟨⟨unitCube_isConvexBody 2, fun x hx i => (hx i).1,
      fun x hx y hy i => ⟨(hy i).1, (hy i).2.trans (hx i).2⟩⟩,
      fun i => ⟨⟨fun _ => 1, fun _ => ⟨by norm_num, le_rfl⟩, rfl⟩, by
        rintro _ ⟨x, hx, rfl⟩; exact (hx i).2⟩⟩,
    unitCube_isParallelotope 2, ?_, ?_⟩
  · have hI : illuminationNumber (unitCube 2) = 2 ^ Module.finrank ℝ (Fin 2 → ℝ) := by
      simpa using unitCube_illuminationNumber (d := 2) (by norm_num)
    exact ⟨hI.le, ⟨fun _ => unitCube_isParallelotope 2, fun _ => hI⟩⟩
  · simpa using unitCube_illuminationNumber (d := 2) (by norm_num)

end NonVacuousWitnesses

end CubeIllumination
