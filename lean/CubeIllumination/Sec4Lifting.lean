-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic
public import CubeIllumination.Sec4Planar
import Mathlib.LinearAlgebra.Projection

/-!
# Section 4: Subspace-Normal Product-Cover Lifting and Applications

Proves:
- Lemma 4.1 (`lemma_4_1_uniform_tilt`): uniform tilt bound for compact `X ⊆ ∂K` and
  `I(K) ≤ I(A × Q) ≤ I(A) * I(Q)` under a surjective linear projection `π : E →ₗ[ℝ] F`
  with kernel `W = LinearMap.ker π` and `Q = π '' K`.
- Lemma 4.2 (`lemma_4_2_one_dir`): one non-opposing direction `I(K) ≤ 2 I(Q)` and
  parallelotope rigidity when `Q` is a parallelotope.
- Lemma 4.3 (`lemma_4_3_orthant_saving`): missing-corner orthant saving (`I(B) ≤ 2^r`,
  equality iff `B = [0, 1]^r`).
- Theorem 1.3 (`theorem_1_3_lifting`): subspace-normal product-cover lifting and Hadwiger transfer.
- Corollary 4.4 (`corollary_4_4_part1_minkowski`, `corollary_4_4_part2_chords`,
  `corollary_4_4_part3_zonotope_lift`): Minkowski sums, non-opposing chords, and
  tangential zonotope lifts.
-/

open Set Finset Filter Topology
open scoped Pointwise BigOperators Classical

@[expose] public section

namespace CubeIllumination

section Lifting

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Private geometric helpers for Section 4 -/

/-- Any nonzero outward normal at `x` pairs strictly negatively with any vector `v` such that
`x + s • v ∈ interior K` for some `s > 0` (also works when `v = 0`, showing `normalCone K x = {0}`
for interior points). -/
private lemma normalCone_apply_neg_of_ray_mem_interior
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} {x v : V} {s : ℝ} (hs : 0 < s) (hxs : x + s • v ∈ interior K)
    {ℓ : V →ₗ[ℝ] ℝ} (hℓ : ℓ ∈ normalCone K x) (hℓ0 : ℓ ≠ 0) : ℓ v < 0 := by
  obtain ⟨w, hw⟩ : ∃ w : V, ℓ w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hℓ0 (LinearMap.ext hall)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + s • v) hxs
  let w' : V := if 0 < ℓ w then w else -w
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

/-- At an interior point of `K`, the only functional in `normalCone K x` is `0`. -/
private lemma normalCone_eq_zero_of_mem_interior
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} {x : V} (hx : x ∈ interior K) {ℓ : V →ₗ[ℝ] ℝ} (hℓ : ℓ ∈ normalCone K x) :
    ℓ = 0 := by
  by_contra hℓ0
  have h := normalCone_apply_neg_of_ray_mem_interior (v := 0) (s := 1) one_pos
    (by simpa using hx) hℓ hℓ0
  rw [map_zero] at h
  exact lt_irrefl 0 h

/-- Every boundary point of a convex body admits a nonzero outward normal. -/
private lemma exists_nonzero_normalCone
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsConvexBody K) {x : V} (hx : x ∈ frontier K) :
    ∃ ℓ ∈ normalCone K x, ℓ ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hK.2.2
  have hv : x - p₀ ≠ 0 := fun h0 => hx.2 (sub_eq_zero.mp h0 ▸ hp₀)
  have hnot : ¬ Illuminates K (x - p₀) x := by
    rintro ⟨_, s, hs, hxs⟩
    have hseg : x ∈ openSegment ℝ p₀ (x + s • (x - p₀)) := by
      refine ⟨s / (1 + s), 1 / (1 + s), div_pos hs (by linarith), div_pos one_pos (by linarith),
        by field_simp [show (1 : ℝ) + s ≠ 0 by linarith]; ring, ?_⟩
      have hne : (1 : ℝ) + s ≠ 0 := by linarith
      rw [smul_add, smul_smul, smul_sub]
      calc (s / (1 + s)) • p₀ + ((1 / (1 + s)) • x + ((1 / (1 + s) * s) • x - (1 / (1 + s) * s) • p₀))
          = (1 / (1 + s) + 1 / (1 + s) * s) • x + (s / (1 + s) - 1 / (1 + s) * s) • p₀ := by
            rw [add_smul, sub_smul]; abel
        _ = (1 : ℝ) • x + (0 : ℝ) • p₀ := by
            congr 1
            · congr 1; field_simp [hne]
            · congr 1; field_simp [hne]; ring
        _ = x := by simp
    exact hx.2 (hK.1.interior.openSegment_subset hp₀ hxs hseg)
  rw [illuminates_iff_normalCone hK hx hv] at hnot
  push Not at hnot
  obtain ⟨ℓ, hℓ, hℓ0, _⟩ := hnot
  exact ⟨ℓ, hℓ, hℓ0⟩

omit [FiniteDimensional ℝ E] in
/-- A surjective linear map between finite-dimensional real normed spaces is open. -/
private lemma linearMap_isOpenMap_of_surjective
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π) : IsOpenMap π := by
  obtain ⟨σ, hπσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxU, rfl⟩
  let g : F → E := fun z => x + σ (z - π x)
  have hg_cont : Continuous g :=
    continuous_const.add (σ.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have hg_x : g (π x) = x := by simp [g]
  have hopen : IsOpen (g ⁻¹' U) := hU.preimage hg_cont
  refine Filter.mem_of_superset (hopen.mem_nhds (by simpa [hg_x] using hxU)) fun z hz => ?_
  refine ⟨g z, hz, ?_⟩
  dsimp [g]
  rw [map_add, show π (σ (z - π x)) = z - π x from LinearMap.congr_fun hπσ (z - π x)]
  abel

/-- Surjective linear image of a convex body is a convex body. -/
private lemma IsConvexBody.linear_image_of_surjective
    {K : Set E} (hK : IsConvexBody K) (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π) :
    IsConvexBody (π '' K) := by
  refine ⟨hK.1.linear_image π, hK.2.1.image π.continuous_of_finiteDimensional, ?_⟩
  obtain ⟨p, hp⟩ := hK.2.2
  have hopen := linearMap_isOpenMap_of_surjective π hπ (interior K) isOpen_interior
  exact ⟨π p, interior_maximal (Set.image_mono interior_subset) hopen ⟨p, hp, rfl⟩⟩

/-- Every convex body in a positive-dimensional finite-dimensional space has nonempty frontier. -/
private lemma IsConvexBody.frontier_nonempty
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : 0 < Module.finrank ℝ V) {K : Set V} (hK : IsConvexBody K) :
    (frontier K).Nonempty := by
  have hne : ∃ v : V, v ≠ 0 := by
    by_contra hall; push Not at hall
    have : Subsingleton V := subsingleton_iff.mpr fun a b => by rw [hall a, hall b]
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := V)
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨p, hp⟩ := hK.2.2
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ K}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hK.2.1.isBounded.subset_closedBall p
    refine ⟨R / ‖v‖, fun t ht => ?_⟩
    have hmem := hR ht.2
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1] at hmem
    exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hmem
  let t₀ : ℝ := sSup S
  have ht0_nn : 0 ≤ t₀ := le_csSup hS_bdd ⟨le_rfl, by simpa using interior_subset hp⟩
  have hS_closed : IsClosed S :=
    (isClosed_Ici (a := (0 : ℝ))).inter
      (hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have ht0_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  refine ⟨p + t₀ • v, ?_⟩
  rw [hK.frontier_eq_sdiff]
  refine ⟨ht0_mem.2, fun hint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (p + t₀ • v) hint
  let δ : ℝ := r / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv))
  have hmem : p + (t₀ + δ) • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    have : δ * ‖v‖ = r / 2 := by dsimp [δ]; field_simp [norm_ne_zero_iff.mpr hv]
    rw [this]; exact half_lt_self hr
  have hle : t₀ + δ ≤ t₀ := le_csSup hS_bdd ⟨by linarith, hmem⟩
  linarith

/-- Product illumination upper bound: `I(A × Q) ≤ I(A) * I(Q)`. -/
private lemma illuminationNumber_prod_le
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (h1 : 0 < Module.finrank ℝ V₁) (h2 : 0 < Module.finrank ℝ V₂)
    {A : Set V₁} (hA : IsConvexBody A) {Q : Set V₂} (hQ : IsConvexBody Q) :
    illuminationNumber (A ×ˢ Q) ≤ illuminationNumber A * illuminationNumber Q := by
  obtain ⟨DA, hDA_card, hDA⟩ := exists_minLights_attained h1 hA hA.frontier_subset
  obtain ⟨DQ, hDQ_card, hDQ⟩ := exists_minLights_attained h2 hQ hQ.frontier_subset
  let DA' : Finset V₁ := DA.filter fun u => u ≠ 0
  let DQ' : Finset V₂ := DQ.filter fun v => v ≠ 0
  have hDA'_ne : DA'.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA.frontier_nonempty h1
    obtain ⟨u, hu, huill⟩ := hDA a₀ ha₀
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, huill.1⟩⟩
  have hDQ'_ne : DQ'.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hQ.frontier_nonempty h2
    obtain ⟨v, hv, hvill⟩ := hDQ q₀ hq₀
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvill.1⟩⟩
  have hDA'_all : IlluminatesSet A DA' A := by
    intro a ha
    by_cases haint : a ∈ interior A
    · obtain ⟨u, hu⟩ := hDA'_ne
      exact ⟨u, hu, illuminates_of_mem_interior (Finset.mem_filter.mp hu).2 haint⟩
    · have haF : a ∈ frontier A := by rw [hA.frontier_eq_sdiff]; exact ⟨ha, haint⟩
      obtain ⟨u, hu, huill⟩ := hDA a haF
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, huill.1⟩, huill⟩
  have hDQ'_all : IlluminatesSet Q DQ' Q := by
    intro q hq
    by_cases hqint : q ∈ interior Q
    · obtain ⟨v, hv⟩ := hDQ'_ne
      exact ⟨v, hv, illuminates_of_mem_interior (Finset.mem_filter.mp hv).2 hqint⟩
    · have hqF : q ∈ frontier Q := by rw [hQ.frontier_eq_sdiff]; exact ⟨hq, hqint⟩
      obtain ⟨v, hv, hvill⟩ := hDQ q hqF
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvill.1⟩, hvill⟩
  have hill : IlluminatesSet (A ×ˢ Q) (DA' ×ˢ DQ') (frontier (A ×ˢ Q)) := by
    intro p hp
    have hpAQ : p ∈ A ×ˢ Q := (hA.prod hQ).frontier_subset hp
    obtain ⟨u, hu, hu_ne, s₁, hs₁, h1'⟩ := hDA'_all p.1 hpAQ.1
    obtain ⟨v, hv, _hv_ne, s₂, hs₂, h2'⟩ := hDQ'_all p.2 hpAQ.2
    let s := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    refine ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_, s, hs, ?_⟩
    · intro h0; exact hu_ne (congr_arg Prod.fst h0)
    · rw [interior_prod_eq]
      exact ⟨Illuminates.mono hA.1 hpAQ.1 hs₁ h1' hs (min_le_left _ _),
        Illuminates.mono hQ.1 hpAQ.2 hs₂ h2' hs (min_le_right _ _)⟩
  calc illuminationNumber (A ×ˢ Q)
      ≤ (DA' ×ˢ DQ').card := minLights_le_of_illuminatesSet hill
    _ = DA'.card * DQ'.card := Finset.card_product DA' DQ'
    _ ≤ DA.card * DQ.card := Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    _ = illuminationNumber A * illuminationNumber Q := by
      unfold illuminationNumber; rw [hDA_card, hDQ_card]

/-- Lemma 4.1 (Uniform tilt):
Let `K ⊆ E` be a convex body, `π : E →ₗ[ℝ] F` a surjective linear map with kernel
`W = LinearMap.ker π` satisfying `0 < dim W < dim E`, `Q = π '' K`, and `A ⊆ W` a convex body
satisfying `SubspaceNormalLift K W A`.
Then `Q` is a convex body in `F`, `I(K) ≤ I(A ×ˢ Q) ≤ I(A) * I(Q)`, and for any linear
splitting `σ : F →ₗ[ℝ] E` (`π ∘ σ = id`), compact `X ⊆ frontier K`, witness map `a : E → W`,
and finite `D : Finset (W × F)` illuminating `closure {(a x, π x) : x ∈ X}` in `A ×ˢ Q`,
the tilted family `{u.1 + ε • σ v : (u, v) ∈ D}` illuminates `X` in `K` for all sufficiently
small `ε > 0`. -/
theorem lemma_4_1_uniform_tilt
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
              IlluminatesSet K (D.image fun p => p.1.1 + ε • σ p.2) X := by
  intro W Q
  have hQ : IsConvexBody Q := hK.linear_image_of_surjective π hπ
  have htilt :
      ∀ (σ : F →ₗ[ℝ] E), π.comp σ = LinearMap.id →
        ∀ (X : Set E), X ⊆ frontier K → IsCompact X →
          ∀ (a : E → W),
            (∀ x ∈ X, a x ∈ A ∧ ∀ n ∈ normalCone K x, n.comp W.subtype ∈ normalCone A (a x)) →
            ∀ (D : Finset (W × F)),
              IlluminatesSet (A ×ˢ Q) D (closure ((fun x => (a x, π x)) '' X)) →
              ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
                IlluminatesSet K (D.image fun p => p.1.1 + ε • σ p.2) X := by
    intro σ hπσ X hXfr hXcomp a ha D hD
    by_contra hnot
    push Not at hnot
    have hstep : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < (1 : ℝ) / ((k : ℝ) + 1) ∧
        ∃ x ∈ X, ∀ p ∈ D, ¬ Illuminates K (p.1.1 + ε • σ p.2) x := by
      intro k
      obtain ⟨ε, hεpos, hεlt, hnotill⟩ := hnot ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
      unfold IlluminatesSet at hnotill
      push Not at hnotill
      obtain ⟨x, hxX, hxno⟩ := hnotill
      refine ⟨ε, hεpos, hεlt, x, hxX, fun p hp => ?_⟩
      exact hxno (p.1.1 + ε • σ p.2) (Finset.mem_image_of_mem _ hp)
    choose ε hεpos hεlt x hxX hxno using hstep
    have hpair_mem : ∀ k, (x k, a (x k)) ∈ X ×ˢ A := fun k => ⟨hxX k, (ha (x k) (hxX k)).1⟩
    obtain ⟨⟨x₀, a₀⟩, ⟨hx0X, ha0A⟩, φ, hφmono, hφtend⟩ :=
      (hXcomp.prod hA.2.1).tendsto_subseq hpair_mem
    have hx_tend : Tendsto (fun k => x (φ k)) atTop (nhds x₀) :=
      (continuous_fst.tendsto _).comp hφtend
    have ha_tend : Tendsto (fun k => a (x (φ k))) atTop (nhds a₀) :=
      (continuous_snd.tendsto _).comp hφtend
    have hπx_tend : Tendsto (fun k => π (x (φ k))) atTop (nhds (π x₀)) :=
      (π.continuous_of_finiteDimensional.tendsto _).comp hx_tend
    have hmem_cl : (a₀, π x₀) ∈ closure ((fun z => (a z, π z)) '' X) := by
      refine mem_closure_of_tendsto (ha_tend.prodMk_nhds hπx_tend) ?_
      exact Eventually.of_forall fun k => ⟨x (φ k), hxX (φ k), rfl⟩
    obtain ⟨⟨u, v⟩, huvD, huv_ne, s, hs, huv_int⟩ := hD (a₀, π x₀) hmem_cl
    rw [interior_prod_eq] at huv_int
    have hu_int : a₀ + s • u ∈ interior A := huv_int.1
    have hv_int : π x₀ + s • v ∈ interior Q := huv_int.2
    have hvec_ne : ∀ k, u.1 + ε (φ k) • σ v ≠ 0 := by
      intro k h0
      have hπ0 := congr_arg π h0
      rw [map_add, map_smul, map_zero, LinearMap.mem_ker.mp u.2, zero_add,
        show π (σ v) = v from LinearMap.congr_fun hπσ v] at hπ0
      have hv0 : v = 0 := (smul_eq_zero.mp hπ0).resolve_left (hεpos (φ k)).ne'
      rw [hv0, map_zero, smul_zero, add_zero] at h0
      have hu0 : u = 0 := Subtype.ext h0
      exact huv_ne (Prod.ext hu0 hv0)
    have hex_n : ∀ k, ∃ n : E →L[ℝ] ℝ, ‖n‖ = 1 ∧ n.toLinearMap ∈ normalCone K (x (φ k)) ∧
        0 ≤ n (u.1 + ε (φ k) • σ v) := by
      intro k
      have hno := hxno (φ k) (u, v) huvD
      rw [illuminates_iff_normalCone hK (hXfr (hxX (φ k))) (hvec_ne k)] at hno
      push Not at hno
      obtain ⟨ℓ, hℓ, hℓ0, hℓge⟩ := hno
      let f : E →L[ℝ] ℝ := ℓ.toContinuousLinearMap
      have hf0 : f ≠ 0 := fun h => hℓ0 (by ext z; exact congr_arg (fun g : E →L[ℝ] ℝ => g z) h)
      have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      refine ⟨‖f‖⁻¹ • f, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le), inv_mul_cancel₀ hfnorm.ne']
      · intro y hy
        change ‖f‖⁻¹ * ℓ y ≤ ‖f‖⁻¹ * ℓ (x (φ k))
        exact mul_le_mul_of_nonneg_left (hℓ y hy) (inv_nonneg.mpr hfnorm.le)
      · change 0 ≤ ‖f‖⁻¹ * ℓ (u.1 + ε (φ k) • σ v)
        exact mul_nonneg (inv_nonneg.mpr hfnorm.le) hℓge
    choose n hn_norm hn_cone hn_ge using hex_n
    obtain ⟨n₀, hn0_mem, ψ, hψmono, hn_tend⟩ :=
      (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).tendsto_subseq (fun k => by
        rw [Metric.mem_sphere, dist_zero_right]; exact hn_norm k)
    have hn0_norm : ‖n₀‖ = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hn0_mem; exact hn0_mem
    have hn0_ne : n₀.toLinearMap ≠ 0 := by
      intro h0
      have : n₀ = 0 := by ext z; exact congr_arg (fun g : E →ₗ[ℝ] ℝ => g z) h0
      rw [this, norm_zero] at hn0_norm; norm_num at hn0_norm
    have hφψ_mono : StrictMono (φ ∘ ψ) := hφmono.comp hψmono
    have hx_tend' : Tendsto (fun k => x (φ (ψ k))) atTop (nhds x₀) :=
      hx_tend.comp hψmono.tendsto_atTop
    have ha_tend' : Tendsto (fun k => a (x (φ (ψ k)))) atTop (nhds a₀) :=
      ha_tend.comp hψmono.tendsto_atTop
    have hε_tend : Tendsto (fun k => ε (φ (ψ k))) atTop (nhds 0) := by
      refine squeeze_zero (fun k => (hεpos _).le) (fun k => (hεlt _).le) ?_
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφψ_mono.tendsto_atTop
    have hev_a : ∀ᶠ k in atTop, a (x (φ (ψ k))) + s • u ∈ interior A := by
      have hcont : Continuous fun z : W => z + s • u := continuous_id.add continuous_const
      exact (isOpen_interior.preimage hcont).mem_nhds hu_int |> ha_tend'.eventually
    have hev_nu : ∀ᶠ k in atTop, n (ψ k) u.1 ≤ 0 := by
      filter_upwards [hev_a] with k hak
      have hres : (n (ψ k)).toLinearMap.comp W.subtype ∈ normalCone A (a (x (φ (ψ k)))) :=
        (ha (x (φ (ψ k))) (hxX (φ (ψ k)))).2 _ (hn_cone (ψ k))
      by_cases h0 : (n (ψ k)).toLinearMap.comp W.subtype = 0
      · have := congr_arg (fun g : W →ₗ[ℝ] ℝ => g u) h0
        simpa using this.le
      · exact (normalCone_apply_neg_of_ray_mem_interior hs hak hres h0).le
    have hev_nv : ∀ᶠ k in atTop, 0 ≤ n (ψ k) (σ v) := by
      filter_upwards [hev_nu] with k hku
      have hge := hn_ge (ψ k)
      rw [map_add, map_smul, smul_eq_mul] at hge
      have hpos := hεpos (φ (ψ k))
      nlinarith
    have hev_nulo : ∀ᶠ k in atTop, -(ε (φ (ψ k)) * n (ψ k) (σ v)) ≤ n (ψ k) u.1 := by
      filter_upwards with k
      have hge := hn_ge (ψ k)
      rw [map_add, map_smul, smul_eq_mul] at hge
      linarith
    have hn_eval : ∀ z : E, Tendsto (fun k => n (ψ k) z) atTop (nhds (n₀ z)) := fun z =>
      ((ContinuousLinearMap.apply ℝ ℝ z).continuous.tendsto n₀).comp hn_tend
    have hn_pair : Tendsto (fun k => n (ψ k) (x (φ (ψ k)))) atTop (nhds (n₀ x₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      have h1 := (Metric.tendsto_atTop.mp hx_tend') (ε' / 2) (half_pos hε')
      have h2 := (Metric.tendsto_atTop.mp (hn_eval x₀)) (ε' / 2) (half_pos hε')
      obtain ⟨N₁, hN₁⟩ := h1
      obtain ⟨N₂, hN₂⟩ := h2
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      have hk1 := hN₁ k (le_trans (le_max_left _ _) hk)
      have hk2 := hN₂ k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq] at hk2 ⊢
      rw [dist_eq_norm] at hk1
      have hsplit : n (ψ k) (x (φ (ψ k))) - n₀ x₀ =
          n (ψ k) (x (φ (ψ k)) - x₀) + (n (ψ k) x₀ - n₀ x₀) := by rw [map_sub]; ring
      rw [hsplit]
      have hbd : |n (ψ k) (x (φ (ψ k)) - x₀)| ≤ ‖x (φ (ψ k)) - x₀‖ := by
        simpa [hn_norm (ψ k)] using (n (ψ k)).le_opNorm (x (φ (ψ k)) - x₀)
      calc |n (ψ k) (x (φ (ψ k)) - x₀) + (n (ψ k) x₀ - n₀ x₀)|
          ≤ |n (ψ k) (x (φ (ψ k)) - x₀)| + |n (ψ k) x₀ - n₀ x₀| := abs_add_le _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add (lt_of_le_of_lt hbd hk1) hk2
        _ = ε' := add_halves ε'
    have hn_pair_a : Tendsto (fun k => n (ψ k) (a (x (φ (ψ k)))).1) atTop (nhds (n₀ a₀.1)) := by
      have hsub : Tendsto (fun k => (a (x (φ (ψ k)))).1) atTop (nhds a₀.1) :=
        (W.subtype.continuous_of_finiteDimensional.tendsto a₀).comp ha_tend'
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsub) (ε' / 2) (half_pos hε')
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hn_eval a₀.1)) (ε' / 2) (half_pos hε')
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      have hk1 := hN₁ k (le_trans (le_max_left _ _) hk)
      have hk2 := hN₂ k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq] at hk2 ⊢
      rw [dist_eq_norm] at hk1
      have hsplit : n (ψ k) (a (x (φ (ψ k)))).1 - n₀ a₀.1 =
          n (ψ k) ((a (x (φ (ψ k)))).1 - a₀.1) + (n (ψ k) a₀.1 - n₀ a₀.1) := by rw [map_sub]; ring
      rw [hsplit]
      have hbd : |n (ψ k) ((a (x (φ (ψ k)))).1 - a₀.1)| ≤ ‖(a (x (φ (ψ k)))).1 - a₀.1‖ := by
        simpa [hn_norm (ψ k)] using (n (ψ k)).le_opNorm ((a (x (φ (ψ k)))).1 - a₀.1)
      calc |n (ψ k) ((a (x (φ (ψ k)))).1 - a₀.1) + (n (ψ k) a₀.1 - n₀ a₀.1)|
          ≤ |n (ψ k) ((a (x (φ (ψ k)))).1 - a₀.1)| + |n (ψ k) a₀.1 - n₀ a₀.1| := abs_add_le _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add (lt_of_le_of_lt hbd hk1) hk2
        _ = ε' := add_halves ε'
    have hn0_K : n₀.toLinearMap ∈ normalCone K x₀ := fun y hy =>
      le_of_tendsto_of_tendsto (hn_eval y) hn_pair (Eventually.of_forall fun k => hn_cone (ψ k) y hy)
    have hn0_A : n₀.toLinearMap.comp W.subtype ∈ normalCone A a₀ := fun y hy =>
      le_of_tendsto_of_tendsto (hn_eval y.1) hn_pair_a
        (Eventually.of_forall fun k => (ha (x (φ (ψ k))) (hxX (φ (ψ k)))).2 _ (hn_cone (ψ k)) y hy)
    have hn0_u_le : n₀ u.1 ≤ 0 := le_of_tendsto (hn_eval u.1) hev_nu
    have hn0_u_ge : 0 ≤ n₀ u.1 := by
      have hmul : Tendsto (fun k => -(ε (φ (ψ k)) * n (ψ k) (σ v))) atTop (nhds 0) := by
        simpa using (hε_tend.mul (hn_eval (σ v))).neg
      exact le_of_tendsto_of_tendsto hmul (hn_eval u.1) hev_nulo
    have hn0_u : n₀ u.1 = 0 := le_antisymm hn0_u_le hn0_u_ge
    have hn0_v : 0 ≤ n₀ (σ v) := ge_of_tendsto (hn_eval (σ v)) hev_nv
    have hn0_W : n₀.toLinearMap.comp W.subtype = 0 := by
      by_contra hWne
      have hlt := normalCone_apply_neg_of_ray_mem_interior hs hu_int hn0_A hWne
      exact hlt.ne hn0_u
    let m : F →ₗ[ℝ] ℝ := n₀.toLinearMap.comp σ
    have hm_fac : ∀ z : E, n₀ z = m (π z) := by
      intro z
      have hker : z - σ (π z) ∈ W := by
        rw [LinearMap.mem_ker, map_sub, show π (σ (π z)) = π z from LinearMap.congr_fun hπσ (π z),
          sub_self]
      have h0 : n₀ (z - σ (π z)) = 0 := by
        have := congr_arg (fun g : W →ₗ[ℝ] ℝ => g ⟨z - σ (π z), hker⟩) hn0_W
        simpa using this
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hm_ne : m ≠ 0 := by
      intro h0
      apply hn0_ne
      ext z
      change n₀ z = 0
      rw [hm_fac z, h0]; rfl
    have hm_Q : m ∈ normalCone Q (π x₀) := by
      rintro _ ⟨y, hyK, rfl⟩
      rw [← hm_fac y, ← hm_fac x₀]
      exact hn0_K y hyK
    have hlt := normalCone_apply_neg_of_ray_mem_interior hs hv_int hm_Q hm_ne
    exact not_lt.mpr hn0_v hlt
  refine ⟨hQ, ?_, illuminationNumber_prod_le hWpos hFpos hA hQ, htilt⟩
  obtain ⟨σ, hπσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hAQ_dim : 1 ≤ Module.finrank ℝ (W × F) := by
    rw [Module.finrank_prod]; omega
  obtain ⟨D, hDcard, hD⟩ := exists_minLights_attained hAQ_dim (hA.prod hQ) (hA.prod hQ).frontier_subset
  let a : E → W := fun x =>
    if hx : x ∈ frontier K then Classical.choose (hlift x hx) else 0
  have ha_spec : ∀ x ∈ frontier K,
      a x ∈ A ∧ ∀ n ∈ normalCone K x, n.comp W.subtype ∈ normalCone A (a x) := by
    intro x hx
    dsimp [a]; simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec (hlift x hx)
  have hcl_sub : closure ((fun x => (a x, π x)) '' frontier K) ⊆ frontier (A ×ˢ Q) := by
    refine isClosed_frontier.closure_subset_iff.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [(hA.prod hQ).frontier_eq_sdiff, interior_prod_eq]
    refine ⟨⟨(ha_spec x hx).1, ⟨x, hK.frontier_subset hx, rfl⟩⟩, fun hint => ?_⟩
    obtain ⟨n, hnK, hn0⟩ := exists_nonzero_normalCone hK hx
    have hnW : n.comp W.subtype = 0 :=
      normalCone_eq_zero_of_mem_interior hint.1 ((ha_spec x hx).2 n hnK)
    let m : F →ₗ[ℝ] ℝ := n.comp σ
    have hm_fac : ∀ z : E, n z = m (π z) := by
      intro z
      have hker : z - σ (π z) ∈ W := by
        rw [LinearMap.mem_ker, map_sub, show π (σ (π z)) = π z from LinearMap.congr_fun hπσ (π z),
          sub_self]
      have h0 : n (z - σ (π z)) = 0 := by
        have := congr_arg (fun g : W →ₗ[ℝ] ℝ => g ⟨z - σ (π z), hker⟩) hnW
        simpa using this
      rw [map_sub, sub_eq_zero] at h0; exact h0
    have hm_Q : m ∈ normalCone Q (π x) := by
      rintro _ ⟨y, hyK, rfl⟩
      rw [← hm_fac y, ← hm_fac x]; exact hnK y hyK
    have hm0 : m = 0 := normalCone_eq_zero_of_mem_interior hint.2 hm_Q
    apply hn0; ext z; rw [hm_fac z, hm0]; rfl
  have hFcomp : IsCompact (frontier K) :=
    hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨ε₀, hε₀, hill⟩ := htilt σ hπσ (frontier K) Subset.rfl hFcomp a ha_spec D
    (fun p hp => hD p (hcl_sub hp))
  have hill' := hill (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  calc illuminationNumber K
      ≤ (D.image fun p => p.1.1 + (ε₀ / 2) • σ p.2).card := minLights_le_of_illuminatesSet hill'
    _ ≤ D.card := Finset.card_image_le
    _ = illuminationNumber (A ×ˢ Q) := hDcard

/-- Lemma 4.2 (One non-opposing direction and parallelotope rigidity):
Let `K ⊆ E` be a convex body (`dim E ≥ 2`), `e : E` satisfy `NonOpposingDir K e`,
and `π : E →ₗ[ℝ] F` be a surjective linear map with `LinearMap.ker π = Submodule.span ℝ {e}`,
with `Q = π '' K`.
1. `Q` is a convex body in `F`, `I(K) ≤ 2 * I(Q)`, and for any compact `X ⊆ frontier K`,
   splitting `σ`, and finite `D` serving `π '' X` in `Q`, `{±e + ε • σ v : v ∈ D}` illuminates
   `X` for small `ε > 0`.
2. If `Q` is a parallelotope, then `I(K) ≤ 2 ^ (dim E) - 1` unless `K` is a parallelotope. -/
theorem lemma_4_2_one_dir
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
      illuminationNumber K ≤ 2 ^ Module.finrank ℝ E - 1 ∨ IsParallelotope K) := by
  intro Q
  let W := LinearMap.ker π
  have heW : e ∈ W := by change e ∈ LinearMap.ker π; rw [hker]; exact Submodule.subset_span (Set.mem_singleton e)
  let eW : W := ⟨e, heW⟩
  have heW_ne : eW ≠ 0 := fun h => he.1 (congr_arg Subtype.val h)
  have hWdim : Module.finrank ℝ W = 1 := by
    change Module.finrank ℝ (LinearMap.ker π) = 1
    rw [hker]; exact finrank_span_singleton he.1
  have hWpos : 0 < Module.finrank ℝ W := by omega
  have hdim_sum : Module.finrank ℝ F + Module.finrank ℝ W = Module.finrank ℝ E := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at h
    exact h
  have hFpos : 0 < Module.finrank ℝ F := by omega
  have hw_span : ∀ w : W, ∃ r : ℝ, r • e = w.1 := fun w =>
    Submodule.mem_span_singleton.mp (by rw [← hker]; exact w.2)
  let φW : (Fin 1 → ℝ) ≃ₗ[ℝ] W :=
    { toFun := fun t => t 0 • eW
      map_add' := fun t₁ t₂ => by simp [add_smul]
      map_smul' := fun r t => by simp [mul_smul]
      invFun := fun w => fun _ => Classical.choose (hw_span w)
      left_inv := fun t => by
        ext i; fin_cases i
        have hspec : Classical.choose (hw_span (t 0 • eW)) • e = t 0 • e :=
          Classical.choose_spec (hw_span (t 0 • eW))
        have heq : (Classical.choose (hw_span (t 0 • eW)) - t 0) • e = 0 := by
          rw [sub_smul, sub_eq_zero]; exact hspec
        exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right he.1)
      right_inv := fun w => by
        apply Subtype.ext
        exact Classical.choose_spec (hw_span w) }
  let A : Set W := φW '' unitCube 1
  have hA_par : IsParallelotope A := by
    refine ⟨((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hWdim.symm)).trans φW).toAffineEquiv, ?_⟩
    ext w; simp only [A, Set.mem_image, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hWdim.symm)) u, fun i => hu _, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hWdim.symm)).symm t, fun i => ht _, ?_⟩
      simp only [LinearEquiv.apply_symm_apply]
  have hA_body : IsConvexBody A := hA_par.isConvexBody
  have hIA : illuminationNumber A = 2 := by
    have := hA_par.illuminationNumber hWpos
    simpa [hWdim] using this
  have h0A : (0 : W) ∈ A := ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp [φW]⟩
  have heWA : eW ∈ A := ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, by simp [φW]⟩
  have h0_ill : Illuminates A eW 0 := by
    refine ⟨heW_ne, 1 / 2, by norm_num, ?_⟩
    have hφ_int : interior A = φW '' interior (unitCube 1) :=
      ((affineEquivHomeo φW.toAffineEquiv).image_interior (unitCube 1)).symm
    rw [hφ_int]
    refine ⟨fun _ => 1 / 2, ?_, by simp [φW]⟩
    have hpi : unitCube 1 = Set.univ.pi (fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) := by
      ext z; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    rw [hpi, interior_pi_set Set.finite_univ]
    intro i _; dsimp only; rw [interior_Icc]; norm_num
  have heW_ill : Illuminates A (-eW) eW := by
    refine ⟨neg_ne_zero.mpr heW_ne, 1 / 2, by norm_num, ?_⟩
    have hφ_int : interior A = φW '' interior (unitCube 1) :=
      ((affineEquivHomeo φW.toAffineEquiv).image_interior (unitCube 1)).symm
    rw [hφ_int]
    refine ⟨fun _ => 1 / 2, ?_, ?_⟩
    · have hpi : unitCube 1 = Set.univ.pi (fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) := by
        ext z; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      rw [hpi, interior_pi_set Set.finite_univ]
      intro i _; dsimp only; rw [interior_Icc]; norm_num
    · simp only [φW, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [smul_neg, ← sub_eq_add_neg]; module
  let a : E → W := fun x => if ∃ n ∈ normalCone K x, 0 < n e then eW else 0
  have ha_mem : ∀ x, a x ∈ ({0, eW} : Set W) := fun x => by
    dsimp [a]; split_ifs <;> simp
  have ha_spec : ∀ x ∈ frontier K,
      a x ∈ A ∧ ∀ n ∈ normalCone K x, n.comp W.subtype ∈ normalCone A (a x) := by
    intro x hx
    dsimp [a]; split_ifs with hpos
    · refine ⟨heWA, fun n hn => ?_⟩
      obtain ⟨n₁, hn₁, hn₁pos⟩ := hpos
      have hne_nn : 0 ≤ n e := by
        by_contra hlt; push Not at hlt
        exact he.2 x hx n₁ hn₁ n hn ⟨hn₁pos, hlt⟩
      rintro _ ⟨t, ht, rfl⟩
      change n (t 0 • e) ≤ n e
      rw [map_smul, smul_eq_mul]
      have := (ht 0).2
      nlinarith
    · push Not at hpos
      refine ⟨h0A, fun n hn => ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      change n (t 0 • e) ≤ n 0
      rw [map_smul, map_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (ht 0).1 (hpos n hn)
  have hlift : SubspaceNormalLift K W A := fun x hx => ⟨a x, ha_spec x hx⟩
  obtain ⟨hQ, hIK_le, hIAQ_le, htilt⟩ := lemma_4_1_uniform_tilt hK π hπ hWpos hFpos hA_body hlift
  have hIK_2Q : illuminationNumber K ≤ 2 * illuminationNumber Q := by
    calc illuminationNumber K ≤ illuminationNumber (A ×ˢ Q) := hIK_le
      _ ≤ illuminationNumber A * illuminationNumber Q := hIAQ_le
      _ = 2 * illuminationNumber Q := by rw [hIA]
  have hpart1 : ∀ (σ : F →ₗ[ℝ] E), π.comp σ = LinearMap.id →
      ∀ (X : Set E), X ⊆ frontier K → IsCompact X →
        ∀ (D : Finset F), IlluminatesSet Q D (π '' X) →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            IlluminatesSet K
              (D.image (fun v => e + ε • σ v) ∪ D.image (fun v => -e + ε • σ v)) X := by
    intro σ hπσ X hXfr hXcomp D hD
    let D' : Finset (W × F) := D.image (fun v => (eW, v)) ∪ D.image (fun v => (-eW, v))
    have hcl : closure ((fun x => (a x, π x)) '' X) ⊆ ({0, eW} : Set W) ×ˢ (π '' X) := by
      have hclosed : IsClosed (({0, eW} : Set W) ×ˢ (π '' X)) :=
        ((Set.finite_singleton (0 : W)).union (Set.finite_singleton eW)).isClosed.prod
          (hXcomp.image π.continuous_of_finiteDimensional).isClosed
      refine hclosed.closure_subset_iff.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨ha_mem x, ⟨x, hx, rfl⟩⟩
    have hD' : IlluminatesSet (A ×ˢ Q) D' (closure ((fun x => (a x, π x)) '' X)) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hcl hp
      obtain ⟨v, hvD, _hv_ne, s₂, hs₂, hv_int⟩ := hD p.2 hp2
      have hqQ : p.2 ∈ Q := by
        obtain ⟨x, hxX, hxπ⟩ := hp2
        exact ⟨x, hK.frontier_subset (hXfr hxX), hxπ⟩
      rcases hp1 with hp1 | hp1
      · rcases h0_ill with ⟨_, s₁, hs₁, hu_int⟩
        let s := min s₁ s₂
        have hs : 0 < s := lt_min hs₁ hs₂
        refine ⟨(eW, v), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvD),
          fun h0 => heW_ne (congr_arg Prod.fst h0), s, hs, ?_⟩
        rw [interior_prod_eq]
        exact ⟨by simpa [hp1] using Illuminates.mono hA_body.1 h0A hs₁ hu_int hs (min_le_left _ _),
          Illuminates.mono hQ.1 hqQ hs₂ hv_int hs (min_le_right _ _)⟩
      · rcases heW_ill with ⟨_, s₁, hs₁, hu_int⟩
        have hp1' : p.1 = eW := Set.mem_singleton_iff.mp hp1
        let s := min s₁ s₂
        have hs : 0 < s := lt_min hs₁ hs₂
        refine ⟨(-eW, v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvD),
          fun h0 => neg_ne_zero.mpr heW_ne (congr_arg Prod.fst h0), s, hs, ?_⟩
        rw [interior_prod_eq]
        exact ⟨by simpa [hp1'] using Illuminates.mono hA_body.1 heWA hs₁ hu_int hs (min_le_left _ _),
          Illuminates.mono hQ.1 hqQ hs₂ hv_int hs (min_le_right _ _)⟩
    obtain ⟨ε₀, hε₀, hres⟩ := htilt σ hπσ X hXfr hXcomp a (fun x hx => ha_spec x (hXfr hx)) D' hD'
    refine ⟨ε₀, hε₀, fun ε hεpos hεlt => ?_⟩
    have hres' := hres ε hεpos hεlt
    have himg : D'.image (fun p => p.1.1 + ε • σ p.2) =
        D.image (fun v => e + ε • σ v) ∪ D.image (fun v => -e + ε • σ v) := by
      ext z
      simp only [D', Finset.image_union, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨p, ⟨v, hv, rfl⟩, rfl⟩ | ⟨p, ⟨v, hv, rfl⟩, rfl⟩)
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact Or.inl ⟨(eW, v), ⟨v, hv, rfl⟩, rfl⟩
        · exact Or.inr ⟨(-eW, v), ⟨v, hv, rfl⟩, rfl⟩
    rwa [himg] at hres'
  refine ⟨hQ, hIK_2Q, hpart1, fun hQpar => ?_⟩
  -- Part (2): parallelotope rigidity
  obtain ⟨σ, hπσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  obtain ⟨ψQ, hψQ⟩ := hQpar
  let k : ℕ := Module.finrank ℝ F
  have hk : 1 ≤ k := hFpos
  have hdim_eq : Module.finrank ℝ E = k + 1 := by omega
  let linΨ : ((Fin k → ℝ) × ℝ) →ₗ[ℝ] E :=
    (σ.comp ψQ.linear.toLinearMap).coprod (LinearMap.smulRight LinearMap.id e)
  have hlinΨ_inj : Function.Injective linΨ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, t⟩ h0
    have hπ0 := congr_arg π h0
    simp only [linΨ, LinearMap.coprod_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.smulRight_apply, map_add, map_smul, map_zero,
      LinearMap.mem_ker.mp heW, smul_zero, add_zero,
      show π (σ (ψQ.linear y)) = ψQ.linear y from LinearMap.congr_fun hπσ _] at hπ0
    have hy0 : y = 0 := ψQ.linear.injective (by simpa using hπ0)
    subst hy0
    simp only [linΨ, LinearMap.coprod_apply, map_zero, zero_add,
      LinearMap.smulRight_apply] at h0
    have ht0 : t = 0 := (smul_eq_zero.mp h0).resolve_right he.1
    exact Prod.ext rfl ht0
  have hlinΨ_bij : Function.Bijective linΨ := by
    refine ⟨hlinΨ_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hlinΨ_inj, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self, hdim_eq]
  let Ψ : ((Fin k → ℝ) × ℝ) ≃ᵃ[ℝ] E :=
    (LinearEquiv.ofBijective linΨ hlinΨ_bij).toAffineEquiv.trans
      (AffineEquiv.vaddConst ℝ (σ (ψQ 0)))
  have hΨ_apply : ∀ (y : Fin k → ℝ) (t : ℝ), Ψ (y, t) = σ (ψQ y) + t • e := by
    intro y t
    change (σ (ψQ.linear y) + t • e) + σ (ψQ 0) = σ (ψQ y) + t • e
    have hψ : ψQ y = ψQ.linear y + ψQ 0 := by
      have := ψQ.toAffineMap.map_vadd 0 y
      simpa [vadd_eq_add] using this
    rw [hψ, map_add]; abel
  have hπΨ : ∀ (y : Fin k → ℝ) (t : ℝ), π (Ψ (y, t)) = ψQ y := by
    intro y t
    rw [hΨ_apply, map_add, map_smul, LinearMap.mem_ker.mp heW, smul_zero, add_zero]
    exact LinearMap.congr_fun hπσ (ψQ y)
  let K' : Set ((Fin k → ℝ) × ℝ) := Ψ.symm '' K
  have hK' : IsConvexBody K' := hK.affineEquiv Ψ.symm
  have hK'_proj : Prod.fst '' K' = unitCube k := by
    ext y; constructor
    · rintro ⟨⟨y', t⟩, ⟨z, hzK, hz⟩, rfl⟩
      have hzeq : z = Ψ (y', t) := by rw [← hz, Ψ.apply_symm_apply]
      have hmem : ψQ y' ∈ Q := ⟨z, hzK, by rw [hzeq, hπΨ]⟩
      rw [← hψQ] at hmem
      exact (ψQ.injective.mem_set_image).mp hmem
    · intro hy
      have hmem : ψQ y ∈ Q := hψQ ▸ Set.mem_image_of_mem ψQ hy
      obtain ⟨z, hzK, hzπ⟩ := hmem
      refine ⟨Ψ.symm z, ⟨z, hzK, rfl⟩, ?_⟩
      have h1 := hπΨ (Ψ.symm z).1 (Ψ.symm z).2
      rw [Prod.mk.eta, Ψ.apply_symm_apply, hzπ] at h1
      exact ψQ.injective h1.symm
  let corner : (Fin k → Bool) → (Fin k → ℝ) := fun b i => if b i then 1 else 0
  have hcorner_mem : ∀ b, corner b ∈ unitCube k := fun b i => by
    dsimp [corner]; split_ifs <;> simp
  let fib : (Fin k → Bool) → Set ℝ := fun b => {t : ℝ | (corner b, t) ∈ K'}
  have hfib_comp : ∀ b, IsCompact (fib b) := fun b => by
    have heq : fib b = Prod.snd '' (K' ∩ ({corner b} ×ˢ Set.univ)) := by
      ext t; constructor
      · intro ht; exact ⟨(corner b, t), ⟨ht, Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
      · rintro ⟨⟨y, t'⟩, ⟨hK'm, hy, _⟩, rfl⟩
        have hy' : y = corner b := Set.mem_singleton_iff.mp hy
        rw [hy'] at hK'm; exact hK'm
    rw [heq]
    exact (hK'.2.1.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  have hfib_ne : ∀ b, (fib b).Nonempty := fun b => by
    have hmem : corner b ∈ Prod.fst '' K' := hK'_proj ▸ hcorner_mem b
    obtain ⟨⟨y, t⟩, hyt, hy⟩ := hmem
    dsimp only at hy
    rw [hy] at hyt
    exact ⟨t, hyt⟩
  let lo : (Fin k → Bool) → ℝ := fun b => sInf (fib b)
  let hi : (Fin k → Bool) → ℝ := fun b => sSup (fib b)
  have hlo_mem : ∀ b, lo b ∈ fib b := fun b => (hfib_comp b).sInf_mem (hfib_ne b)
  have hhi_mem : ∀ b, hi b ∈ fib b := fun b => (hfib_comp b).sSup_mem (hfib_ne b)
  have hlo_le_hi : ∀ b, lo b ≤ hi b := fun b =>
    le_csSup (hfib_comp b).bddAbove (hlo_mem b)
  have hfib_Icc : ∀ b, fib b = Set.Icc (lo b) (hi b) := fun b => by
    apply Set.Subset.antisymm
    · intro t ht
      exact ⟨csInf_le (hfib_comp b).bddBelow ht, le_csSup (hfib_comp b).bddAbove ht⟩
    · intro t ht
      have hconv : Convex ℝ (fib b) := by
        intro t₁ ht₁ t₂ ht₂ α β hα hβ hαβ
        have := hK'.1 ht₁ ht₂ hα hβ hαβ
        change (α • corner b + β • corner b, α * t₁ + β * t₂) ∈ K' at this
        rw [← add_smul, hαβ, one_smul] at this
        exact this
      exact hconv.ordConnected.out (hlo_mem b) (hhi_mem b) ht
  by_cases hcompat : ∃ b : Fin k → Bool, ∃ w : (Fin k → ℝ) × ℝ,
      Illuminates K' w (corner b, lo b) ∧ Illuminates K' w (corner b, hi b)
  · left
    obtain ⟨b₀, w, hw_lo, hw_hi⟩ := hcompat
    have hw_all : ∀ t ∈ fib b₀, Illuminates K' w (corner b₀, t) := by
      intro t ht
      rw [hfib_Icc] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt1
      · exact hw_lo
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · exact hw_hi
        · rcases hw_lo with ⟨hw_ne, s₁, hs₁, h1⟩
          rcases hw_hi with ⟨_, s₂, hs₂, h2⟩
          let s := min s₁ s₂
          have hs : 0 < s := lt_min hs₁ hs₂
          have h1' := Illuminates.mono hK'.1 (hlo_mem b₀) hs₁ h1 hs (min_le_left _ _)
          have h2' := Illuminates.mono hK'.1 (hhi_mem b₀) hs₂ h2 hs (min_le_right _ _)
          refine ⟨hw_ne, s, hs, ?_⟩
          have hseg : (corner b₀, t) + s • w ∈
              openSegment ℝ ((corner b₀, lo b₀) + s • w) ((corner b₀, hi b₀) + s • w) := by
            have hden : 0 < hi b₀ - lo b₀ := by linarith
            refine ⟨(hi b₀ - t) / (hi b₀ - lo b₀), (t - lo b₀) / (hi b₀ - lo b₀),
              div_pos (sub_pos.mpr hlt2) hden, div_pos (sub_pos.mpr hlt1) hden,
              by field_simp [hden.ne']; ring, ?_⟩
            apply Prod.ext
            · simp only [Prod.smul_mk, Prod.fst_add, smul_add]
              have hsum : (hi b₀ - t) / (hi b₀ - lo b₀) + (t - lo b₀) / (hi b₀ - lo b₀) = 1 := by
                field_simp [hden.ne']; ring
              calc ((hi b₀ - t) / (hi b₀ - lo b₀)) • corner b₀ +
                    ((hi b₀ - t) / (hi b₀ - lo b₀)) • (s • w.1) +
                    (((t - lo b₀) / (hi b₀ - lo b₀)) • corner b₀ +
                      ((t - lo b₀) / (hi b₀ - lo b₀)) • (s • w.1))
                  = ((hi b₀ - t) / (hi b₀ - lo b₀) + (t - lo b₀) / (hi b₀ - lo b₀)) • corner b₀ +
                    ((hi b₀ - t) / (hi b₀ - lo b₀) + (t - lo b₀) / (hi b₀ - lo b₀)) • (s • w.1) := by
                    rw [add_smul, add_smul]; abel
                _ = corner b₀ + s • w.1 := by rw [hsum, one_smul, one_smul]
            · simp only [Prod.snd_add]
              have h1e : ((hi b₀ - t) / (hi b₀ - lo b₀)) * (lo b₀ + s * w.2) +
                  ((t - lo b₀) / (hi b₀ - lo b₀)) * (hi b₀ + s * w.2) = t + s * w.2 := by
                field_simp [hden.ne']; ring
              exact h1e
          exact hK'.1.interior.openSegment_subset h1' h2' hseg
    let wE : E := Ψ.linear w
    let X : Set E := frontier K \ {z : E | Illuminates K wE z}
    have hXfr : X ⊆ frontier K := Set.sdiff_subset
    have hXcomp : IsCompact X :=
      (hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset).diff
        (isOpen_illuminated_points K wE)
    have hX_avoid : ψQ (corner b₀) ∉ π '' X := by
      rintro ⟨z, hzX, hzπ⟩
      have hzK' : Ψ.symm z ∈ K' := ⟨z, hK.frontier_subset hzX.1, rfl⟩
      have h1 := hπΨ (Ψ.symm z).1 (Ψ.symm z).2
      rw [Prod.mk.eta, Ψ.apply_symm_apply, hzπ] at h1
      have hfst : (Ψ.symm z).1 = corner b₀ := ψQ.injective h1.symm
      have ht_fib : (Ψ.symm z).2 ∈ fib b₀ := by
        change (corner b₀, (Ψ.symm z).2) ∈ K'; rw [← hfst]; exact hzK'
      have hill' : Illuminates K' w (Ψ.symm z) := by
        have := hw_all (Ψ.symm z).2 ht_fib
        rwa [← hfst] at this
      have hillK : Illuminates K wE z := by
        have := (illuminates_affineEquiv_iff Ψ w (Ψ.symm z)).mpr hill'
        have hΨK' : Ψ '' K' = K := by
          ext u; constructor
          · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩; simpa using hu'
          · intro hu; exact ⟨Ψ.symm u, ⟨u, hu, rfl⟩, Ψ.apply_symm_apply u⟩
        rwa [hΨK', Ψ.apply_symm_apply] at this
      exact hzX.2 hillK
    let dirB : (Fin k → Bool) → (Fin k → ℝ) := fun b i => if b i then -1 else 1
    let D : Finset F := (Finset.univ.erase b₀).image (fun b => ψQ.linear (dirB b))
    have hD_card : D.card ≤ 2 ^ k - 1 := by
      calc D.card ≤ (Finset.univ.erase b₀).card := Finset.card_image_le
        _ = (Finset.univ : Finset (Fin k → Bool)).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ b₀)
        _ = 2 ^ k - 1 := by simp [Fintype.card_bool, Fintype.card_fin]
    have hD_ill : IlluminatesSet Q D (π '' X) := by
      rintro _ ⟨z, hzX, rfl⟩
      have hzQ : π z ∈ Q := ⟨z, hK.frontier_subset hzX.1, rfl⟩
      rw [← hψQ] at hzQ
      obtain ⟨y, hycube, hyψ⟩ := hzQ
      have hy_ne : y ≠ corner b₀ := fun h => hX_avoid (by rw [← h, hyψ]; exact ⟨z, hzX, rfl⟩)
      obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ corner b₀ i := by
        by_contra hall; push Not at hall; exact hy_ne (funext hall)
      let b : Fin k → Bool := fun i =>
        if y i = 1 then true
        else if y i = 0 then false
        else !b₀ i
      have hb_ne : b ≠ b₀ := by
        intro heq
        have hi := congr_fun heq i₀
        dsimp [b] at hi
        by_cases h1 : y i₀ = 1
        · simp only [h1, ↓reduceIte] at hi
          exact hi₀ (by simp [corner, h1, ← hi])
        · simp only [h1, ↓reduceIte] at hi
          by_cases h0 : y i₀ = 0
          · simp only [h0, ↓reduceIte] at hi
            exact hi₀ (by simp [corner, h0, ← hi])
          · simp only [h0, ↓reduceIte] at hi
            cases hb0 : b₀ i₀ <;> simp [hb0] at hi
      have hy_ill : Illuminates (unitCube k) (dirB b) y := by
        have hdir_ne : dirB b ≠ 0 := by
          intro h0
          have := congr_fun h0 ⟨0, hk⟩
          dsimp [dirB] at this; split_ifs at this <;> norm_num at this
        have hpos_dist : ∀ i : Fin k, 0 < if b i then y i else 1 - y i := by
          intro i
          dsimp [b]
          by_cases h1 : y i = 1
          · simp [h1]
          · by_cases h0 : y i = 0
            · simp [h0]
            · have hlo' : 0 < y i := lt_of_le_of_ne (hycube i).1 (Ne.symm h0)
              have hhi' : y i < 1 := lt_of_le_of_ne (hycube i).2 h1
              simp [h1, h0]; split_ifs <;> linarith
        let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        let s : ℝ := (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin k => if b i then y i else 1 - y i)) / 2
        have hs_pos : 0 < s := by
          apply half_pos
          rw [Finset.lt_inf'_iff]
          intro i _; exact hpos_dist i
        have hs_le : ∀ i, s ≤ (if b i then y i else 1 - y i) / 2 := fun i =>
          div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) zero_le_two
        refine ⟨hdir_ne, s, hs_pos, ?_⟩
        have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
          ext u; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
        rw [hpi, interior_pi_set Set.finite_univ]
        intro i _; dsimp only; rw [interior_Icc]
        have hsi := hs_le i
        have hbi_pos := hpos_dist i
        have h01_lo : 0 ≤ y i := (hycube i).1
        have h01_hi : y i ≤ 1 := (hycube i).2
        dsimp [dirB]
        cases hbi : b i
        · simp [hbi] at hsi hbi_pos ⊢; constructor <;> linarith
        · simp [hbi] at hsi hbi_pos ⊢; constructor <;> linarith
      refine ⟨ψQ.linear (dirB b), Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b⟩), ?_⟩
      rw [← hyψ, ← hψQ]
      exact (illuminates_affineEquiv_iff ψQ (dirB b) y).mpr hy_ill
    obtain ⟨ε₀, hε₀, hill⟩ := hpart1 σ hπσ X hXfr hXcomp D hD_ill
    let D_tilt : Finset E :=
      D.image (fun v => e + (ε₀ / 2) • σ v) ∪ D.image (fun v => -e + (ε₀ / 2) • σ v)
    have hill_X := hill (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
    have hill_all : IlluminatesSet K (insert wE D_tilt) (frontier K) := by
      intro z hz
      by_cases hzw : Illuminates K wE z
      · exact ⟨wE, Finset.mem_insert_self _ _, hzw⟩
      · obtain ⟨u, hu, huill⟩ := hill_X z ⟨hz, hzw⟩
        exact ⟨u, Finset.mem_insert_of_mem hu, huill⟩
    calc illuminationNumber K
        ≤ (insert wE D_tilt).card := minLights_le_of_illuminatesSet hill_all
      _ ≤ D_tilt.card + 1 := Finset.card_insert_le _ _
      _ ≤ (D.image (fun v => e + (ε₀ / 2) • σ v)).card +
          (D.image (fun v => -e + (ε₀ / 2) • σ v)).card + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ D.card + D.card + 1 := by gcongr <;> exact Finset.card_image_le
      _ ≤ (2 ^ k - 1) + (2 ^ k - 1) + 1 := by omega
      _ = 2 ^ Module.finrank ℝ E - 1 := by
          rw [hdim_eq, pow_succ]
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          omega
  · right
    push Not at hcompat
    have hlt_fib : ∀ b, lo b < hi b := by
      intro b
      refine lt_of_le_of_ne (hlo_le_hi b) fun heq => ?_
      obtain ⟨p₀, hp₀⟩ := hK'.2.2
      by_cases hp : (corner b, lo b) = p₀
      · have hne : ((0 : Fin k → ℝ), (1 : ℝ)) ≠ 0 := by intro h0; simpa using congr_arg Prod.snd h0
        have hi0 := illuminates_of_mem_interior hne (hp ▸ hp₀)
        exact hcompat b _ hi0 (heq ▸ hi0)
      · have hi0 := illuminates_sub_of_mem_interior hp hp₀
        exact hcompat b _ hi0 (heq ▸ hi0)
    have hcorner_fr : ∀ b t, (corner b, t) ∈ K' → (corner b, t) ∈ frontier K' := by
      intro b t hmem
      rw [hK'.frontier_eq_sdiff]
      refine ⟨hmem, fun hint => ?_⟩
      have hfst_open : IsOpenMap (Prod.fst : (Fin k → ℝ) × ℝ → Fin k → ℝ) := isOpenMap_fst
      have hcb_int : corner b ∈ interior (unitCube k) := by
        rw [← hK'_proj]
        exact interior_maximal (Set.image_mono interior_subset) (hfst_open _ isOpen_interior)
          ⟨(corner b, t), hint, rfl⟩
      have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
        ext u; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      rw [hpi, interior_pi_set Set.finite_univ] at hcb_int
      have h0 := hcb_int ⟨0, hk⟩ (Set.mem_univ _)
      dsimp only at h0
      rw [interior_Icc] at h0
      dsimp [corner] at h0
      cases hb : b ⟨0, hk⟩ <;> simp [hb] at h0
    have hslab : ∀ b : Fin k → Bool, ∃ (β : (Fin k → ℝ) →ₗ[ℝ] ℝ) (m : ℝ),
        ∀ z ∈ K', β z.1 + m ≤ z.2 ∧ z.2 ≤ β z.1 + m + (hi b - lo b) := by
      intro b
      have hne : (corner b, lo b) ≠ (corner b, hi b) := fun h =>
        (hlt_fib b).ne (congr_arg Prod.snd h)
      have hnotcompat : ¬ AreCompatible K' (corner b, lo b) (corner b, hi b) := by
        rintro ⟨_, w, h1, h2⟩; exact hcompat b w h1 h2
      have hant : AreAntipodal K' (corner b, lo b) (corner b, hi b) :=
        (not_areCompatible_iff_areAntipodal hK' (hcorner_fr b _ (hlo_mem b))
          (hcorner_fr b _ (hhi_mem b)) hne).mp hnotcompat
      obtain ⟨_, _, ℓ, hℓlt, hℓbd⟩ := hant
      let c : ℝ := ℓ (0, 1)
      have hdecomp : ∀ (y : Fin k → ℝ) (t : ℝ), ℓ (y, t) = ℓ (y, 0) + c * t := by
        intro y t
        have hsplit : (y, t) = (y, 0) + t • ((0 : Fin k → ℝ), (1 : ℝ)) := by
          apply Prod.ext <;> simp
        conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
        ring
      have hc_pos : 0 < c := by
        rw [hdecomp (corner b) (lo b), hdecomp (corner b) (hi b)] at hℓlt
        have hmul : 0 < c * (hi b - lo b) := by rw [mul_sub]; linarith
        nlinarith [hlt_fib b]
      let β : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y => -(c⁻¹ * ℓ (y, 0))
          map_add' := fun y₁ y₂ => by
            have : (y₁ + y₂, (0 : ℝ)) = (y₁, 0) + (y₂, 0) := by apply Prod.ext <;> simp
            rw [this, map_add]; ring
          map_smul' := fun r y => by
            have : (r • y, (0 : ℝ)) = r • (y, (0 : ℝ)) := by
              apply Prod.ext
              · simp
              · simp
            rw [this, map_smul, smul_eq_mul]; simp only [RingHom.id_apply]; ring }
      let m : ℝ := lo b - β (corner b)
      refine ⟨β, m, fun ⟨y, t⟩ hyt => ?_⟩
      obtain ⟨h1, h2⟩ := hℓbd (y, t) hyt
      rw [hdecomp (corner b) (lo b), hdecomp y t] at h1
      rw [hdecomp y t, hdecomp (corner b) (hi b)] at h2
      have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
      have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_pos.le)
      have hc1 : c⁻¹ * (c * lo b) = lo b := by field_simp [hc_pos.ne']
      have hc2 : c⁻¹ * (c * hi b) = hi b := by field_simp [hc_pos.ne']
      have hct : c⁻¹ * (c * t) = t := by field_simp [hc_pos.ne']
      rw [mul_add, mul_add, hc1, hct] at h1'
      rw [mul_add, mul_add, hct, hc2] at h2'
      change -(c⁻¹ * ℓ (y, 0)) + (lo b - -(c⁻¹ * ℓ (corner b, 0))) ≤ t ∧
        t ≤ -(c⁻¹ * ℓ (y, 0)) + (lo b - -(c⁻¹ * ℓ (corner b, 0))) + (hi b - lo b)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨b₀, _, hb0_min⟩ := Finset.exists_min_image Finset.univ (fun b => hi b - lo b)
      Finset.univ_nonempty
    obtain ⟨β, m, hβ⟩ := hslab b₀
    let lam : ℝ := hi b₀ - lo b₀
    have hlam_pos : 0 < lam := sub_pos.mpr (hlt_fib b₀)
    have hcorner_eq : ∀ b : Fin k → Bool, lo b = β (corner b) + m ∧ hi b = β (corner b) + m + lam := by
      intro b
      have hlo_ge := (hβ (corner b, lo b) (hlo_mem b)).1
      have hhi_le := (hβ (corner b, hi b) (hhi_mem b)).2
      have hmin := hb0_min b (Finset.mem_univ b)
      exact ⟨by linarith, by linarith⟩
    have hK'_eq : K' = {p : (Fin k → ℝ) × ℝ |
        p.1 ∈ unitCube k ∧ β p.1 + m ≤ p.2 ∧ p.2 ≤ β p.1 + m + lam} := by
      ext ⟨y, t⟩; constructor
      · intro hyt
        exact ⟨hK'_proj ▸ ⟨(y, t), hyt, rfl⟩, hβ (y, t) hyt⟩
      · rintro ⟨hycube, hlo', hhi'⟩
        have hyhull : y ∈ convexHull ℝ ((unitCube k).extremePoints ℝ) := by
          rw [(unitCube_isPolytope k).convexHull_extremePoints]; exact hycube
        obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hyhull
        have hbot : (y, β y + m) ∈ K' := by
          have heq : (y, β y + m) = ∑ i, w i • (z i, β (z i) + m) := by
            apply Prod.ext
            · rw [Prod.fst_sum]; simpa using hsum.symm
            · simp only [Prod.snd_sum, Prod.smul_mk, smul_eq_mul]
              rw [← hsum, map_sum]
              simp only [map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                hw₁, one_mul]
          rw [heq]
          refine hK'.1.sum_mem (fun i _ => hw₀ i) hw₁ fun i _ => ?_
          have hzi := hz i
          rw [unitCube_extremePoints_eq] at hzi
          obtain ⟨b, hb⟩ := hzi
          rw [← hb]; change (corner b, β (corner b) + m) ∈ K'
          rw [← (hcorner_eq b).1]; exact hlo_mem b
        have htop : (y, β y + m + lam) ∈ K' := by
          have heq : (y, β y + m + lam) = ∑ i, w i • (z i, β (z i) + m + lam) := by
            apply Prod.ext
            · rw [Prod.fst_sum]; simpa using hsum.symm
            · simp only [Prod.snd_sum, Prod.smul_mk, smul_eq_mul]
              rw [← hsum, map_sum]
              simp only [map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                hw₁, one_mul]
          rw [heq]
          refine hK'.1.sum_mem (fun i _ => hw₀ i) hw₁ fun i _ => ?_
          have hzi := hz i
          rw [unitCube_extremePoints_eq] at hzi
          obtain ⟨b, hb⟩ := hzi
          rw [← hb]; change (corner b, β (corner b) + m + lam) ∈ K'
          rw [← (hcorner_eq b).2]; exact hhi_mem b
        let s : ℝ := (t - (β y + m)) / lam
        have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hlo') hlam_pos.le
        have hs1 : s ≤ 1 := (div_le_one hlam_pos).mpr (by linarith)
        have hcomb : (y, t) = (1 - s) • (y, β y + m) + s • (y, β y + m + lam) := by
          apply Prod.ext
          · simp only [Prod.smul_mk, Prod.fst_add, ← add_smul]; ring_nf; simp
          · simp only [Prod.smul_mk, Prod.snd_add, smul_eq_mul]
            have hmul : s * lam = t - (β y + m) := div_mul_cancel₀ _ hlam_pos.ne'
            linarith
        rw [hcomb]
        exact hK'.1 hbot htop (sub_nonneg.mpr hs1) hs0 (by ring)
    have hK'_par : IsParallelotope K' := by
      have hdim' : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = k + 1 := by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
      let eqvSplit : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] ((Fin k → ℝ) × ℝ) :=
        { toFun := fun u => (fun i : Fin k => u i.castSucc, u (Fin.last k))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2
          left_inv := fun u => by
            ext j; refine Fin.lastCases ?_ ?_ j
            · simp
            · intro i; simp
          right_inv := fun p => by
            apply Prod.ext
            · ext i; simp
            · simp }
      let eqvFin : (Fin (Module.finrank ℝ ((Fin k → ℝ) × ℝ)) → ℝ) ≃ₗ[ℝ] ((Fin k → ℝ) × ℝ) :=
        (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim'.symm)).trans eqvSplit
      let shearL : ((Fin k → ℝ) × ℝ) ≃ₗ[ℝ] ((Fin k → ℝ) × ℝ) :=
        { toFun := fun p => (p.1, β p.1 + lam * p.2)
          map_add' := fun p q => by apply Prod.ext <;> simp [map_add]; ring
          map_smul' := fun r p => by apply Prod.ext <;> simp [map_smul]; ring
          invFun := fun p => (p.1, (p.2 - β p.1) / lam)
          left_inv := fun p => by
            apply Prod.ext
            · rfl
            · dsimp only; field_simp [hlam_pos.ne']; ring
          right_inv := fun p => by
            apply Prod.ext
            · rfl
            · dsimp only; field_simp [hlam_pos.ne']; ring }
      let shearA : ((Fin k → ℝ) × ℝ) ≃ᵃ[ℝ] ((Fin k → ℝ) × ℝ) :=
        shearL.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ ((0 : Fin k → ℝ), m))
      refine ⟨eqvFin.toAffineEquiv.trans shearA, ?_⟩
      ext ⟨y, t⟩
      rw [hK'_eq]
      simp only [AffineEquiv.trans_apply, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, heq⟩
        have heq1 : (eqvFin u).1 = y := by simpa [shearA, shearL] using congr_arg Prod.fst heq
        have heq2 : β (eqvFin u).1 + lam * (eqvFin u).2 + m = t := by
          simpa [shearA, shearL] using congr_arg Prod.snd heq
        have hu1 : (eqvFin u).1 ∈ unitCube k := fun i => by
          change u ((finCongr hdim'.symm) i.castSucc) ∈ Set.Icc (0 : ℝ) 1
          exact hu _
        have hu2 : (eqvFin u).2 ∈ Set.Icc (0 : ℝ) 1 := by
          change u ((finCongr hdim'.symm) (Fin.last k)) ∈ Set.Icc (0 : ℝ) 1
          exact hu _
        rw [heq1] at hu1 heq2
        exact ⟨hu1, by nlinarith [hu2.1], by nlinarith [hu2.2]⟩
      · rintro ⟨hycube, hlo', hhi'⟩
        let s : ℝ := (t - (β y + m)) / lam
        have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hlo') hlam_pos.le, (div_le_one hlam_pos).mpr (by linarith)⟩
        refine ⟨eqvFin.symm (y, s), fun j => ?_, ?_⟩
        · change Fin.snoc (α := fun _ => ℝ) y s ((finCongr hdim'.symm).symm j) ∈ Set.Icc (0 : ℝ) 1
          generalize (finCongr hdim'.symm).symm j = idx
          refine Fin.lastCases ?_ ?_ idx
          · simpa using hs
          · intro i; simpa using hycube i
        · rw [LinearEquiv.coe_toAffineEquiv, eqvFin.apply_symm_apply]
          apply Prod.ext
          · simp [shearA, shearL]
          · change (β y + lam * s) + m = t
            have hmul : lam * s = t - (β y + m) := mul_div_cancel₀ _ hlam_pos.ne'
            linarith
    exact (isParallelotope_affineEquiv_iff Ψ.symm).mp hK'_par

/-- Lemma 4.3 (Missing-corner orthant saving):
Let `B ⊆ [0, 1]^r` (`r ≥ 1`) be a compact convex body with coordinate bounding box `[0, 1]^r`.
Suppose that at every `x ∈ frontier B`, all outward normals in `normalCone B x` lie in a single
closed orthant (depending on `x`). Then `I(B) ≤ 2^r`, with equality iff `B = [0, 1]^r`. -/
theorem lemma_4_3_orthant_saving {r : ℕ} (hr : 1 ≤ r)
    {B : Set (Fin r → ℝ)} (hB : IsConvexBody B)
    (hsub : B ⊆ unitCube r)
    (hlo : ∀ i : Fin r, ∃ x ∈ B, x i = 0)
    (hhi : ∀ i : Fin r, ∃ x ∈ B, x i = 1)
    (horth : ∀ x ∈ frontier B, ∃ σ : Fin r → Bool, ∀ n ∈ normalCone B x, ∀ i : Fin r,
      if σ i then 0 ≤ n (Pi.single i 1) else n (Pi.single i 1) ≤ 0) :
    illuminationNumber B ≤ 2 ^ r ∧
    (illuminationNumber B = 2 ^ r ↔ B = unitCube r) := by
  have hlin_eval : ∀ (n : (Fin r → ℝ) →ₗ[ℝ] ℝ) (v : Fin r → ℝ),
      n v = ∑ i : Fin r, v i * n (Pi.single i 1) := by
    intro n v
    have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have horth_ill : ∀ {x : Fin r → ℝ} (hx : x ∈ frontier B) {σ : Fin r → Bool}
      (hσ : ∀ n ∈ normalCone B x, ∀ i : Fin r,
        if σ i then 0 ≤ n (Pi.single i 1) else n (Pi.single i 1) ≤ 0)
      {v : Fin r → ℝ} (hv_sign : ∀ i, if σ i then v i < 0 else 0 < v i),
      Illuminates B v x := by
    intro x hx σ hσ v hv_sign
    have hv_ne : v ≠ 0 := by
      intro h0
      have hi := hv_sign ⟨0, hr⟩
      have h0' : v ⟨0, hr⟩ = 0 := congr_fun h0 ⟨0, hr⟩
      rw [h0'] at hi; split_ifs at hi <;> linarith
    rw [illuminates_iff_normalCone hB hx hv_ne]
    intro n hn hn0
    rw [hlin_eval n v]
    have hterm_le : ∀ i : Fin r, v i * n (Pi.single i 1) ≤ 0 := by
      intro i
      have h1 := hσ n hn i
      have h2 := hv_sign i
      cases hsi : σ i
      · simp [hsi] at h1 h2; exact mul_nonpos_of_nonneg_of_nonpos h2.le h1
      · simp [hsi] at h1 h2; exact mul_nonpos_of_nonpos_of_nonneg h2.le h1
    have hex_lt : ∃ i : Fin r, v i * n (Pi.single i 1) < 0 := by
      have hex_ne : ∃ i : Fin r, n (Pi.single i 1) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hn0; apply LinearMap.ext; intro u; rw [hlin_eval n u]
        exact Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
      obtain ⟨i, hi⟩ := hex_ne
      refine ⟨i, ?_⟩
      have h1 := hσ n hn i
      have h2 := hv_sign i
      cases hsi : σ i
      · simp [hsi] at h1 h2
        exact mul_neg_of_pos_of_neg h2 (lt_of_le_of_ne h1 hi)
      · simp [hsi] at h1 h2
        exact mul_neg_of_neg_of_pos h2 (lt_of_le_of_ne h1 (Ne.symm hi))
    obtain ⟨i₀, hi₀⟩ := hex_lt
    calc ∑ i : Fin r, v i * n (Pi.single i 1)
        = v i₀ * n (Pi.single i₀ 1) + ∑ i ∈ Finset.univ.erase i₀, v i * n (Pi.single i 1) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      _ ≤ v i₀ * n (Pi.single i₀ 1) + 0 := by
          gcongr; exact Finset.sum_nonpos fun i _ => hterm_le i
      _ < 0 := by linarith
  have hle : illuminationNumber B ≤ 2 ^ r := by
    let dir : (Fin r → Bool) → (Fin r → ℝ) := fun σ i => if σ i then -1 else 1
    let D : Finset (Fin r → ℝ) := Finset.univ.image dir
    have hD_card : D.card ≤ 2 ^ r :=
      Finset.card_image_le.trans (by simp [Fintype.card_bool, Fintype.card_fin])
    refine (minLights_le_of_illuminatesSet (U := D) fun x hx => ?_).trans hD_card
    obtain ⟨σ, hσ⟩ := horth x hx
    refine ⟨dir σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ),
      horth_ill hx hσ fun i => ?_⟩
    dsimp [dir]; split_ifs <;> norm_num
  refine ⟨hle, ⟨?_, fun hEq => hEq ▸ unitCube_illuminationNumber hr⟩⟩
  intro hIeq
  by_contra hne
  have hmiss : ∃ c : Fin r → Bool, (fun i => if c i then (1 : ℝ) else 0) ∉ B := by
    by_contra hall; push Not at hall
    apply hne
    apply Set.Subset.antisymm hsub
    rw [← (unitCube_isPolytope r).convexHull_extremePoints]
    refine convexHull_min ?_ hB.1
    rw [unitCube_extremePoints_eq]
    rintro _ ⟨c, rfl⟩
    exact hall c
  obtain ⟨c, hc_miss⟩ := hmiss
  -- Reflect coordinates so the missing corner becomes (1, ..., 1)
  let reflL : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x i => if c i then x i else -x i
      map_add' := fun x y => by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      invFun := fun x i => if c i then x i else -x i
      left_inv := fun x => by
        ext i; change (if c i then (if c i then x i else -x i) else -(if c i then x i else -x i)) = x i
        split_ifs <;> ring
      right_inv := fun x => by
        ext i; change (if c i then (if c i then x i else -x i) else -(if c i then x i else -x i)) = x i
        split_ifs <;> ring }
  let reflA : (Fin r → ℝ) ≃ᵃ[ℝ] (Fin r → ℝ) :=
    reflL.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (fun i => if c i then (0 : ℝ) else 1))
  have hreflA : ∀ (x : Fin r → ℝ) (i : Fin r), reflA x i = if c i then x i else 1 - x i := by
    intro x i
    change (if c i then x i else -x i) + (if c i then (0 : ℝ) else 1) = if c i then x i else 1 - x i
    split_ifs <;> ring
  have hreflA_inv : ∀ x : Fin r → ℝ, reflA (reflA x) = x := by
    intro x; ext i; rw [hreflA, hreflA]; split_ifs <;> ring
  let B' : Set (Fin r → ℝ) := reflA '' B
  have hB' : IsConvexBody B' := hB.affineEquiv reflA
  have hB'_sub : B' ⊆ unitCube r := by
    rintro _ ⟨x, hxB, rfl⟩ i
    rw [hreflA]
    have hxi := hsub hxB i
    split_ifs <;> constructor <;> linarith [hxi.1, hxi.2]
  have hB'_hi : ∀ i : Fin r, ∃ y ∈ B', y i = 1 := by
    intro i
    cases hci : c i
    · obtain ⟨x, hxB, hxi⟩ := hlo i
      exact ⟨reflA x, ⟨x, hxB, rfl⟩, by rw [hreflA, hci]; simp [hxi]⟩
    · obtain ⟨x, hxB, hxi⟩ := hhi i
      exact ⟨reflA x, ⟨x, hxB, rfl⟩, by rw [hreflA, hci]; simp [hxi]⟩
  have hone_miss : (fun _ : Fin r => (1 : ℝ)) ∉ B' := by
    rintro ⟨x, hxB, hx1⟩
    apply hc_miss
    have hxeq : x = fun i => if c i then (1 : ℝ) else 0 := by
      ext i
      have hi := congr_fun hx1 i
      rw [hreflA] at hi
      cases hci : c i <;> simp [hci] at hi ⊢ <;> linarith
    rwa [← hxeq]
  have hB'_orth : ∀ y ∈ frontier B', ∃ σ : Fin r → Bool, ∀ n ∈ normalCone B' y, ∀ i : Fin r,
      if σ i then 0 ≤ n (Pi.single i 1) else n (Pi.single i 1) ≤ 0 := by
    intro y hy
    have hfr : frontier B' = reflA '' frontier B :=
      ((affineEquivHomeo reflA).image_frontier B).symm
    rw [hfr] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨σ, hσ⟩ := horth x hx
    refine ⟨fun i => if c i then σ i else !σ i, fun n hn i => ?_⟩
    have hn' : n.comp reflL.toLinearMap ∈ normalCone B x := by
      intro z hz
      have hle := hn (reflA z) ⟨z, hz, rfl⟩
      have hdiff : reflA z - reflA x = reflL (z - x) := by
        ext j; simp only [Pi.sub_apply, hreflA, reflL, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk]; split_ifs <;> ring
      have := sub_nonpos.mpr hle
      rw [← map_sub, hdiff, map_sub] at this
      rw [map_sub] at this
      change (n.comp reflL.toLinearMap) z - (n.comp reflL.toLinearMap) x ≤ 0 at this
      exact sub_nonpos.mp this
    have hpi : reflL (Pi.single i 1) = if c i then Pi.single i (1 : ℝ) else -(Pi.single i (1 : ℝ)) := by
      ext j; dsimp [reflL]; by_cases hj : j = i
      · subst hj; split_ifs <;> simp
      · split_ifs <;> simp [hj]
    have hspec := hσ (n.comp reflL.toLinearMap) hn' i
    change if σ i then 0 ≤ n (reflL (Pi.single i 1)) else n (reflL (Pi.single i 1)) ≤ 0 at hspec
    rw [hpi] at hspec
    cases hci : c i <;> cases hsi : σ i <;> simp [hci, hsi] at hspec ⊢ <;> linarith
  have hB'_orth_ill : ∀ {y : Fin r → ℝ} (hy : y ∈ frontier B') {σ : Fin r → Bool}
      (hσ : ∀ n ∈ normalCone B' y, ∀ i : Fin r,
        if σ i then 0 ≤ n (Pi.single i 1) else n (Pi.single i 1) ≤ 0)
      {v : Fin r → ℝ} (hv_sign : ∀ i, if σ i then v i < 0 else 0 < v i),
      Illuminates B' v y := by
    intro y hy σ hσ v hv_sign
    have hv_ne : v ≠ 0 := by
      intro h0
      have hi := hv_sign ⟨0, hr⟩
      have h0' : v ⟨0, hr⟩ = 0 := congr_fun h0 ⟨0, hr⟩
      rw [h0'] at hi; split_ifs at hi <;> linarith
    rw [illuminates_iff_normalCone hB' hy hv_ne]
    intro n hn hn0
    rw [hlin_eval n v]
    have hterm_le : ∀ i : Fin r, v i * n (Pi.single i 1) ≤ 0 := by
      intro i
      have h1 := hσ n hn i
      have h2 := hv_sign i
      cases hsi : σ i
      · simp [hsi] at h1 h2; exact mul_nonpos_of_nonneg_of_nonpos h2.le h1
      · simp [hsi] at h1 h2; exact mul_nonpos_of_nonpos_of_nonneg h2.le h1
    have hex_ne : ∃ i : Fin r, n (Pi.single i 1) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hn0; apply LinearMap.ext; intro u; rw [hlin_eval n u]
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
    obtain ⟨i₀, hi₀⟩ := hex_ne
    have hlt0 : v i₀ * n (Pi.single i₀ 1) < 0 := by
      have h1 := hσ n hn i₀
      have h2 := hv_sign i₀
      cases hsi : σ i₀
      · simp [hsi] at h1 h2; exact mul_neg_of_pos_of_neg h2 (lt_of_le_of_ne h1 hi₀)
      · simp [hsi] at h1 h2; exact mul_neg_of_neg_of_pos h2 (lt_of_le_of_ne h1 (Ne.symm hi₀))
    calc ∑ i : Fin r, v i * n (Pi.single i 1)
        = v i₀ * n (Pi.single i₀ 1) + ∑ i ∈ Finset.univ.erase i₀, v i * n (Pi.single i 1) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      _ ≤ v i₀ * n (Pi.single i₀ 1) + 0 := by
          gcongr; exact Finset.sum_nonpos fun i _ => hterm_le i
      _ < 0 := by linarith
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let g : (Fin r → ℝ) → ℝ := fun y =>
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin r => 1 - y i)
  have hg_cont : Continuous g := by
    have : ∀ (s : Finset (Fin r)) (hs : s.Nonempty),
        Continuous fun y : Fin r → ℝ => s.sup' hs (fun i => 1 - y i) := by
      intro s
      refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
      intro a s has ih _
      rcases s.eq_empty_or_nonempty with rfl | hne
      · have : (fun y : Fin r → ℝ => (insert a (∅ : Finset (Fin r))).sup' (Finset.insert_nonempty a ∅) (fun i => 1 - y i)) =
            fun y => 1 - y a := by ext y; simp
        rw [this]; fun_prop
      · have hfn : (fun y : Fin r → ℝ => (insert a s).sup' (Finset.insert_nonempty a s) (fun i => 1 - y i)) =
            fun y => max (1 - y a) (s.sup' hne (fun i => 1 - y i)) := by
          ext y; exact Finset.sup'_insert hne _
        rw [hfn]
        exact (by fun_prop : Continuous fun y : Fin r → ℝ => 1 - y a).max (ih hne)
    exact this Finset.univ Finset.univ_nonempty
  obtain ⟨y₀, hy0B', hy0_min⟩ := hB'.2.1.exists_isMinOn hB'.nonempty hg_cont.continuousOn
  let δ : ℝ := g y₀
  have hδ_pos : 0 < δ := by
    have hne1 : y₀ ≠ fun _ => 1 := fun h => hone_miss (h ▸ hy0B')
    obtain ⟨i, hi⟩ : ∃ i, y₀ i ≠ 1 := by
      by_contra hall; push Not at hall; exact hne1 (funext hall)
    have hlt : y₀ i < 1 := lt_of_le_of_ne (hB'_sub hy0B' i).2 hi
    exact lt_of_lt_of_le (sub_pos.mpr hlt) (Finset.le_sup' (fun j => 1 - y₀ j) (Finset.mem_univ i))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt : ε < δ := half_lt_self hδ_pos
  let dir' : (Fin r → Bool) → (Fin r → ℝ) := fun σ j =>
    if σ j then -1 else ε
  let allTrue : Fin r → Bool := fun _ => true
  let D' : Finset (Fin r → ℝ) := (Finset.univ.erase allTrue).image dir'
  have hD'_card : D'.card ≤ 2 ^ r - 1 := by
    calc D'.card ≤ (Finset.univ.erase allTrue).card := Finset.card_image_le
      _ = (Finset.univ : Finset (Fin r → Bool)).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ allTrue)
      _ = 2 ^ r - 1 := by simp [Fintype.card_bool, Fintype.card_fin]
  have hD'_ill : IlluminatesSet B' D' (frontier B') := by
    intro y hy
    obtain ⟨σ, hσ⟩ := hB'_orth y hy
    by_cases hσ_all : σ = allTrue
    · subst hσ_all
      have hgy : δ ≤ g y := hy0_min (hB'.frontier_subset hy)
      obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => 1 - y i)
      have h1my : δ ≤ 1 - y i₀ := by simpa [g, hi₀_eq] using hgy
      let σ₀ : Fin r → Bool := fun j => decide (j ≠ i₀)
      have hσ0_ne : σ₀ ≠ allTrue := by
        intro heq
        have := congr_fun heq i₀
        simp [σ₀, allTrue] at this
      refine ⟨dir' σ₀, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hσ0_ne, Finset.mem_univ _⟩), ?_⟩
      have hv_ne : dir' σ₀ ≠ 0 := by
        intro h0
        have := congr_fun h0 i₀
        simp [dir', σ₀] at this
        exact hε_pos.ne' this
      rw [illuminates_iff_normalCone hB' hy hv_ne]
      intro n hn hn0
      rw [hlin_eval n (dir' σ₀)]
      by_contra hnotlt; push Not at hnotlt
      have hnn : ∀ j : Fin r, 0 ≤ n (Pi.single j 1) := fun j => by
        simpa [allTrue] using hσ n hn j
      have hsum_eq : ∑ j : Fin r, dir' σ₀ j * n (Pi.single j 1) =
          ε * n (Pi.single i₀ 1) - ∑ j ∈ Finset.univ.erase i₀, n (Pi.single j 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have h1 : dir' σ₀ i₀ * n (Pi.single i₀ 1) = ε * n (Pi.single i₀ 1) := by
          simp [dir', σ₀]
        have h2 : ∑ j ∈ Finset.univ.erase i₀, dir' σ₀ j * n (Pi.single j 1) =
            -∑ j ∈ Finset.univ.erase i₀, n (Pi.single j 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne' : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [dir', σ₀, hne']
        rw [h1, h2]; ring
      rw [hsum_eq] at hnotlt
      have hni0_pos : 0 < n (Pi.single i₀ 1) := by
        refine lt_of_le_of_ne (hnn i₀) fun h0 => ?_
        rw [← h0, mul_zero, zero_sub] at hnotlt
        have hrest0 : ∑ j ∈ Finset.univ.erase i₀, n (Pi.single j 1) = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg fun j _ => hnn j)
        have hall0 : ∀ j : Fin r, n (Pi.single j 1) = 0 := by
          intro j
          by_cases hj : j = i₀
          · exact hj ▸ h0.symm
          · exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hrest0 j
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        apply hn0; apply LinearMap.ext; intro u; rw [hlin_eval n u]
        exact Finset.sum_eq_zero fun j _ => by rw [hall0 j, mul_zero]
      obtain ⟨z, hzB', hzi0⟩ := hB'_hi i₀
      have hnz : n z ≤ n y := hn z hzB'
      rw [hlin_eval n z, hlin_eval n y] at hnz
      have hsub_nn : 0 ≤ ∑ j : Fin r, (y j - z j) * n (Pi.single j 1) := by
        have : ∑ j : Fin r, (y j - z j) * n (Pi.single j 1) =
            ∑ j : Fin r, y j * n (Pi.single j 1) - ∑ j : Fin r, z j * n (Pi.single j 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsub_nn
      have hrest_le : ∑ j ∈ Finset.univ.erase i₀, (y j - z j) * n (Pi.single j 1) ≤
          ∑ j ∈ Finset.univ.erase i₀, n (Pi.single j 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hyj := (hB'_sub (hB'.frontier_subset hy) j).2
        have hzj := (hB'_sub hzB' j).1
        have hnj := hnn j
        nlinarith
      rw [hzi0] at hsub_nn
      nlinarith
    · refine ⟨dir' σ, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hσ_all, Finset.mem_univ σ⟩),
        hB'_orth_ill hy hσ fun i => ?_⟩
      dsimp [dir']; split_ifs <;> linarith
  have hIB' : illuminationNumber B' ≤ 2 ^ r - 1 :=
    (minLights_le_of_illuminatesSet hD'_ill).trans hD'_card
  rw [illuminationNumber_affineEquiv reflA] at hIB'
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  omega

/-- A single non-opposing quotient step transfers `OrdinaryHadwiger` upward. -/
private lemma ordinaryHadwiger_of_nonOpposing_step
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set V} (hK : IsConvexBody K) (hdim : 2 ≤ Module.finrank ℝ V)
    {e : V} (he : NonOpposingDir K e)
    (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = Submodule.span ℝ {e})
    (hQ : OrdinaryHadwiger (π '' K)) :
    OrdinaryHadwiger K := by
  obtain ⟨_, hIK_2Q, _, hrig⟩ := lemma_4_2_one_dir hK hdim he π hπ hker
  have hWdim : Module.finrank ℝ (LinearMap.ker π) = 1 := by
    rw [hker]; exact finrank_span_singleton he.1
  have hdim_eq : Module.finrank ℝ V = Module.finrank ℝ W + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, hWdim] at h
    omega
  have hdim1 : 1 ≤ Module.finrank ℝ V := by omega
  by_cases hQpar : IsParallelotope (π '' K)
  · rcases hrig hQpar with hlt | hKpar
    · have h2pos : 1 ≤ 2 ^ Module.finrank ℝ V := Nat.one_le_pow _ 2 (by norm_num)
      refine ⟨by omega, ⟨fun heq => by omega, fun hKpar => ?_⟩⟩
      have := hKpar.illuminationNumber hdim1
      omega
    · have hI := hKpar.illuminationNumber hdim1
      exact ⟨hI.le, ⟨fun _ => hKpar, fun _ => hI⟩⟩
  · have hQlt : illuminationNumber (π '' K) ≤ 2 ^ Module.finrank ℝ W - 1 := by
      have hle := hQ.1
      have hne : illuminationNumber (π '' K) ≠ 2 ^ Module.finrank ℝ W := fun heq =>
        hQpar (hQ.2.mp heq)
      omega
    have h2W : 1 ≤ 2 ^ Module.finrank ℝ W := Nat.one_le_pow _ 2 (by norm_num)
    have hIlt : illuminationNumber K < 2 ^ Module.finrank ℝ V := by
      rw [hdim_eq, pow_succ]; omega
    refine ⟨hIlt.le, ⟨fun heq => absurd heq hIlt.ne, fun hKpar => ?_⟩⟩
    have := hKpar.illuminationNumber hdim1
    omega

/-- Quotienting along a surjective linear map preserves `NonOpposingDir` for directions not in
the kernel. -/
private lemma nonOpposingDir_quotient
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set V} (hK : IsConvexBody K)
    (π : V →ₗ[ℝ] W) (hπ : Function.Surjective π)
    {v : V} (hv : NonOpposingDir K v) (hπv : π v ≠ 0) :
    NonOpposingDir (π '' K) (π v) := by
  have hQ : IsConvexBody (π '' K) := hK.linear_image_of_surjective π hπ
  refine ⟨hπv, fun q hq m₁ hm₁ m₂ hm₂ hcontra => ?_⟩
  have hqQ : q ∈ π '' K := hQ.frontier_subset hq
  obtain ⟨x, hxK, rfl⟩ := hqQ
  have hxfr : x ∈ frontier K := by
    rw [hK.frontier_eq_sdiff]
    refine ⟨hxK, fun hxint => hq.2 ?_⟩
    have hopen := linearMap_isOpenMap_of_surjective π hπ (interior K) isOpen_interior
    exact interior_maximal (Set.image_mono interior_subset) hopen ⟨x, hxint, rfl⟩
  have hm1' : m₁.comp π ∈ normalCone K x := fun y hy => hm₁ (π y) ⟨y, hy, rfl⟩
  have hm2' : m₂.comp π ∈ normalCone K x := fun y hy => hm₂ (π y) ⟨y, hy, rfl⟩
  exact hv.2 x hxfr (m₁.comp π) hm1' (m₂.comp π) hm2' hcontra

/-- Multi-step induction: `r` linearly independent non-opposing directions spanning `ker π`
transfer `OrdinaryHadwiger` from `π '' K` to `K`. -/
private lemma ordinaryHadwiger_of_nonOpposing_ind :
    ∀ (r : ℕ) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {K : Set V}, IsConvexBody K →
      ∀ (π : V →ₗ[ℝ] W), Function.Surjective π →
      0 < Module.finrank ℝ W →
      ∀ (e : Fin r → V), LinearIndependent ℝ e →
      LinearMap.ker π = Submodule.span ℝ (Set.range e) →
      (∀ i, NonOpposingDir K (e i)) →
      OrdinaryHadwiger (π '' K) →
      OrdinaryHadwiger K
  | 0, V, W, _, _, _, _, _, _, K, _, π, hπ, _, e, _, hker, _, hQ => by
      have hker0 : LinearMap.ker π = ⊥ := by
        rw [hker, Set.range_eq_empty, Submodule.span_empty]
      let eqv : V ≃ₗ[ℝ] W := LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hker0, hπ⟩
      exact (ordinaryHadwiger_affineEquiv_iff eqv.toAffineEquiv).mp hQ
  | r + 1, V, W, _, _, _, _, _, _, K, hK, π, hπ, hWpos, e, he_li, hker, he_no, hQ => by
      have he0_ne : e 0 ≠ 0 := he_li.ne_zero 0
      let S : Submodule ℝ V := Submodule.span ℝ {e 0}
      obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
      let p : V →ₗ[ℝ] T := LinearMap.linearProjOfIsCompl S T.subtype Subtype.val_injective (by simpa using hST.symm)
      have hp_left : ∀ t : T, p t.1 = t := fun t =>
        LinearMap.linearProjOfIsCompl_apply_left S T.subtype Subtype.val_injective (by simpa using hST.symm) t
      have hp_surj : Function.Surjective p := fun t => ⟨t.1, hp_left t⟩
      have hp_ker : LinearMap.ker p = S :=
        LinearMap.ker_linearProjOfIsCompl S T.subtype Subtype.val_injective (by simpa using hST.symm)
      have hp_self : ∀ v : V, v - (p v).1 ∈ S := fun v => by
        rw [← hp_ker, LinearMap.mem_ker, map_sub, hp_left (p v), sub_self]
      have hS_le_ker : S ≤ LinearMap.ker π := by
        rw [hker]; exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
      let π' : T →ₗ[ℝ] W := π.comp T.subtype
      have hπ'_fac : ∀ v : V, π' (p v) = π v := fun v => by
        have h0 : π (v - (p v).1) = 0 := LinearMap.mem_ker.mp (hS_le_ker (hp_self v))
        rw [map_sub, sub_eq_zero] at h0
        exact h0.symm
      have hπ'_surj : Function.Surjective π' := fun w => by
        obtain ⟨v, rfl⟩ := hπ w; exact ⟨p v, hπ'_fac v⟩
      have hπ'_img : π' '' (p '' K) = π '' K := by
        ext w; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (hπ'_fac v).symm⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨p v, ⟨v, hv, rfl⟩, hπ'_fac v⟩
      let e' : Fin r → T := fun i => p (e i.succ)
      have he'_li : LinearIndependent ℝ e' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hp0 : p (∑ i : Fin r, c i • e i.succ) = 0 := by
          rw [map_sum]; simpa [e'] using hc
        have hmemS : (∑ i : Fin r, c i • e i.succ) ∈ S := by
          rwa [← hp_ker]
        obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hmemS
        let cFull : Fin (r + 1) → ℝ := Fin.cons (-c₀) c
        have hcomb : ∑ j : Fin (r + 1), cFull j • e j = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [cFull, Fin.cons_zero, Fin.cons_succ, neg_smul]
          rw [hc₀]; abel
        have hall := Fintype.linearIndependent_iff.mp he_li cFull hcomb
        intro i; exact hall i.succ
      have hπ'_ker : LinearMap.ker π' = Submodule.span ℝ (Set.range e') := by
        apply le_antisymm
        · intro t ht
          have htker : t.1 ∈ LinearMap.ker π := ht
          rw [hker, Submodule.mem_span_range_iff_exists_fun] at htker
          obtain ⟨c, hc⟩ := htker
          have hpt : p t.1 = t := hp_left t
          rw [← hpt, ← hc, Fin.sum_univ_succ, map_add, map_smul, map_sum]
          have hp0 : p (e 0) = 0 := LinearMap.mem_ker.mp (hp_ker ▸ Submodule.subset_span rfl)
          rw [hp0, smul_zero, zero_add]
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨fun i => c i.succ, by simp [e']⟩
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          change π' (p (e i.succ)) = 0
          rw [hπ'_fac]
          exact LinearMap.mem_ker.mp (hker ▸ Submodule.subset_span ⟨i.succ, rfl⟩)
      have he'_no : ∀ i : Fin r, NonOpposingDir (p '' K) (e' i) := fun i =>
        nonOpposingDir_quotient hK p hp_surj (he_no i.succ) (he'_li.ne_zero i)
      have hOH_pK : OrdinaryHadwiger (p '' K) :=
        ordinaryHadwiger_of_nonOpposing_ind r (hK.linear_image_of_surjective p hp_surj)
          π' hπ'_surj hWpos e' he'_li hπ'_ker he'_no (hπ'_img.symm ▸ hQ)
      have hdimV : 2 ≤ Module.finrank ℝ V := by
        have h := LinearMap.finrank_range_add_finrank_ker π
        rw [LinearMap.range_eq_top.mpr hπ, finrank_top, hker,
          finrank_span_eq_card he_li, Fintype.card_fin] at h
        omega
      exact ordinaryHadwiger_of_nonOpposing_step hK hdimV (he_no 0) p hp_surj hp_ker hOH_pK

/-- Theorem 1.3 (Subspace-normal product-cover lifting):
Under `SubspaceNormalLift K (LinearMap.ker π) A` for a surjective linear projection
`π : E →ₗ[ℝ] F` with `0 < dim (ker π)` and `0 < dim F`, setting `Q = π '' K`:
1. `I(K) ≤ I(A ×ˢ Q) ≤ I(A) * I(Q)`.
2. If `A` and `Q` both satisfy `OrdinaryHadwiger`, then so does `K`. -/
theorem theorem_1_3_lifting
    {K : Set E} (hK : IsConvexBody K)
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hWpos : 0 < Module.finrank ℝ (LinearMap.ker π))
    (hFpos : 0 < Module.finrank ℝ F)
    {A : Set (LinearMap.ker π)} (hA : IsConvexBody A)
    (hlift : SubspaceNormalLift K (LinearMap.ker π) A) :
    let Q : Set F := π '' K
    illuminationNumber K ≤ illuminationNumber (A ×ˢ Q) ∧
    illuminationNumber (A ×ˢ Q) ≤ illuminationNumber A * illuminationNumber Q ∧
    (OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K) := by
  intro Q
  obtain ⟨_, h1, h2, _⟩ := lemma_4_1_uniform_tilt hK π hπ hWpos hFpos hA hlift
  refine ⟨h1, h2, fun hOHA hOHQ => ?_⟩
  let W := LinearMap.ker π
  have hdim_sum : Module.finrank ℝ F + Module.finrank ℝ W = Module.finrank ℝ E := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at h
    exact h
  have hdimE : 1 ≤ Module.finrank ℝ E := by omega
  by_cases hApar : IsParallelotope A
  · obtain ⟨φ, hφ⟩ := hApar
    let r : ℕ := Module.finrank ℝ W
    let e : Fin r → E := fun i => W.subtype (φ.linear (Pi.single i 1))
    have he_li : LinearIndependent ℝ e := by
      have h1 : LinearIndependent ℝ (fun i : Fin r => (Pi.single i (1 : ℝ) : Fin r → ℝ)) := by
        have h := (Pi.basisFun ℝ (Fin r)).linearIndependent
        convert h using 1; ext i; simp [Pi.basisFun_apply]
      have h2 := h1.map' φ.linear.toLinearMap (LinearEquiv.ker φ.linear)
      exact h2.map' W.subtype (Submodule.ker_subtype W)
    have hker : LinearMap.ker π = Submodule.span ℝ (Set.range e) := by
      apply le_antisymm
      · intro x hx
        have hxW : (⟨x, hx⟩ : W) = φ.linear (φ.linear.symm ⟨x, hx⟩) := by simp
        let c : Fin r → ℝ := φ.linear.symm ⟨x, hx⟩
        have hc : c = ∑ i : Fin r, c i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hx_eq : x = ∑ i : Fin r, c i • e i := by
          have h1 : x = W.subtype (φ.linear c) := congr_arg (fun w : W => w.1) hxW
          conv_lhs => rw [h1, hc, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul]
        rw [hx_eq, Submodule.mem_span_range_iff_exists_fun]
        exact ⟨c, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (φ.linear (Pi.single i 1)).2
    have he_no : ∀ i : Fin r, NonOpposingDir K (e i) := by
      intro i
      refine ⟨he_li.ne_zero i, fun x hx n₁ hn₁ n₂ hn₂ hcontra => ?_⟩
      obtain ⟨a, haA, ha_cone⟩ := hlift x hx
      rw [← hφ] at haA
      obtain ⟨u, hucube, rfl⟩ := haA
      have hm1 := ha_cone n₁ hn₁
      have hm2 := ha_cone n₂ hn₂
      have heval : ∀ (n : E →ₗ[ℝ] ℝ) (δ : ℝ),
          u + δ • Pi.single i (1 : ℝ) ∈ unitCube r →
          n.comp W.subtype ∈ normalCone A (φ u) → δ * n (e i) ≤ 0 := by
        intro n δ hmem hnA
        have hφmem : φ (u + δ • Pi.single i 1) ∈ A := hφ ▸ Set.mem_image_of_mem φ hmem
        have hle := hnA _ hφmem
        have hmap : φ (u + δ • Pi.single i 1) = φ u + δ • φ.linear (Pi.single i 1) := by
          have := φ.toAffineMap.map_vadd u (δ • Pi.single i 1)
          simpa [vadd_eq_add, map_smul, add_comm] using this
        rw [hmap, map_add, map_smul, smul_eq_mul] at hle
        change n (φ u).1 + δ * n (e i) ≤ n (φ u).1 at hle
        linarith
      by_cases hu0 : 0 < u i
      · have hmem : u + (-u i) • Pi.single i (1 : ℝ) ∈ unitCube r := by
          intro j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]; exact hucube j
        have h2 := heval n₂ (-u i) hmem hm2
        nlinarith [hcontra.2]
      · have hui0 : u i = 0 := le_antisymm (not_lt.mp hu0) (hucube i).1
        have hmem : u + (1 : ℝ) • Pi.single i (1 : ℝ) ∈ unitCube r := by
          intro j; by_cases hj : j = i
          · subst hj; simp [hui0]
          · simp [hj]; exact hucube j
        have h1 := heval n₁ 1 hmem hm1
        nlinarith [hcontra.1]
    exact ordinaryHadwiger_of_nonOpposing_ind r hK π hπ hFpos e he_li hker he_no hOHQ
  · have hAlt : illuminationNumber A < 2 ^ Module.finrank ℝ W :=
      lt_of_le_of_ne hOHA.1 fun heq => hApar (hOHA.2.mp heq)
    have hQle : illuminationNumber Q ≤ 2 ^ Module.finrank ℝ F := hOHQ.1
    have hIlt : illuminationNumber K < 2 ^ Module.finrank ℝ E := by
      calc illuminationNumber K ≤ illuminationNumber A * illuminationNumber Q := h1.trans h2
        _ ≤ (2 ^ Module.finrank ℝ W - 1) * 2 ^ Module.finrank ℝ F :=
            Nat.mul_le_mul (Nat.le_sub_one_of_lt hAlt) hQle
        _ < 2 ^ Module.finrank ℝ W * 2 ^ Module.finrank ℝ F := by
            have h2W : 1 ≤ 2 ^ Module.finrank ℝ W := Nat.one_le_pow _ 2 (by norm_num)
            have h2F : 0 < 2 ^ Module.finrank ℝ F := Nat.pos_of_ne_zero (by positivity)
            exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt h2W one_pos) h2F
        _ = 2 ^ Module.finrank ℝ E := by rw [← pow_add, add_comm, hdim_sum]
    refine ⟨hIlt.le, ⟨fun heq => absurd heq hIlt.ne, fun hKpar => ?_⟩⟩
    have := hKpar.illuminationNumber hdimE
    omega

/-- Corollary 4.4(1) (Minkowski sums):
If `K = ((LinearMap.ker π).subtype '' A) + B` is a convex body with `A ⊆ ker π` a convex body
and `B ⊆ E` compact convex (`0 < dim (ker π)`, `0 < dim F`), then `SubspaceNormalLift K (ker π) A`
holds, `I(K) ≤ I(A ×ˢ (π '' B)) ≤ I(A) * I(π '' B)`, and `OrdinaryHadwiger A →
OrdinaryHadwiger (π '' B) → OrdinaryHadwiger K`. -/
theorem corollary_4_4_part1_minkowski
    (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    (hWpos : 0 < Module.finrank ℝ (LinearMap.ker π))
    (hFpos : 0 < Module.finrank ℝ F)
    {A : Set (LinearMap.ker π)} (hA : IsConvexBody A)
    {B : Set E} (_hBcomp : IsCompact B) (_hBconv : Convex ℝ B) (_hBne : B.Nonempty)
    (hK : IsConvexBody (((LinearMap.ker π).subtype '' A) + B)) :
    let K := ((LinearMap.ker π).subtype '' A) + B
    let Q := π '' B
    SubspaceNormalLift K (LinearMap.ker π) A ∧
    illuminationNumber K ≤ illuminationNumber (A ×ˢ Q) ∧
    illuminationNumber (A ×ˢ Q) ≤ illuminationNumber A * illuminationNumber Q ∧
    (OrdinaryHadwiger A → OrdinaryHadwiger Q → OrdinaryHadwiger K) := by
  intro K Q
  have hlift : SubspaceNormalLift K (LinearMap.ker π) A := by
    intro x hx
    have hxK : x ∈ K := hK.frontier_subset hx
    obtain ⟨_, ⟨a, haA, rfl⟩, b, hbB, rfl⟩ := Set.mem_add.mp hxK
    refine ⟨a, haA, fun n hn a' ha' => ?_⟩
    have hmem : a'.1 + b ∈ K := Set.mem_add.mpr ⟨a'.1, ⟨a', ha', rfl⟩, b, hbB, rfl⟩
    have hle := hn _ hmem
    rw [map_add, map_add] at hle
    change n a'.1 ≤ n a.1
    change n a'.1 + n b ≤ n a.1 + n b at hle
    linarith
  have hπK : π '' K = Q := by
    ext y; constructor
    · rintro ⟨_, ⟨_, ⟨a, _, rfl⟩, b, hbB, rfl⟩, rfl⟩
      refine ⟨b, hbB, ?_⟩
      symm; change π (a.1 + b) = π b
      rw [map_add, LinearMap.mem_ker.mp a.2, zero_add]
    · rintro ⟨b, hbB, rfl⟩
      obtain ⟨a₀, ha₀⟩ := hA.nonempty
      refine ⟨a₀.1 + b, Set.mem_add.mpr ⟨a₀.1, ⟨a₀, ha₀, rfl⟩, b, hbB, rfl⟩, ?_⟩
      rw [map_add, LinearMap.mem_ker.mp a₀.2, zero_add]
  obtain ⟨h1, h2, h3⟩ := theorem_1_3_lifting hK π hπ hWpos hFpos hA hlift
  rw [hπK] at h1 h2 h3
  exact ⟨hlift, h1, h2, h3⟩

/-- Every `HasSuccessiveNonOpposingToDim2 m K` lives in a space of dimension at least 2. -/
private lemma finrank_ge_two_of_successive
    {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (h : HasSuccessiveNonOpposingToDim2 m K) : 2 ≤ Module.finrank ℝ V := by
  induction h with
  | base hdim _ => omega
  | step _ he π hπ hker _ ih =>
      have hsum := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ, finrank_top, hker, finrank_span_singleton he.1] at hsum
      omega

/-- Every body admitting successive non-opposing quotient reductions to dimension 2 satisfies
`OrdinaryHadwiger`. -/
private lemma ordinaryHadwiger_of_successive
    {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Set V} (hsucc : HasSuccessiveNonOpposingToDim2 m L) : OrdinaryHadwiger L := by
  induction hsucc with
  | base hdim hL => exact planar_ordinaryHadwiger hdim hL
  | step hL he π hπ hker hnext ih =>
      have hdimV := finrank_ge_two_of_successive (.step hL he π hπ hker hnext)
      exact ordinaryHadwiger_of_nonOpposing_step hL hdimV he π hπ hker ih

/-- Corollary 4.4(2) (Non-opposing chords, closed tangent cone, and successive / simultaneous
`d - 2` independent directions):
- A nonzero `e` satisfies `NonOpposingDir K e` if every boundary point `x ∈ frontier K` either
  admits a nondegenerate chord in `K` along `±e` or has `e` or `-e` in `closedTangentCone K x`
  (for a polytope, a nondegenerate chord through every vertex suffices).
- If `K` admits `m` successive non-opposing quotient reductions to dimension 2 (in particular, if
  `dim E ≥ 2` and `K` admits `dim E - 2` linearly independent directions all satisfying
  `NonOpposingDir K`), then `OrdinaryHadwiger K` holds. -/
theorem corollary_4_4_part2_chords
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
      OrdinaryHadwiger K) := by
  have htan : ∀ {x w : E} {n : E →ₗ[ℝ] ℝ}, n ∈ normalCone K x →
      w ∈ closedTangentCone K x → n w ≤ 0 := by
    intro x w n hn hw
    have hclosed : IsClosed {u : E | n u ≤ 0} :=
      isClosed_le n.continuous_of_finiteDimensional continuous_const
    have hsub : {u : E | ∃ δ : ℝ, 0 < δ ∧ x + δ • u ∈ K} ⊆ {u : E | n u ≤ 0} := by
      rintro u ⟨δ, hδ, hmem⟩
      have hle := hn _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hle
      change n u ≤ 0
      nlinarith
    exact hclosed.closure_subset_iff.mpr hsub hw
  have hpart_a : ∀ e : E, e ≠ 0 →
      (∀ x ∈ frontier K,
        (∃ δ : ℝ, 0 < δ ∧ x + δ • e ∈ K) ∨ (∃ δ : ℝ, 0 < δ ∧ x - δ • e ∈ K) ∨
        e ∈ closedTangentCone K x ∨ (-e) ∈ closedTangentCone K x) →
      NonOpposingDir K e := by
    intro e he hchord
    refine ⟨he, fun x hx n₁ hn₁ n₂ hn₂ hcontra => ?_⟩
    rcases hchord x hx with ⟨δ, hδ, hmem⟩ | ⟨δ, hδ, hmem⟩ | htan1 | htan2
    · have hle := hn₁ _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hle
      nlinarith [hcontra.1]
    · have hle := hn₂ _ hmem
      rw [map_sub, map_smul, smul_eq_mul] at hle
      nlinarith [hcontra.2]
    · exact not_lt.mpr (htan hn₁ htan1) hcontra.1
    · have hle := htan hn₂ htan2
      rw [map_neg] at hle
      have h2 := hcontra.2
      linarith
  have hpart_b : IsPolytope K → ∀ e : E, e ≠ 0 →
      (∀ v ∈ K.extremePoints ℝ,
        (∃ δ : ℝ, 0 < δ ∧ v + δ • e ∈ K) ∨ (∃ δ : ℝ, 0 < δ ∧ v - δ • e ∈ K)) →
      NonOpposingDir K e := by
    intro hPoly e he hv_chord
    refine ⟨he, fun x hx n₁ hn₁ n₂ hn₂ hcontra => ?_⟩
    have hxK : x ∈ K := hK.frontier_subset hx
    rw [← hPoly.convexHull_extremePoints] at hxK
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxK
    have hpos : ∃ i, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw₀ i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos
    have hnormal_sub : ∀ n ∈ normalCone K x, n ∈ normalCone K (z i₀) := by
      intro n hn
      have hle_all : ∀ i, w i * (n x - n (z i)) ≥ 0 := fun i =>
        mul_nonneg (hw₀ i) (sub_nonneg.mpr (hn _ (extremePoints_subset (hz i))))
      have hsum_zero : ∑ i, w i * (n x - n (z i)) = 0 := by
        have : ∑ i, w i * (n x - n (z i)) = (∑ i, w i) * n x - n (∑ i, w i • z i) := by
          rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
        rw [this, hw₁, one_mul, hsum, sub_self]
      have hi0_eq : w i₀ * (n x - n (z i₀)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hle_all i)).mp hsum_zero i₀ (Finset.mem_univ _)
      have hnx : n (z i₀) = n x := by
        have := (mul_eq_zero.mp hi0_eq).resolve_left hi₀.ne'
        linarith
      intro y hy; rw [hnx]; exact hn y hy
    have hn1' := hnormal_sub n₁ hn₁
    have hn2' := hnormal_sub n₂ hn₂
    rcases hv_chord (z i₀) (hz i₀) with ⟨δ, hδ, hmem⟩ | ⟨δ, hδ, hmem⟩
    · have hle := hn1' _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hle
      nlinarith [hcontra.1]
    · have hle := hn2' _ hmem
      rw [map_sub, map_smul, smul_eq_mul] at hle
      nlinarith [hcontra.2]
  refine ⟨hpart_a, hpart_b, fun _ h => ordinaryHadwiger_of_successive h, fun hdim e he_li he_no => ?_⟩
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range e)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let π : E →ₗ[ℝ] T := LinearMap.linearProjOfIsCompl S T.subtype Subtype.val_injective (by simpa using hST.symm)
  have hπ_surj : Function.Surjective π := fun t =>
    ⟨t.1, LinearMap.linearProjOfIsCompl_apply_left S T.subtype Subtype.val_injective (by simpa using hST.symm) t⟩
  have hπ_ker : LinearMap.ker π = S :=
    LinearMap.ker_linearProjOfIsCompl S T.subtype Subtype.val_injective (by simpa using hST.symm)
  have hdimT : Module.finrank ℝ T = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hπ_ker,
      finrank_span_eq_card he_li, Fintype.card_fin] at h
    omega
  have hOH_T : OrdinaryHadwiger (π '' K) :=
    planar_ordinaryHadwiger hdimT (hK.linear_image_of_surjective π hπ_surj)
  exact ordinaryHadwiger_of_nonOpposing_ind (Module.finrank ℝ E - 2) hK π hπ_surj
    (by omega) e he_li hπ_ker he_no hOH_T

/-- Corollary 4.4(3) (Tangential zonotope lifts):
If `m > dim (ker π)` pairwise nonparallel vectors `v : Fin m → ker π` span `ker π` and each
`v j` satisfies `NonOpposingDir K`, then `A = zonotopeFrom v` is a non-parallelotope convex body
in `ker π`, `SubspaceNormalLift K (ker π) A` holds, and
`I(K) ≤ (2 ^ dim (ker π) - 1) * I(π '' K)` (hence `I(K) < 2 ^ dim E` whenever
`I(π '' K) ≤ 2 ^ dim F`). -/
theorem corollary_4_4_part3_zonotope_lift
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
      illuminationNumber K < 2 ^ Module.finrank ℝ E) := by
  intro Q A
  let W := LinearMap.ker π
  let r : ℕ := Module.finrank ℝ W
  have hr : 1 ≤ r := hWpos
  -- Extract a basis subset of `v` of size `r`
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range v)
  have hs_top : Submodule.span ℝ s = ⊤ := hs_span.trans hspan
  let bW : Module.Basis s ℝ W :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq hs_top.symm)
  let _ : Finite s := Module.Finite.finite_basis bW
  let _ : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = r := by
    change Fintype.card s = Module.finrank ℝ W
    exact (Module.finrank_eq_card_basis bW).symm
  let eIdx : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hpick : ∀ i : Fin r, ∃ j : Fin m, v j = (eIdx i).1 := fun i =>
    Set.mem_range.mp (hs_sub (eIdx i).2)
  choose idx hidx using hpick
  have hidx_inj : Function.Injective idx := by
    intro i₁ i₂ h
    have hv_eq : (eIdx i₁).1 = (eIdx i₂).1 := by rw [← hidx i₁, ← hidx i₂, h]
    exact eIdx.injective (Subtype.ext hv_eq)
  let b : Module.Basis (Fin r) ℝ W := bW.reindex eIdx.symm
  have hb_apply : ∀ i : Fin r, b i = v (idx i) := fun i => by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm, bW, Module.Basis.mk_apply]
    exact (hidx i).symm
  let eB : W ≃ₗ[ℝ] (Fin r → ℝ) := b.equivFun
  let w : Fin m → (Fin r → ℝ) := fun j => eB (v j)
  have hw_idx : ∀ i : Fin r, w (idx i) = Pi.single i 1 := fun i => by
    dsimp [w, eB]
    rw [← hb_apply i]
    ext j
    change b.equivFun (b i) j = (Pi.single i (1 : ℝ) : Fin r → ℝ) j
    rw [b.equivFun_self i j, Pi.single_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  -- 1. `A = zonotopeFrom v` is a convex body
  have hA_conv : Convex ℝ A := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ α β hα hβ hαβ
    refine ⟨fun j => α * t₁ j + β * t₂ j, fun j => ?_, ?_⟩
    · constructor
      · positivity [ht₁ j |>.1, ht₂ j |>.1]
      · nlinarith [(ht₁ j).2, (ht₂ j).2]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_smul, mul_smul, mul_smul]
  have hA_comp : IsCompact A := by
    let f : (Fin m → ℝ) → W := fun t => ∑ j : Fin m, t j • v j
    have hf_cont : Continuous f := by dsimp [f]; fun_prop
    have hA_img : A = f '' unitCube m := by
      ext x; simp only [A, zonotopeFrom, Set.mem_ofPred_eq, Set.mem_image, unitCube, f]
      exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩
    rw [hA_img]
    exact (unitCube_isConvexBody m).2.1.image hf_cont
  have hA_int : (interior A).Nonempty := by
    have hsubA : eB.symm '' unitCube r ⊆ A := by
      rintro _ ⟨c, hc, rfl⟩
      let t : Fin m → ℝ := fun j =>
        if h : ∃ i : Fin r, idx i = j then c (Classical.choose h) else 0
      refine ⟨t, fun j => ?_, ?_⟩
      · dsimp [t]; split_ifs with h
        · exact hc (Classical.choose h)
        · exact ⟨le_rfl, zero_le_one⟩
      · have heB_symm : eB.symm c = ∑ i : Fin r, c i • v (idx i) := by
          apply eB.injective
          rw [eB.apply_symm_apply, map_sum]
          ext k
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          have hterm : ∀ i : Fin r, c i * (eB (v (idx i))) k = if i = k then c k else 0 := by
            intro i
            change c i * w (idx i) k = _
            rw [hw_idx i, Pi.single_apply]
            by_cases hik : i = k
            · subst hik; simp
            · have hki : k ≠ i := Ne.symm hik
              simp [hik, hki]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [heB_symm]
        have hsum_img : ∑ j : Fin m, t j • v j =
            ∑ j ∈ Finset.univ.image idx, t j • v j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hno : ¬ ∃ i : Fin r, idx i = j := by
            rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem idx (Finset.mem_univ i))
          simp [t, hno]
        rw [hsum_img, Finset.sum_image (fun _ _ _ _ h => hidx_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hex : ∃ i' : Fin r, idx i' = idx i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := hidx_inj (Classical.choose_spec hex)
        simp [t, hex, hch]
    obtain ⟨p, hp⟩ := (unitCube_isConvexBody r).2.2
    have hopen := (affineEquivHomeo eB.symm.toAffineEquiv).isOpenMap (interior (unitCube r)) isOpen_interior
    exact ⟨eB.symm p, interior_maximal ((Set.image_mono interior_subset).trans hsubA)
      hopen ⟨p, hp, rfl⟩⟩
  have hA : IsConvexBody A := ⟨hA_conv, hA_comp, hA_int⟩
  -- 2. `SubspaceNormalLift K W A`
  have hlift : SubspaceNormalLift K W A := by
    intro x hx
    let t : Fin m → ℝ := fun j => if ∃ n ∈ normalCone K x, 0 < n (v j).1 then 1 else 0
    refine ⟨∑ j : Fin m, t j • v j, ⟨t, fun j => by dsimp [t]; split_ifs <;> simp, rfl⟩, ?_⟩
    intro n hn
    rintro _ ⟨s, hs, rfl⟩
    change n (∑ j : Fin m, s j • v j).1 ≤ n (∑ j : Fin m, t j • v j).1
    have hmap : ∀ c : Fin m → ℝ, n (∑ j : Fin m, c j • v j).1 = ∑ j : Fin m, c j * n (v j).1 := by
      intro c
      have hval : (∑ j : Fin m, c j • v j).1 = ∑ j : Fin m, c j • (v j).1 := by
        simp
      rw [hval, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    rw [hmap s, hmap t]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp [t]; split_ifs with hpos
    · obtain ⟨n₁, hn₁, hn₁pos⟩ := hpos
      have hnn : 0 ≤ n (v j).1 := by
        by_contra hlt; push Not at hlt
        exact (hnonopp j).2 x hx n₁ hn₁ n hn ⟨hn₁pos, hlt⟩
      nlinarith [(hs j).2]
    · push Not at hpos
      have hnp' : n (v j).1 ≤ 0 := hpos n hn
      nlinarith [(hs j).1]
  -- 3. Bounding-box normalization to `[0, 1]^r` and Lemma 4.3
  let lo : Fin r → ℝ := fun i => ∑ j : Fin m, min (w j i) 0
  let hi : Fin r → ℝ := fun i => ∑ j : Fin m, max (w j i) 0
  have hspan_pos : ∀ i : Fin r, 0 < hi i - lo i := by
    intro i
    have hlo_le : lo i ≤ 0 := Finset.sum_nonpos fun j _ => min_le_right _ _
    have hhi_ge : 1 ≤ hi i := by
      have h1 : max (w (idx i) i) 0 = 1 := by rw [hw_idx i]; simp
      calc (1 : ℝ) = max (w (idx i) i) 0 := h1.symm
        _ ≤ ∑ j : Fin m, max (w j i) 0 :=
            Finset.single_le_sum (f := fun j => max (w j i) 0)
              (fun j _ => le_max_right _ _) (Finset.mem_univ (idx i))
    linarith
  let ψL : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x i => (hi i - lo i)⁻¹ * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring
      invFun := fun x i => (hi i - lo i) * x i
      left_inv := fun x => by ext i; dsimp only; field_simp [(hspan_pos i).ne']
      right_inv := fun x => by ext i; dsimp only; field_simp [(hspan_pos i).ne'] }
  let ψA : (Fin r → ℝ) ≃ᵃ[ℝ] (Fin r → ℝ) :=
    ψL.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (fun i => -(hi i - lo i)⁻¹ * lo i))
  let Φ : W ≃ᵃ[ℝ] (Fin r → ℝ) := eB.toAffineEquiv.trans ψA
  have hΦ_apply : ∀ (u : W) (i : Fin r), Φ u i = (eB u i - lo i) / (hi i - lo i) := by
    intro u i
    change (hi i - lo i)⁻¹ * eB u i + -(hi i - lo i)⁻¹ * lo i = (eB u i - lo i) / (hi i - lo i)
    field_simp [(hspan_pos i).ne']; ring
  let B : Set (Fin r → ℝ) := Φ '' A
  have hB : IsConvexBody B := hA.affineEquiv Φ
  have hB_sub : B ⊆ unitCube r := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ i
    rw [hΦ_apply]
    have heB_sum : eB (∑ j : Fin m, t j • v j) i = ∑ j : Fin m, t j * w j i := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [heB_sum]
    have hterm_lo : ∀ j, min (w j i) 0 ≤ t j * w j i := fun j => by
      by_cases hneg : w j i ≤ 0
      · rw [min_eq_left hneg]; nlinarith [(ht j).2]
      · rw [min_eq_right (le_of_not_ge hneg)]; exact mul_nonneg (ht j).1 (le_of_not_ge hneg)
    have hterm_hi : ∀ j, t j * w j i ≤ max (w j i) 0 := fun j => by
      by_cases hpos : 0 ≤ w j i
      · rw [max_eq_left hpos]; nlinarith [(ht j).2]
      · rw [max_eq_right (le_of_not_ge hpos)]
        exact mul_nonpos_of_nonneg_of_nonpos (ht j).1 (le_of_not_ge hpos)
    have hlo_le : lo i ≤ ∑ j : Fin m, t j * w j i := Finset.sum_le_sum fun j _ => hterm_lo j
    have hhi_le : ∑ j : Fin m, t j * w j i ≤ hi i := Finset.sum_le_sum fun j _ => hterm_hi j
    exact ⟨div_nonneg (sub_nonneg.mpr hlo_le) (hspan_pos i).le,
      (div_le_one (hspan_pos i)).mpr (by linarith)⟩
  have hB_lo : ∀ i : Fin r, ∃ y ∈ B, y i = 0 := by
    intro i
    let t : Fin m → ℝ := fun j => if w j i < 0 then 1 else 0
    refine ⟨Φ (∑ j : Fin m, t j • v j),
      ⟨∑ j : Fin m, t j • v j, ⟨t, fun j => by dsimp [t]; split_ifs <;> simp, rfl⟩, rfl⟩, ?_⟩
    rw [hΦ_apply]
    have heB_sum : eB (∑ j : Fin m, t j • v j) i = lo i := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change t j * w j i = min (w j i) 0
      dsimp [t]; split_ifs with h
      · rw [one_mul, min_eq_left h.le]
      · rw [zero_mul, min_eq_right (le_of_not_gt h)]
    rw [heB_sum, sub_self, zero_div]
  have hB_hi : ∀ i : Fin r, ∃ y ∈ B, y i = 1 := by
    intro i
    let t : Fin m → ℝ := fun j => if 0 < w j i then 1 else 0
    refine ⟨Φ (∑ j : Fin m, t j • v j),
      ⟨∑ j : Fin m, t j • v j, ⟨t, fun j => by dsimp [t]; split_ifs <;> simp, rfl⟩, rfl⟩, ?_⟩
    rw [hΦ_apply]
    have heB_sum : eB (∑ j : Fin m, t j • v j) i = hi i := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change t j * w j i = max (w j i) 0
      dsimp [t]; split_ifs with h
      · rw [one_mul, max_eq_left h.le]
      · rw [zero_mul, max_eq_right (le_of_not_gt h)]
    rw [heB_sum, div_self (hspan_pos i).ne']
  have hB_orth : ∀ y ∈ frontier B, ∃ σ : Fin r → Bool, ∀ n ∈ normalCone B y, ∀ i : Fin r,
      if σ i then 0 ≤ n (Pi.single i 1) else n (Pi.single i 1) ≤ 0 := by
    intro y hy
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hB.frontier_subset hy
    refine ⟨fun i => decide (t (idx i) = 1), fun n hn i => ?_⟩
    have hstep : ∀ (δ : ℝ), t (idx i) + δ ∈ Set.Icc (0 : ℝ) 1 →
        δ * (hi i - lo i)⁻¹ * n (Pi.single i 1) ≤ 0 := by
      intro δ hδ
      let t' : Fin m → ℝ := Function.update t (idx i) (t (idx i) + δ)
      have ht' : ∀ j, t' j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
        dsimp [t']; by_cases hj : j = idx i
        · subst hj; simpa using hδ
        · simp [hj]; exact ht j
      have hdiff_sum : (∑ j : Fin m, t' j • v j) - (∑ j : Fin m, t j • v j) = δ • v (idx i) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single (idx i)]
        · simp [t', add_smul]
        · intro j _ hj; simp [t', hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hΦ_diff : Φ (∑ j : Fin m, t' j • v j) =
          Φ (∑ j : Fin m, t j • v j) + (δ * (hi i - lo i)⁻¹) • Pi.single i (1 : ℝ) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hΦ_apply]
        have h1 : eB (∑ j : Fin m, t' j • v j) k - eB (∑ j : Fin m, t j • v j) k =
            δ * w (idx i) k := by
          rw [← Pi.sub_apply, ← map_sub, hdiff_sum, map_smul, Pi.smul_apply, smul_eq_mul]
        rw [hw_idx i, Pi.single_apply] at h1
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte, mul_one] at h1 ⊢
          have hne := (hspan_pos k).ne'
          field_simp [hne]; linarith
        · simp only [hk, ↓reduceIte, mul_zero] at h1 ⊢
          have heq : eB (∑ j : Fin m, t' j • v j) k = eB (∑ j : Fin m, t j • v j) k := by linarith
          rw [heq, add_zero]
      have hle := hn (Φ (∑ j : Fin m, t' j • v j))
        ⟨∑ j : Fin m, t' j • v j, ⟨t', ht', rfl⟩, rfl⟩
      rw [hΦ_diff, map_add, map_smul, smul_eq_mul] at hle
      linarith
    by_cases ht1 : t (idx i) = 1
    · simp only [ht1, decide_true, ↓reduceIte]
      have h := hstep (-1) (by rw [ht1]; norm_num)
      have hinv : 0 < (hi i - lo i)⁻¹ := inv_pos.mpr (hspan_pos i)
      nlinarith
    · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < 1 - t (idx i) := sub_pos.mpr (lt_of_le_of_ne (ht (idx i)).2 ht1)
      have h := hstep (1 - t (idx i)) (by ring_nf; exact ⟨zero_le_one, le_rfl⟩)
      have hinv : 0 < (hi i - lo i)⁻¹ := inv_pos.mpr (hspan_pos i)
      have hmul : 0 < (1 - t (idx i)) * (hi i - lo i)⁻¹ := mul_pos hpos hinv
      nlinarith
  have hB_ne : B ≠ unitCube r := by
    intro hBeq
    have hcard_lt : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin m)).card := by
      calc (Finset.univ.image idx).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
        _ < m := hm
        _ = (Finset.univ : Finset (Fin m)).card := by simp
    have hex_j0 : ∃ j₀ : Fin m, j₀ ∉ Finset.univ.image idx := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ Finset.univ.image idx := fun j _ => hall j
      have := Finset.card_le_card hsub
      omega
    obtain ⟨j₀, hj0⟩ := hex_j0
    have hwj0_ne : w j₀ ≠ 0 := fun h0 => hnp.1 j₀ (eB.injective (by simpa [w] using h0))
    obtain ⟨i₁, hi₁⟩ : ∃ i : Fin r, w j₀ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hwj0_ne (funext hall)
    have hex_i2 : ∃ i₂ : Fin r, i₂ ≠ i₁ ∧ w j₀ i₂ ≠ 0 := by
      by_contra hall; push Not at hall
      have hpar : v j₀ = (w j₀ i₁) • v (idx i₁) := by
        apply eB.injective
        rw [map_smul]
        change w j₀ = w j₀ i₁ • w (idx i₁)
        rw [hw_idx i₁]
        ext i; by_cases hi : i = i₁
        · subst hi; simp
        · simp [hi, hall i hi]
      have hne_idx : j₀ ≠ idx i₁ := fun h => hj0 (h ▸ Finset.mem_image_of_mem idx (Finset.mem_univ i₁))
      exact hnp.2 j₀ (idx i₁) hne_idx ⟨w j₀ i₁, hpar⟩
    obtain ⟨i₂, hi12, hi₂⟩ := hex_i2
    let p : Fin r → ℝ := fun i =>
      if i = i₁ then 1
      else if i = i₂ then (if 0 < w j₀ i₁ * w j₀ i₂ then 0 else 1)
      else 0
    have hp_cube : p ∈ unitCube r := fun i => by
      dsimp [p]; split_ifs <;> norm_num
    rw [← hBeq] at hp_cube
    obtain ⟨_, ⟨t, ht, rfl⟩, hpt⟩ := hp_cube
    have heB_sum : ∀ i : Fin r, eB (∑ j : Fin m, t j • v j) i = ∑ j : Fin m, t j * w j i := fun i => by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hhi_eq : ∀ i : Fin r, p i = 1 → t j₀ * w j₀ i = max (w j₀ i) 0 := by
      intro i hpi
      have h1 := congr_fun hpt i
      rw [hΦ_apply, heB_sum, hpi, div_eq_one_iff_eq (hspan_pos i).ne'] at h1
      have hsum_eq : ∑ j : Fin m, (max (w j i) 0 - t j * w j i) = 0 := by
        rw [Finset.sum_sub_distrib]; change hi i - ∑ j, t j * w j i = 0; linarith
      have hnn : ∀ j : Fin m, 0 ≤ max (w j i) 0 - t j * w j i := fun j => by
        by_cases hpos : 0 ≤ w j i
        · rw [max_eq_left hpos]; nlinarith [(ht j).2]
        · rw [max_eq_right (le_of_not_ge hpos)]
          have : t j * w j i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ht j).1 (le_of_not_ge hpos)
          linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum_eq j₀ (Finset.mem_univ j₀)
      linarith
    have hlo_eq : ∀ i : Fin r, p i = 0 → t j₀ * w j₀ i = min (w j₀ i) 0 := by
      intro i hpi
      have h1 := congr_fun hpt i
      rw [hΦ_apply, heB_sum, hpi, div_eq_zero_iff] at h1
      have hsum_eq' : ∑ j : Fin m, t j * w j i = lo i := by
        rcases h1 with h1 | h1
        · linarith
        · exact absurd h1 (hspan_pos i).ne'
      have hsum_eq : ∑ j : Fin m, (t j * w j i - min (w j i) 0) = 0 := by
        rw [Finset.sum_sub_distrib]; change ∑ j, t j * w j i - lo i = 0; linarith
      have hnn : ∀ j : Fin m, 0 ≤ t j * w j i - min (w j i) 0 := fun j => by
        by_cases hneg : w j i ≤ 0
        · rw [min_eq_left hneg]; nlinarith [(ht j).2]
        · rw [min_eq_right (le_of_not_ge hneg)]
          have : 0 ≤ t j * w j i := mul_nonneg (ht j).1 (le_of_not_ge hneg)
          linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum_eq j₀ (Finset.mem_univ j₀)
      linarith
    have hp1 : p i₁ = 1 := by simp [p]
    have hm1 := hhi_eq i₁ hp1
    by_cases hsame : 0 < w j₀ i₁ * w j₀ i₂
    · have hp2 : p i₂ = 0 := by simp [p, hi12, hsame]
      have hm2 := hlo_eq i₂ hp2
      rcases lt_or_gt_of_ne hi₁ with h1neg | h1pos
      · have h2neg : w j₀ i₂ < 0 := by nlinarith
        rw [max_eq_right h1neg.le] at hm1
        rw [min_eq_left h2neg.le] at hm2
        have ht0 : t j₀ = 0 := (mul_eq_zero.mp hm1).resolve_right hi₁
        rw [ht0, zero_mul] at hm2; exact hi₂ hm2.symm
      · have h2pos : 0 < w j₀ i₂ := by nlinarith
        rw [max_eq_left h1pos.le] at hm1
        rw [min_eq_right h2pos.le] at hm2
        have ht0 : t j₀ = 0 := (mul_eq_zero.mp hm2).resolve_right hi₂
        rw [ht0, zero_mul] at hm1; exact hi₁ hm1.symm
    · have hp2 : p i₂ = 1 := by simp [p, hi12, hsame]
      have hm2 := hhi_eq i₂ hp2
      have hopp : w j₀ i₁ * w j₀ i₂ < 0 :=
        lt_of_le_of_ne (not_lt.mp hsame) (mul_ne_zero hi₁ hi₂)
      rcases lt_or_gt_of_ne hi₁ with h1neg | h1pos
      · have h2pos : 0 < w j₀ i₂ := by nlinarith
        rw [max_eq_right h1neg.le] at hm1
        rw [max_eq_left h2pos.le] at hm2
        have ht0 : t j₀ = 0 := (mul_eq_zero.mp hm1).resolve_right hi₁
        rw [ht0, zero_mul] at hm2; exact hi₂ hm2.symm
      · have h2neg : w j₀ i₂ < 0 := by nlinarith
        rw [max_eq_left h1pos.le] at hm1
        rw [max_eq_right h2neg.le] at hm2
        have ht0 : t j₀ = 0 := (mul_eq_zero.mp hm2).resolve_right hi₂
        rw [ht0, zero_mul] at hm1; exact hi₁ hm1.symm
  obtain ⟨hIB_le, hIB_iff⟩ := lemma_4_3_orthant_saving hr hB hB_sub hB_lo hB_hi hB_orth
  have hIB_ne : illuminationNumber B ≠ 2 ^ r := fun heq => hB_ne (hIB_iff.mp heq)
  have hIB_lt : illuminationNumber B ≤ 2 ^ r - 1 := by omega
  have hIA_le : illuminationNumber A ≤ 2 ^ r - 1 := by
    have hΦeq : illuminationNumber B = illuminationNumber A := illuminationNumber_affineEquiv Φ
    omega
  have hA_not_par : ¬ IsParallelotope A := by
    intro hpar
    have hIpar : illuminationNumber A = 2 ^ r := hpar.illuminationNumber hr
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega
  obtain ⟨_, hIK1, hIK2, _⟩ := lemma_4_1_uniform_tilt hK π hπ hWpos hFpos hA hlift
  have hIK_bound : illuminationNumber K ≤ (2 ^ r - 1) * illuminationNumber Q :=
    (hIK1.trans hIK2).trans (Nat.mul_le_mul_right _ hIA_le)
  refine ⟨hA, hA_not_par, hlift, hIK_bound, fun hQle => ?_⟩
  have hdim_sum : Module.finrank ℝ F + r = Module.finrank ℝ E := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at h
    exact h
  calc illuminationNumber K ≤ (2 ^ r - 1) * illuminationNumber Q := hIK_bound
    _ ≤ (2 ^ r - 1) * 2 ^ Module.finrank ℝ F := Nat.mul_le_mul_left _ hQle
    _ < 2 ^ r * 2 ^ Module.finrank ℝ F := by
        have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        have h2F : 0 < 2 ^ Module.finrank ℝ F := Nat.pos_of_ne_zero (by positivity)
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt h2r one_pos) h2F
    _ = 2 ^ Module.finrank ℝ E := by rw [← pow_add, add_comm, hdim_sum]

end Lifting

end CubeIllumination
