-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Section 5 (Boxes & Iterated Bundles): Affine-Width Boxes and Corollary 5.3

Proves:
- Theorem 1.4(3) (`theorem_1_4_part3_boxes`): for any convex body `Q ⊆ ℝ^k` and affine functions
  `f_1, ..., f_r` nonnegative and not identically zero on `Q`,
  - `I(K) ≤ ∑_{v ∈ D} 2^(r - a(v)) ≤ 2^r |D|` for every finite illuminating list `D` for `Q`,
  - `I(K) ≤ 2^r I(Q)` and `OrdinaryHadwiger Q → OrdinaryHadwiger K`,
  - when `Q = [0, 1]^k`, exact formula `I(K) = ∑_{q ∈ {0, 1}^k} 2^(r - a(q))`, and
    `I(K) ≤ 3 * 2^(k + r - 2)` unless all `f_i` are constant (`K` is a parallelotope).
- Corollary 5.3 (`corollary_5_3_iterated_bundles`): iterated nonnegative affine-interval bundles
  preserve the ordinary Hadwiger assertion.
-/

open Set Finset Filter
open scoped BigOperators Classical Topology

namespace CubeIllumination

namespace Sec5BoxesAux

private lemma affineMap_apply_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E →ᵃ[ℝ] ℝ) (q v : E) (t : ℝ) :
    g (q + t • v) = g q + t * g.linear v := by
  have h := g.map_vadd q (t • v)
  simp only [vadd_eq_add, map_smul, smul_eq_mul] at h
  rw [add_comm q (t • v), h, add_comm]

private lemma affineMap_apply_convexComb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E →ᵃ[ℝ] ℝ) (q₁ q₂ : E) (a b : ℝ) (hab : a + b = 1) :
    g (a • q₁ + b • q₂) = a * g q₁ + b * g q₂ := by
  have h1 : a • q₁ + b • q₂ = q₂ + a • (q₁ - q₂) := by
    have hb : b = 1 - a := by linarith
    rw [hb, sub_smul, one_smul, smul_sub]; abel
  rw [h1, affineMap_apply_add_smul]
  have h2 : g q₁ = g q₂ + g.linear (q₁ - q₂) := by
    have := affineMap_apply_add_smul g q₂ (q₁ - q₂) 1
    simpa using this
  have hb : b = 1 - a := by linarith
  rw [h2, hb]; ring

private lemma affineMap_pos_on_interior {k : ℕ} {Q : Set (Fin k → ℝ)} (_hQ : IsConvexBody Q)
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hnn : ∀ q ∈ Q, 0 ≤ g q) (hnz : ∃ q ∈ Q, 0 < g q)
    {q : Fin k → ℝ} (hq : q ∈ interior Q) : 0 < g q := by
  have hqnn : 0 ≤ g q := hnn q (interior_subset hq)
  by_contra hle
  have hq0 : g q = 0 := le_antisymm (not_lt.mp hle) hqnn
  obtain ⟨q₁, hq₁Q, hq₁pos⟩ := hnz
  have hne : q₁ - q ≠ 0 := fun h0 => by
    have : q₁ = q := sub_eq_zero.mp h0
    linarith [this ▸ hq₁pos]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let ε : ℝ := r / (2 * ‖q₁ - q‖)
  have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hne))
  have hmem : q + (-ε) • (q₁ - q) ∈ Q := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
      Real.norm_of_nonneg hε.le]
    have : ε * ‖q₁ - q‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hne]
    rw [this]; exact half_lt_self hr
  have hval : g (q + (-ε) • (q₁ - q)) = -ε * g q₁ := by
    rw [affineMap_apply_add_smul, hq0, zero_add]
    have hdiff : g.linear (q₁ - q) = g q₁ := by
      have := affineMap_apply_add_smul g q (q₁ - q) 1
      simp only [one_smul, add_sub_cancel, hq0, zero_add, one_mul] at this
      exact this.symm
    rw [hdiff]
  have hnn' := hnn _ hmem
  rw [hval] at hnn'
  nlinarith

private lemma interior_affineWidthBox {k r : ℕ} {Q : Set (Fin k → ℝ)} (_hQ : IsConvexBody Q)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ) :
    interior (affineWidthBox Q f) =
      {p : (Fin k → ℝ) × (Fin r → ℝ) | p.1 ∈ interior Q ∧ ∀ i, 0 < p.2 i ∧ p.2 i < f i p.1} := by
  let K := affineWidthBox Q f
  let U : Set ((Fin k → ℝ) × (Fin r → ℝ)) :=
    {p | p.1 ∈ interior Q ∧ ∀ i, 0 < p.2 i ∧ p.2 i < f i p.1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (Prod.fst ⁻¹' interior Q : Set ((Fin k → ℝ) × (Fin r → ℝ))) :=
      isOpen_interior.preimage continuous_fst
    have h2 : IsOpen (⋂ i : Fin r, {p : (Fin k → ℝ) × (Fin r → ℝ) | 0 < p.2 i} ∩
        {p : (Fin k → ℝ) × (Fin r → ℝ) | p.2 i < f i p.1}) := by
      refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
      · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
      · exact isOpen_lt ((continuous_apply i).comp continuous_snd)
          ((f i).continuous_of_finiteDimensional.comp continuous_fst)
    have heq : U = (Prod.fst ⁻¹' interior Q) ∩
        ⋂ i : Fin r, {p : (Fin k → ℝ) × (Fin r → ℝ) | 0 < p.2 i} ∩
          {p : (Fin k → ℝ) × (Fin r → ℝ) | p.2 i < f i p.1} := by
      ext p; simp [U]
    rw [heq]; exact h1.inter h2
  have hU_sub : U ⊆ K := fun p hp =>
    ⟨interior_subset hp.1, fun i => ⟨(hp.2 i).1.le, (hp.2 i).2.le⟩⟩
  apply Set.Subset.antisymm
  · intro p hp
    have hpK : p ∈ K := interior_subset hp
    refine ⟨?_, fun i => ?_⟩
    · have hopen_fst : IsOpen (Prod.fst '' interior K) := isOpenMap_fst _ isOpen_interior
      have hsub_fst : Prod.fst '' interior K ⊆ Q := by
        rintro _ ⟨z, hz, rfl⟩; exact (interior_subset hz).1
      exact interior_maximal hsub_fst hopen_fst ⟨p, hp, rfl⟩
    · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have h1 : 0 < p.2 i := by
        by_contra hle
        have h0 : p.2 i = 0 := le_antisymm (not_lt.mp hle) (hpK.2 i).1
        let p' : (Fin k → ℝ) × (Fin r → ℝ) := (p.1, p.2 - (ρ / 2) • Pi.single i (1 : ℝ))
        have hp' : p' ∈ K := interior_subset <| hball <| by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (by positivity : 0 ≤ ρ / 2), Pi.norm_single, norm_one, mul_one]
          exact half_lt_self hρ
        have hnn := (hp'.2 i).1
        simp [p', h0] at hnn; linarith
      have h2 : p.2 i < f i p.1 := by
        by_contra hle
        have h0 : p.2 i = f i p.1 := le_antisymm (hpK.2 i).2 (not_lt.mp hle)
        let p' : (Fin k → ℝ) × (Fin r → ℝ) := (p.1, p.2 + (ρ / 2) • Pi.single i (1 : ℝ))
        have hp' : p' ∈ K := interior_subset <| hball <| by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity : 0 ≤ ρ / 2), Pi.norm_single, norm_one, mul_one]
          exact half_lt_self hρ
        have hle' := (hp'.2 i).2
        simp [p', h0] at hle'; linarith
      exact ⟨h1, h2⟩
  · exact interior_maximal hU_sub hU_open

private lemma isConvexBody_affineWidthBox {k r : ℕ} {Q : Set (Fin k → ℝ)} (hQ : IsConvexBody Q)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf_nn : ∀ i, ∀ q ∈ Q, 0 ≤ f i q) (hf_nz : ∀ i, ∃ q ∈ Q, 0 < f i q) :
    IsConvexBody (affineWidthBox Q f) := by
  let K := affineWidthBox Q f
  have hconv : Convex ℝ K := by
    rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨hQ.1 hp₁.1 hp₂.1 ha hb hab, fun i => ?_⟩
    have haff := affineMap_apply_convexComb (f i) p₁.1 p₂.1 a b hab
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, haff]
    exact ⟨add_nonneg (mul_nonneg ha (hp₁.2 i).1) (mul_nonneg hb (hp₂.2 i).1),
      add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 i).2 ha)
        (mul_le_mul_of_nonneg_left (hp₂.2 i).2 hb)⟩
  have hclosed : IsClosed K := by
    have heq : K = (Prod.fst ⁻¹' Q) ∩
        ⋂ i : Fin r, {p : (Fin k → ℝ) × (Fin r → ℝ) | 0 ≤ p.2 i} ∩
          {p : (Fin k → ℝ) × (Fin r → ℝ) | p.2 i ≤ f i p.1} := by
      ext p; simp [K, affineWidthBox]
    rw [heq]
    refine (hQ.isClosed.preimage continuous_fst).inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
    · exact isClosed_le ((continuous_apply i).comp continuous_snd)
        ((f i).continuous_of_finiteDimensional.comp continuous_fst)
  have hM : ∀ i : Fin r, ∃ M : ℝ, ∀ q ∈ Q, f i q ≤ M := fun i => by
    obtain ⟨q₀, _, hmax⟩ := hQ.2.1.exists_isMaxOn hQ.nonempty
      (f i).continuous_of_finiteDimensional.continuousOn
    exact ⟨f i q₀, fun q hq => hmax hq⟩
  choose M hM using hM
  have hcomp : IsCompact K := by
    have hbox : IsCompact (Q ×ˢ (Set.univ.pi fun i : Fin r => Set.Icc (0 : ℝ) (M i))) :=
      hQ.2.1.prod (isCompact_univ_pi fun i => isCompact_Icc)
    refine hbox.of_isClosed_subset hclosed fun p hp => ⟨hp.1, fun i _ => ?_⟩
    exact ⟨(hp.2 i).1, (hp.2 i).2.trans (hM i p.1 hp.1)⟩
  have hint : (interior K).Nonempty := by
    rw [interior_affineWidthBox hQ f]
    obtain ⟨q₀, hq₀⟩ := hQ.2.2
    refine ⟨(q₀, fun i => f i q₀ / 2), hq₀, fun i => ?_⟩
    have hpos := affineMap_pos_on_interior hQ (f i) (hf_nn i) (hf_nz i) hq₀
    exact ⟨half_pos hpos, half_lt_self hpos⟩
  exact ⟨hconv, hcomp, hint⟩

private lemma frontier_nonempty_of_isConvexBody {k : ℕ} (hk : 1 ≤ k)
    {Q : Set (Fin k → ℝ)} (hQ : IsConvexBody Q) : (frontier Q).Nonempty := by
  let j₀ : Fin k := ⟨0, hk⟩
  obtain ⟨q, hqQ, hqmax⟩ := hQ.2.1.exists_isMaxOn hQ.nonempty
    (continuous_apply j₀).continuousOn
  refine ⟨q, ?_⟩
  rw [hQ.frontier_eq_sdiff]
  refine ⟨hqQ, fun hqint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hqint
  have hmem : q + (r / 2) • Pi.single j₀ (1 : ℝ) ∈ Q := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), Pi.norm_single, norm_one, mul_one]
    exact half_lt_self hr
  have hle : (q + (r / 2) • (Pi.single j₀ (1 : ℝ) : Fin k → ℝ)) j₀ ≤ q j₀ := hqmax hmem
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hle
  linarith

private lemma upper_bound_of_illuminatesSet {k r : ℕ} (hk : 1 ≤ k)
    {Q : Set (Fin k → ℝ)} (hQ : IsConvexBody Q)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf_nn : ∀ i, ∀ q ∈ Q, 0 ≤ f i q) (hf_nz : ∀ i, ∃ q ∈ Q, 0 < f i q)
    (D : Finset (Fin k → ℝ)) (hD : IlluminatesSet Q D (frontier Q)) :
    illuminationNumber (affineWidthBox Q f) ≤ ∑ v ∈ D, 2 ^ (r - incCount f v) ∧
    ∑ v ∈ D, 2 ^ (r - incCount f v) ≤ 2 ^ r * D.card := by
  let K := affineWidthBox Q f
  have hIntK := interior_affineWidthBox hQ f
  let Ipos : (Fin k → ℝ) → Finset (Fin r) := fun v =>
    Finset.univ.filter fun i : Fin r => 0 < (f i).linear v
  let uOf : (Fin k → ℝ) → Finset (Fin r) → Fin r → ℝ := fun v S i =>
    if i ∈ Ipos v then (f i).linear v / 2
    else if i ∈ S then 1
    else (f i).linear v - 1
  let E_D : Finset ((Fin k → ℝ) × (Fin r → ℝ)) :=
    D.biUnion fun v => (Finset.univ \ Ipos v).powerset.image fun S => (v, uOf v S)
  have hEcard : E_D.card ≤ ∑ v ∈ D, 2 ^ (r - incCount f v) := by
    calc E_D.card ≤ ∑ v ∈ D, ((Finset.univ \ Ipos v).powerset.image fun S => (v, uOf v S)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ D, (Finset.univ \ Ipos v).powerset.card :=
          Finset.sum_le_sum fun v _ => Finset.card_image_le
      _ = ∑ v ∈ D, 2 ^ (r - incCount f v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ]
          simp [incCount, Ipos]
  have hsum_le : ∑ v ∈ D, 2 ^ (r - incCount f v) ≤ 2 ^ r * D.card := by
    calc ∑ v ∈ D, 2 ^ (r - incCount f v) ≤ ∑ _v ∈ D, 2 ^ r :=
          Finset.sum_le_sum fun v _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le r _)
      _ = 2 ^ r * D.card := by simp [mul_comm]
  have hEill : IlluminatesSet K E_D (frontier K) := by
    intro p hp
    have hpK : p ∈ K := (isConvexBody_affineWidthBox hQ f hf_nn hf_nz).frontier_subset hp
    obtain ⟨v, hvD, hvill⟩ : ∃ v ∈ D, Illuminates Q v p.1 := by
      by_cases hqint : p.1 ∈ interior Q
      · obtain ⟨qfr, hqfr⟩ := frontier_nonempty_of_isConvexBody hk hQ
        obtain ⟨v, hvD, hvfr⟩ := hD qfr hqfr
        exact ⟨v, hvD, illuminates_of_mem_interior hvfr.1 hqint⟩
      · exact hD p.1 (by rw [hQ.frontier_eq_sdiff]; exact ⟨hpK.1, hqint⟩)
    let S : Finset (Fin r) := (Finset.univ \ Ipos v).filter fun i => p.2 i = 0
    have hS_pow : S ∈ (Finset.univ \ Ipos v).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    refine ⟨(v, uOf v S), Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_image_of_mem _ hS_pow⟩, ?_⟩
    refine ⟨fun h0 => hvill.1 (congr_arg Prod.fst h0), ?_⟩
    rcases hvill with ⟨hv_ne, ε₁, hε₁, hqε₁⟩
    have hq_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, p.1 + t • v ∈ interior Q := by
      filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
      exact Illuminates.mono hQ.1 hpK.1 hε₁ hqε₁ ht.1 ht.2.le
    have hcoord_ev : ∀ i : Fin r, ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < p.2 i + t * uOf v S i ∧ p.2 i + t * uOf v S i < f i (p.1 + t • v) := by
      intro i
      by_cases hi : i ∈ Ipos v
      · have hpos : 0 < (f i).linear v := (Finset.mem_filter.mp hi).2
        filter_upwards [self_mem_nhdsWithin] with t ht
        change 0 < t at ht
        simp only [uOf, hi, ↓reduceIte, affineMap_apply_add_smul]
        have hx0 := (hpK.2 i).1; have hx1 := (hpK.2 i).2
        exact ⟨by nlinarith, by nlinarith⟩
      · have hle0 : (f i).linear v ≤ 0 := not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hfq_pos : 0 < f i p.1 := by
          have h1 := affineMap_pos_on_interior hQ (f i) (hf_nn i) (hf_nz i) hqε₁
          rw [affineMap_apply_add_smul] at h1
          nlinarith
        by_cases hiS : i ∈ S
        · have hx0 : p.2 i = 0 := (Finset.mem_filter.mp hiS).2
          have hden : 0 < 1 - (f i).linear v := by linarith
          filter_upwards [Ioo_mem_nhdsGT (div_pos hfq_pos hden)] with t ht
          simp only [uOf, hi, hiS, ↓reduceIte, affineMap_apply_add_smul, hx0, zero_add, mul_one]
          have hlt : t * (1 - (f i).linear v) < f i p.1 := (lt_div_iff₀ hden).mp ht.2
          exact ⟨ht.1, by linarith⟩
        · have hxpos : 0 < p.2 i := by
            refine lt_of_le_of_ne (hpK.2 i).1 (Ne.symm fun h0 => hiS ?_)
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, h0⟩
          have hden : 0 < 1 - (f i).linear v := by linarith
          filter_upwards [Ioo_mem_nhdsGT (div_pos hxpos hden)] with t ht
          simp only [uOf, hi, hiS, ↓reduceIte, affineMap_apply_add_smul]
          have hlt : t * (1 - (f i).linear v) < p.2 i := (lt_div_iff₀ hden).mp ht.2
          have hx1 := (hpK.2 i).2
          exact ⟨by linarith, by nlinarith [ht.1]⟩
    have hall : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < t ∧ p.1 + t • v ∈ interior Q ∧
          ∀ i : Fin r, 0 < p.2 i + t * uOf v S i ∧ p.2 i + t * uOf v S i < f i (p.1 + t • v) := by
      filter_upwards [self_mem_nhdsWithin, hq_ev,
        Filter.eventually_all.mpr hcoord_ev] with t ht1 ht2 ht3
      exact ⟨ht1, ht2, ht3⟩
    obtain ⟨t, ht0, htq, htc⟩ := hall.exists
    refine ⟨t, ht0, ?_⟩
    rw [hIntK]
    exact ⟨htq, fun i => htc i⟩
  exact ⟨(minLights_le_of_illuminatesSet hEill).trans hEcard, hsum_le⟩

private lemma interior_unitCube (k : ℕ) :
    interior (unitCube k) = {x : Fin k → ℝ | ∀ j, 0 < x j ∧ x j < 1} := by
  have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  rw [hpi, interior_pi_set Set.finite_univ]
  ext x; simp [interior_Icc]

private def cornerVec {k : ℕ} (b : Fin k → Bool) : Fin k → ℝ :=
  fun j => if b j then 1 else 0

private lemma cornerVec_mem_unitCube {k : ℕ} (b : Fin k → Bool) :
    cornerVec b ∈ unitCube k := fun j => by
  dsimp [cornerVec]; split_ifs <;> simp

private lemma illuminates_unitCube_corner_iff {k : ℕ} (hk : 1 ≤ k) (b : Fin k → Bool)
    (v : Fin k → ℝ) :
    Illuminates (unitCube k) v (cornerVec b) ↔
      ∀ j : Fin k, if b j then v j < 0 else 0 < v j := by
  rw [Illuminates, interior_unitCube]
  constructor
  · rintro ⟨_, ε, hε, hmem⟩ j
    have hj := hmem j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerVec] at hj
    cases hb : b j <;> simp [hb] at hj ⊢
    · nlinarith
    · nlinarith
  · intro hv
    have hv_ne : v ≠ 0 := by
      intro h0
      have h := hv ⟨0, hk⟩
      have h0' : v ⟨0, hk⟩ = 0 := congr_fun h0 ⟨0, hk⟩
      cases hb : b ⟨0, hk⟩ <;> simp [hb, h0'] at h
    let ε : ℝ := 1 / (2 * (‖v‖ + 1))
    have hε : 0 < ε := by positivity
    refine ⟨hv_ne, ε, hε, fun j => ?_⟩
    have hj := hv j
    have hvn : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    have hprod : ε * |v j| < 1 := by
      calc ε * |v j| ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_left hvn hε.le
        _ < ε * (‖v‖ + 1) := by gcongr; linarith
        _ = 1 / 2 := by dsimp [ε]; field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
        _ < 1 := by norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerVec]
    cases hb : b j <;> simp [hb] at hj ⊢
    · rw [abs_of_pos hj] at hprod; exact ⟨mul_pos hε hj, hprod⟩
    · rw [abs_of_neg hj] at hprod; exact ⟨by linarith, by nlinarith⟩

private lemma maxCornerInc_attained {k r : ℕ} (hk : 1 ≤ k)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ) (b : Fin k → Bool) :
    (∃ v : Fin k → ℝ, Illuminates (unitCube k) v (cornerVec b) ∧
      incCount f v = maxCornerInc f (cornerVec b)) ∧
    (∀ v : Fin k → ℝ, Illuminates (unitCube k) v (cornerVec b) →
      incCount f v ≤ maxCornerInc f (cornerVec b)) := by
  let S : Set ℕ := {m : ℕ | ∃ v : Fin k → ℝ, Illuminates (unitCube k) v (cornerVec b) ∧ incCount f v = m}
  have hSne : S.Nonempty := by
    let v₀ : Fin k → ℝ := fun j => if b j then -1 else 1
    refine ⟨incCount f v₀, v₀, ?_, rfl⟩
    rw [illuminates_unitCube_corner_iff hk]
    intro j; cases hb : b j <;> simp [v₀, hb]
  have hSbdd : BddAbove S := ⟨r, by
    rintro m ⟨v, _, rfl⟩
    exact (Finset.card_filter_le _ _).trans (by simp)⟩
  exact ⟨Nat.sSup_mem hSne hSbdd, fun v hv => le_csSup hSbdd ⟨v, hv, rfl⟩⟩

private lemma cube_exact_formula {k r : ℕ} (hk : 1 ≤ k)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf_nn : ∀ i, ∀ q ∈ unitCube k, 0 ≤ f i q) (hf_nz : ∀ i, ∃ q ∈ unitCube k, 0 < f i q) :
    illuminationNumber (affineWidthBox (unitCube k) f) =
      ∑ q : Fin k → Bool, 2 ^ (r - maxCornerInc f (cornerVec q)) := by
  let K := affineWidthBox (unitCube k) f
  have hK : IsConvexBody K := isConvexBody_affineWidthBox (unitCube_isConvexBody k) f hf_nn hf_nz
  have hIntK := interior_affineWidthBox (unitCube_isConvexBody k) f
  apply le_antisymm
  · choose vB hvB_ill hvB_eq using fun b : Fin k → Bool => (maxCornerInc_attained hk f b).1
    have hvB_inj : Function.Injective vB := by
      intro b₁ b₂ heq
      ext j
      have h1 := (illuminates_unitCube_corner_iff hk b₁ (vB b₁)).mp (hvB_ill b₁) j
      have h2 := (illuminates_unitCube_corner_iff hk b₂ (vB b₂)).mp (hvB_ill b₂) j
      rw [heq] at h1
      cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp [hb1, hb2] at h1 h2 ⊢ <;> linarith
    let D : Finset (Fin k → ℝ) := Finset.univ.image vB
    have hDill : IlluminatesSet (unitCube k) D (frontier (unitCube k)) := by
      intro x hx
      have hxC : x ∈ unitCube k := (unitCube_isConvexBody k).frontier_subset hx
      let b : Fin k → Bool := fun j => decide (x j = 1)
      refine ⟨vB b, Finset.mem_image_of_mem _ (Finset.mem_univ b), (hvB_ill b).1, ?_⟩
      have hv := (illuminates_unitCube_corner_iff hk b (vB b)).mp (hvB_ill b)
      have hcoord : ∀ j : Fin k, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < x j + t * vB b j ∧ x j + t * vB b j < 1 := by
        intro j
        have hj := hv j
        by_cases hx1 : x j = 1
        · have hbj : b j = true := by simp [b, hx1]
          simp only [hbj, ↓reduceIte] at hj
          have hpos : 0 < -vB b j := by linarith
          filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hpos)] with t ht
          have hlt : t * (-vB b j) < 1 := (lt_div_iff₀ hpos).mp ht.2
          rw [hx1]; exact ⟨by linarith, by nlinarith [ht.1]⟩
        · have hbj : b j = false := by simp [b, hx1]
          simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hj
          have hxlt : 0 < 1 - x j := sub_pos.mpr (lt_of_le_of_ne (hxC j).2 hx1)
          filter_upwards [Ioo_mem_nhdsGT (div_pos hxlt hj)] with t ht
          have hlt : t * vB b j < 1 - x j := (lt_div_iff₀ hj).mp ht.2
          exact ⟨by nlinarith [(hxC j).1, ht.1], by linarith⟩
      have hall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          0 < t ∧ ∀ j : Fin k, 0 < x j + t * vB b j ∧ x j + t * vB b j < 1 := by
        filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hcoord] with t ht1 ht2
        exact ⟨ht1, ht2⟩
      obtain ⟨t, ht0, htc⟩ := hall.exists
      refine ⟨t, ht0, ?_⟩
      rw [interior_unitCube]; exact htc
    have hup := (upper_bound_of_illuminatesSet hk (unitCube_isConvexBody k) f hf_nn hf_nz D hDill).1
    refine hup.trans (le_of_eq ?_)
    rw [Finset.sum_image (fun b₁ _ b₂ _ h => hvB_inj h)]
    exact Finset.sum_congr rfl fun b _ => by rw [hvB_eq b]
  · have hdimK : 1 ≤ Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) := by
      simp [Module.finrank_prod]; omega
    obtain ⟨U, hUcard, hUill⟩ := exists_minLights_attained hdimK hK hK.frontier_subset
    change U.card = illuminationNumber K at hUcard
    rw [← hUcard]
    let Ub : (Fin k → Bool) → Finset ((Fin k → ℝ) × (Fin r → ℝ)) := fun b =>
      U.filter fun p => Illuminates (unitCube k) p.1 (cornerVec b)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k → Bool)) Ub := by
      intro b₁ _ b₂ _ hne
      change Disjoint (Ub b₁) (Ub b₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (illuminates_unitCube_corner_iff hk b₁ p.1).mp (Finset.mem_filter.mp hp1).2
      have h2 := (illuminates_unitCube_corner_iff hk b₂ p.1).mp (Finset.mem_filter.mp hp2).2
      have hdiff : ∃ j, b₁ j ≠ b₂ j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hdiff
      have h1j := h1 j; have h2j := h2 j
      cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp [hb1, hb2] at h1j h2j hj <;> linarith
    have hsum_le_U : ∑ b : Fin k → Bool, (Ub b).card ≤ U.card := by
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card ?_
      intro p hp
      obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpb).1
    refine (Finset.sum_le_sum fun b _ => ?_).trans hsum_le_U
    let q := cornerVec b
    let C0 : Finset (Fin r) := Finset.univ.filter fun i : Fin r => f i q = 0
    let Cp : Finset (Fin r) := Finset.univ \ C0
    let pt : Finset (Fin r) → (Fin k → ℝ) × (Fin r → ℝ) := fun S =>
      (q, fun i => if i ∈ S then f i q else 0)
    have hpt_fr : ∀ S ∈ Cp.powerset, pt S ∈ frontier K := by
      intro S _
      rw [hK.frontier_eq_sdiff]
      refine ⟨⟨cornerVec_mem_unitCube b, fun i => ?_⟩, fun hint => ?_⟩
      · dsimp [pt]; split_ifs
        · exact ⟨hf_nn i q (cornerVec_mem_unitCube b), le_rfl⟩
        · exact ⟨le_rfl, hf_nn i q (cornerVec_mem_unitCube b)⟩
      · rw [hIntK] at hint
        have hj := (interior_unitCube k ▸ hint.1) ⟨0, hk⟩
        dsimp [pt, q, cornerVec] at hj
        cases hb : b ⟨0, hk⟩ <;> simp [hb] at hj
    have hcov : ∀ S ∈ Cp.powerset, ∃ p ∈ Ub b, Illuminates K p (pt S) := by
      intro S hS
      obtain ⟨p, hpU, hpill⟩ := hUill (pt S) (hpt_fr S hS)
      refine ⟨p, Finset.mem_filter.mpr ⟨hpU, ?_⟩, hpill⟩
      rcases hpill with ⟨_, ε, hε, hmem⟩
      rw [hIntK] at hmem
      refine ⟨?_, ε, hε, hmem.1⟩
      intro hv0
      have h0 := (interior_unitCube k ▸ hmem.1) ⟨0, hk⟩
      simp [pt, q, cornerVec, hv0] at h0
      cases hb : b ⟨0, hk⟩ <;> simp [hb] at h0
    have hcard_p : ∀ p ∈ Ub b,
        (Cp.powerset.filter fun S => Illuminates K p (pt S)).card ≤
          2 ^ (Cp.card - (r - maxCornerInc f q)) := by
      intro p hpUb
      have hvill : Illuminates (unitCube k) p.1 q := (Finset.mem_filter.mp hpUb).2
      let Ipos : Finset (Fin r) := Finset.univ.filter fun i : Fin r => 0 < (f i).linear p.1
      have hC0_sub : C0 ⊆ Ipos := by
        intro i hi
        have hfq0 : f i q = 0 := (Finset.mem_filter.mp hi).2
        rcases hvill with ⟨_, ε, hε, hmem⟩
        have hpos := affineMap_pos_on_interior (unitCube_isConvexBody k) (f i) (hf_nn i) (hf_nz i) hmem
        rw [affineMap_apply_add_smul, hfq0, zero_add] at hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by nlinarith⟩
      let G : Finset (Fin r) := Finset.univ \ Ipos
      have hG_sub : G ⊆ Cp := by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hi0 => (Finset.mem_sdiff.mp hi).2 (hC0_sub hi0)⟩
      let Gneg : Finset (Fin r) := G.filter fun i => p.2 i < 0
      have hsub_img : (Cp.powerset.filter fun S => Illuminates K p (pt S)) ⊆
          (Cp \ G).powerset.image fun A => A ∪ Gneg := by
        intro S hS
        obtain ⟨hSpow, hSill⟩ := Finset.mem_filter.mp hS
        have hSCp : S ⊆ Cp := Finset.mem_powerset.mp hSpow
        refine Finset.mem_image.mpr ⟨S \ G, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSCp subset_rfl), ?_⟩
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Gneg]
        rcases hSill with ⟨_, ε, hε, hmem⟩
        rw [hIntK] at hmem
        constructor
        · rintro (⟨hiS, _⟩ | ⟨hiG, hipneg⟩)
          · exact hiS
          · by_contra hiS
            have hci := (hmem.2 i).1
            simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              pt, hiS, ↓reduceIte, zero_add] at hci
            nlinarith
        · intro hiS
          by_cases hiG : i ∈ G
          · right
            refine ⟨hiG, ?_⟩
            have hle0 : (f i).linear p.1 ≤ 0 := not_lt.mp fun h =>
              (Finset.mem_sdiff.mp hiG).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            have hci := (hmem.2 i).2
            simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, pt, hiS, ↓reduceIte, affineMap_apply_add_smul] at hci
            nlinarith
          · exact Or.inl ⟨hiS, hiG⟩
      have hle_inc : incCount f p.1 ≤ maxCornerInc f q :=
        (maxCornerInc_attained hk f b).2 p.1 hvill
      have hG_card : G.card = r - incCount f p.1 := by
        rw [Finset.card_sdiff, Finset.inter_univ]; simp [incCount, Ipos]
      have hCpG : (Cp \ G).card ≤ Cp.card - (r - maxCornerInc f q) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hG_sub, hG_card]
        omega
      calc (Cp.powerset.filter fun S => Illuminates K p (pt S)).card
          ≤ ((Cp \ G).powerset.image fun A => A ∪ Gneg).card := Finset.card_le_card hsub_img
        _ ≤ (Cp \ G).powerset.card := Finset.card_image_le
        _ = 2 ^ (Cp \ G).card := Finset.card_powerset _
        _ ≤ 2 ^ (Cp.card - (r - maxCornerInc f q)) := Nat.pow_le_pow_right (by norm_num) hCpG
    have hrm_le_Cp : r - maxCornerInc f q ≤ Cp.card := by
      obtain ⟨v₀, hv₀ill, hv₀eq⟩ := (maxCornerInc_attained hk f b).1
      let Ipos₀ : Finset (Fin r) := Finset.univ.filter fun i : Fin r => 0 < (f i).linear v₀
      have hC0_sub : C0 ⊆ Ipos₀ := by
        intro i hi
        have hfq0 : f i q = 0 := (Finset.mem_filter.mp hi).2
        rcases hv₀ill with ⟨_, ε, hε, hmem⟩
        have hpos := affineMap_pos_on_interior (unitCube_isConvexBody k) (f i) (hf_nn i) (hf_nz i) hmem
        rw [affineMap_apply_add_smul, hfq0, zero_add] at hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by nlinarith⟩
      have hC0_le : C0.card ≤ maxCornerInc f q := by
        rw [← hv₀eq]; exact Finset.card_le_card hC0_sub
      have hCp_card : Cp.card = r - C0.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]; simp
      omega
    have hpow_le : 2 ^ Cp.card ≤ (Ub b).card * 2 ^ (Cp.card - (r - maxCornerInc f q)) := by
      have hsub : Cp.powerset ⊆ (Ub b).biUnion fun p => Cp.powerset.filter fun S => Illuminates K p (pt S) := by
        intro S hS
        obtain ⟨p, hpUb, hpill⟩ := hcov S hS
        exact Finset.mem_biUnion.mpr ⟨p, hpUb, Finset.mem_filter.mpr ⟨hS, hpill⟩⟩
      calc 2 ^ Cp.card = Cp.powerset.card := (Finset.card_powerset _).symm
        _ ≤ ((Ub b).biUnion fun p => Cp.powerset.filter fun S => Illuminates K p (pt S)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ Ub b, (Cp.powerset.filter fun S => Illuminates K p (pt S)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Ub b, 2 ^ (Cp.card - (r - maxCornerInc f q)) :=
            Finset.sum_le_sum fun p hp => hcard_p p hp
        _ = (Ub b).card * 2 ^ (Cp.card - (r - maxCornerInc f q)) := by simp
    have hsplit : 2 ^ Cp.card = 2 ^ (r - maxCornerInc f q) * 2 ^ (Cp.card - (r - maxCornerInc f q)) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hrm_le_Cp]
    rw [hsplit] at hpow_le
    exact Nat.le_of_mul_le_mul_right hpow_le (Nat.pos_of_ne_zero (by positivity))

private lemma isParallelotope_affineWidthBox_of_const {k r : ℕ}
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf_nz : ∀ i, ∃ q ∈ unitCube k, 0 < f i q)
    (hconst : ∀ i, (f i).linear = 0) :
    IsParallelotope (affineWidthBox (unitCube k) f) := by
  have hc_pos : ∀ i, 0 < f i 0 := fun i => by
    obtain ⟨q, _, hpos⟩ := hf_nz i
    have h := affineMap_apply_add_smul (f i) 0 q 1
    simp [hconst i] at h
    linarith
  have hf_eq : ∀ i q, f i q = f i 0 := fun i q => by
    have h := affineMap_apply_add_smul (f i) 0 q 1
    simp [hconst i] at h
    exact h
  have hdim : Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) = k + r := by
    simp [Module.finrank_prod]
  let eqv1 : (Fin (Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ))) → ℝ) ≃ₗ[ℝ] (Fin (k + r) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim.symm)
  let eqv2 : (Fin (k + r) → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) × (Fin r → ℝ) :=
    { toFun := fun u => (fun j => u (finSumFinEquiv (Sum.inl j)),
        fun i => u (finSumFinEquiv (Sum.inr i)))
      invFun := fun p s => Sum.elim p.1 p.2 (finSumFinEquiv.symm s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => by
        ext s; obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective s <;> simp
      right_inv := fun p => by
        ext <;> simp }
  let scale : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] ((Fin k → ℝ) × (Fin r → ℝ)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ _)
      { toFun := fun x i => f i 0 * x i
        map_add' := fun x y => by ext i; simp [mul_add]
        map_smul' := fun c x => by ext i; simp; ring
        invFun := fun x i => (f i 0)⁻¹ * x i
        left_inv := fun x => by ext i; simp [inv_mul_cancel_left₀ (hc_pos i).ne']
        right_inv := fun x => by ext i; simp [mul_inv_cancel_left₀ (hc_pos i).ne'] }
  refine ⟨(eqv1.trans (eqv2.trans scale)).toAffineEquiv, ?_⟩
  ext p
  simp only [Set.mem_image, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun j => ?_, fun i => ?_⟩
    · exact hu ((finCongr hdim.symm) (finSumFinEquiv (Sum.inl j)))
    · have hi : u ((finCongr hdim.symm) (finSumFinEquiv (Sum.inr i))) ∈ Icc (0 : ℝ) 1 :=
        hu ((finCongr hdim.symm) (finSumFinEquiv (Sum.inr i)))
      have hpos := hc_pos i
      change 0 ≤ f i 0 * u ((finCongr hdim.symm) (finSumFinEquiv (Sum.inr i))) ∧
        f i 0 * u ((finCongr hdim.symm) (finSumFinEquiv (Sum.inr i))) ≤
          f i (scale (eqv2 (eqv1 u))).1
      rw [hf_eq i (scale (eqv2 (eqv1 u))).1]
      exact ⟨mul_nonneg hpos.le hi.1, by nlinarith [hi.2]⟩
  · intro hp
    let w : (Fin k → ℝ) × (Fin r → ℝ) := (p.1, fun i => (f i 0)⁻¹ * p.2 i)
    refine ⟨eqv1.symm (eqv2.symm w), fun t => ?_, ?_⟩
    · change (eqv2.symm w) ((finCongr hdim.symm).symm t) ∈ Icc (0 : ℝ) 1
      generalize (finCongr hdim.symm).symm t = s
      obtain ⟨j | i, rfl⟩ := finSumFinEquiv.surjective s
      · simp only [eqv2, LinearEquiv.coe_symm_mk, Equiv.symm_apply_apply, Sum.elim_inl, w]
        exact hp.1 j
      · simp only [eqv2, LinearEquiv.coe_symm_mk, Equiv.symm_apply_apply, Sum.elim_inr, w]
        have hpos := hc_pos i
        have hpi := hp.2 i; rw [hf_eq i] at hpi
        exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) hpi.1,
          by rw [inv_mul_le_iff₀ hpos]; linarith [hpi.2]⟩
    · simp only [LinearEquiv.apply_symm_apply]
      ext i
      · rfl
      · change f i 0 * ((f i 0)⁻¹ * p.2 i) = p.2 i
        rw [mul_inv_cancel_left₀ (hc_pos i).ne']

private lemma cube_nonconst_bound {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf_nn : ∀ i, ∀ q ∈ unitCube k, 0 ≤ f i q) (hf_nz : ∀ i, ∃ q ∈ unitCube k, 0 < f i q)
    (hnc : ¬ ∀ i, (f i).linear = 0) :
    illuminationNumber (affineWidthBox (unitCube k) f) ≤ 3 * 2 ^ (k + r - 2) ∧
    ¬ IsParallelotope (affineWidthBox (unitCube k) f) := by
  push Not at hnc
  obtain ⟨i₀, hi₀⟩ := hnc
  have hj₀ : ∃ j₀ : Fin k, (f i₀).linear (Pi.single j₀ (1 : ℝ)) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hi₀
    apply LinearMap.ext; intro x
    have hx : x = ∑ j : Fin k, x j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
  obtain ⟨j₀, hj₀ne⟩ := hj₀
  let α : ℝ := (f i₀).linear (Pi.single j₀ (1 : ℝ))
  let s₀ : Bool := decide (α < 0)
  have hgood : ∀ b : Fin k → Bool, b j₀ = s₀ → 1 ≤ maxCornerInc f (cornerVec b) := by
    intro b hbs
    let v₀ : Fin k → ℝ := fun j => if b j then -1 else 1
    let β : ℝ := (f i₀).linear v₀
    let M : ℝ := (|β| + 1) / |α|
    have hMpos : 0 < M := div_pos (by positivity) (abs_pos.mpr hj₀ne)
    let sg : ℝ := if s₀ then -1 else 1
    let v : Fin k → ℝ := v₀ + (sg * M) • Pi.single j₀ (1 : ℝ)
    have hvill : Illuminates (unitCube k) v (cornerVec b) := by
      rw [illuminates_unitCube_corner_iff hk]
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp only [v, v₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
          hbs]
        cases hs : s₀ <;> simp [sg, hs] <;> linarith
      · simp only [v, v₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj,
          mul_zero, add_zero]
        cases hb : b j <;> simp
    have hvpos : 0 < (f i₀).linear v := by
      simp only [v, map_add, map_smul, smul_eq_mul]
      change 0 < β + sg * M * α
      have hsgα : sg * α = |α| := by
        dsimp [sg, s₀]
        by_cases hlt : α < 0
        · simp [hlt, abs_of_neg hlt]
        · simp [hlt, abs_of_nonneg (not_lt.mp hlt)]
      have hcalc : sg * M * α = |β| + 1 := by
        calc sg * M * α = M * (sg * α) := by ring
          _ = ((|β| + 1) / |α|) * |α| := by rw [hsgα]
          _ = |β| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hj₀ne)
      linarith [neg_abs_le β]
    have h1 : 1 ≤ incCount f v := Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hvpos⟩⟩
    exact h1.trans ((maxCornerInc_attained hk f b).2 v hvill)
  have hform := cube_exact_formula hk f hf_nn hf_nz
  let Sgood : Finset (Fin k → Bool) := Finset.univ.filter fun b => b j₀ = s₀
  let Sbad : Finset (Fin k → Bool) := Finset.univ.filter fun b => b j₀ ≠ s₀
  have hcard_good : Sgood.card = 2 ^ (k - 1) := by
    let e : {b : Fin k → Bool // b j₀ = s₀} ≃ (Finset.univ.erase j₀ → Bool) :=
      { toFun := fun b j => b.1 j.1
        invFun := fun g => ⟨fun j => if h : j = j₀ then s₀ else g ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩, by simp⟩
        left_inv := fun b => by
          ext j; by_cases h : j = j₀
          · subst h; simp [b.2]
          · simp [h]
        right_inv := fun g => by
          ext ⟨j, hj⟩; simp [(Finset.mem_erase.mp hj).1] }
    have h1 : Sgood.card = Fintype.card {b : Fin k → Bool // b j₀ = s₀} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hcard_bad : Sbad.card = 2 ^ (k - 1) := by
    have hdisj : Disjoint Sgood Sbad := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : Sgood ∪ Sbad = Finset.univ := by
      ext b; simp [Sgood, Sbad, em]
    have hadd : Sgood.card + Sbad.card = (Finset.univ : Finset (Fin k → Bool)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have htot : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have h2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    omega
  have hbound : illuminationNumber (affineWidthBox (unitCube k) f) ≤ 3 * 2 ^ (k + r - 2) := by
    rw [hform, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k → Bool => b j₀ = s₀)]
    have h1 : ∑ b ∈ Sgood, 2 ^ (r - maxCornerInc f (cornerVec b)) ≤ 2 ^ (k - 1) * 2 ^ (r - 1) := by
      calc ∑ b ∈ Sgood, 2 ^ (r - maxCornerInc f (cornerVec b))
          ≤ ∑ _b ∈ Sgood, 2 ^ (r - 1) :=
            Finset.sum_le_sum fun b hb => Nat.pow_le_pow_right (by norm_num)
              (Nat.sub_le_sub_left (hgood b (Finset.mem_filter.mp hb).2) r)
        _ = 2 ^ (k - 1) * 2 ^ (r - 1) := by simp [hcard_good]
    have h2 : ∑ b ∈ Sbad, 2 ^ (r - maxCornerInc f (cornerVec b)) ≤ 2 ^ (k - 1) * 2 ^ r := by
      calc ∑ b ∈ Sbad, 2 ^ (r - maxCornerInc f (cornerVec b))
          ≤ ∑ _b ∈ Sbad, 2 ^ r :=
            Finset.sum_le_sum fun b _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le r _)
        _ = 2 ^ (k - 1) * 2 ^ r := by simp [hcard_bad]
    have halg : 2 ^ (k - 1) * 2 ^ (r - 1) + 2 ^ (k - 1) * 2 ^ r = 3 * 2 ^ (k + r - 2) := by
      have hr2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hr]
      have hkr : k - 1 + (r - 1) = k + r - 2 := by omega
      calc 2 ^ (k - 1) * 2 ^ (r - 1) + 2 ^ (k - 1) * 2 ^ r
          = 2 ^ (k - 1) * 2 ^ (r - 1) + 2 ^ (k - 1) * (2 ^ (r - 1) * 2) := by rw [hr2]
        _ = 3 * (2 ^ (k - 1) * 2 ^ (r - 1)) := by ring
        _ = 3 * 2 ^ (k + r - 2) := by rw [← pow_add, hkr]
    exact (add_le_add h1 h2).trans (le_of_eq halg)
  refine ⟨hbound, fun hpar => ?_⟩
  have hdim : Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) = k + r := by
    simp [Module.finrank_prod]
  have hIeq : illuminationNumber (affineWidthBox (unitCube k) f) = 2 ^ (k + r) := by
    have := hpar.illuminationNumber (by rw [hdim]; omega)
    rwa [hdim] at this
  have hlt : 3 * 2 ^ (k + r - 2) < 2 ^ (k + r) := by
    have hpow : 2 ^ (k + r) = 4 * 2 ^ (k + r - 2) := by
      conv_lhs => rw [show k + r = (k + r - 2) + 2 by omega, pow_add]
      ring
    have hpos : 0 < 2 ^ (k + r - 2) := by positivity
    omega
  omega

private def affineEquivProdMap {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    (e₁ : E₁ ≃ᵃ[ℝ] F₁) (e₂ : E₂ ≃ᵃ[ℝ] F₂) : (E₁ × E₂) ≃ᵃ[ℝ] (F₁ × F₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun p := (e₁.symm p.1, e₂.symm p.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv p := Prod.ext (e₁.apply_symm_apply p.1) (e₂.apply_symm_apply p.2)
  linear := e₁.linear.prodCongr e₂.linear
  map_vadd' p v := Prod.ext (e₁.map_vadd p.1 v.1) (e₂.map_vadd p.2 v.2)

end Sec5BoxesAux

@[expose] public section

/-- Theorem 1.4(3) (General base `Q` and exact cube formula):
For `k, r ≥ 1`, any convex body `Q ⊆ ℝ^k`, and affine `f : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ`
nonnegative and not identically zero on `Q`:
1. `K = affineWidthBox Q f` is a convex body.
2. For any finite illuminating list `D` for `Q`,
   `I(K) ≤ ∑ v ∈ D, 2 ^ (r - incCount f v) ≤ 2 ^ r * D.card`.
3. `I(K) ≤ 2 ^ r * I(Q)` and `OrdinaryHadwiger Q → OrdinaryHadwiger K`.
4. When `Q = unitCube k`,
   `I(K) = ∑ q : Fin k → Bool, 2 ^ (r - maxCornerInc f (fun j => if q j then 1 else 0))`,
   and `I(K) ≤ 3 * 2 ^ (k + r - 2)` unless all `f_i` are constant (in which case `K` is a
   parallelotope). -/
theorem theorem_1_4_part3_boxes {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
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
        illuminationNumber K ≤ 3 * 2 ^ (k + r - 2) ∧ ¬ IsParallelotope K)) := by
  dsimp only
  have hBody : IsConvexBody (affineWidthBox Q f) :=
    Sec5BoxesAux.isConvexBody_affineWidthBox hQ f hf_nn hf_nz
  have hUp : ∀ D : Finset (Fin k → ℝ), IlluminatesSet Q D (frontier Q) →
      illuminationNumber (affineWidthBox Q f) ≤ ∑ v ∈ D, 2 ^ (r - incCount f v) ∧
      ∑ v ∈ D, 2 ^ (r - incCount f v) ≤ 2 ^ r * D.card :=
    fun D hD => Sec5BoxesAux.upper_bound_of_illuminatesSet hk hQ f hf_nn hf_nz D hD
  have hI_le : illuminationNumber (affineWidthBox Q f) ≤ 2 ^ r * illuminationNumber Q := by
    have hdimQ : 1 ≤ Module.finrank ℝ (Fin k → ℝ) := by simp; omega
    obtain ⟨D, hDcard, hDill⟩ := exists_minLights_attained hdimQ hQ hQ.frontier_subset
    have h := hUp D hDill
    have hcard' : D.card = illuminationNumber Q := hDcard
    rw [← hcard']
    exact h.1.trans h.2
  have hCube : Q = unitCube k →
      illuminationNumber (affineWidthBox Q f) =
        ∑ q : Fin k → Bool, 2 ^ (r - maxCornerInc f (fun j => if q j then 1 else 0)) ∧
      ((∀ i, (f i).linear = 0) → IsParallelotope (affineWidthBox Q f)) ∧
      (¬ (∀ i, (f i).linear = 0) →
        illuminationNumber (affineWidthBox Q f) ≤ 3 * 2 ^ (k + r - 2) ∧
        ¬ IsParallelotope (affineWidthBox Q f)) := by
    rintro rfl
    exact ⟨Sec5BoxesAux.cube_exact_formula hk f hf_nn hf_nz,
      Sec5BoxesAux.isParallelotope_affineWidthBox_of_const f hf_nz,
      Sec5BoxesAux.cube_nonconst_bound hk hr f hf_nn hf_nz⟩
  have hHad : OrdinaryHadwiger Q → OrdinaryHadwiger (affineWidthBox Q f) := by
    intro hHQ
    have hdimQ : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    have hdimK : Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) = k + r := by
      simp [Module.finrank_prod]
    by_cases hQpar : IsParallelotope Q
    · obtain ⟨e0, he0⟩ := hQpar
      let eqv : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin (Module.finrank ℝ (Fin k → ℝ)) → ℝ) :=
        (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)).toAffineEquiv
      let e : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) := eqv.trans e0
      have he_img : e '' unitCube k = Q := by
        rw [← he0]; ext y; simp only [e, AffineEquiv.trans_apply, Set.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨eqv u, fun i => hu (finCongr hdimQ i), rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨eqv.symm w, fun i => hw ((finCongr hdimQ).symm i), by rw [eqv.apply_symm_apply]⟩
      let f' : Fin r → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun i => (f i).comp e.toAffineMap
      have hf'_nn : ∀ i, ∀ q ∈ unitCube k, 0 ≤ f' i q := fun i q hq =>
        hf_nn i (e q) (he_img ▸ Set.mem_image_of_mem e hq)
      have hf'_nz : ∀ i, ∃ q ∈ unitCube k, 0 < f' i q := fun i => by
        obtain ⟨q, hqQ, hpos⟩ := hf_nz i
        rw [← he_img] at hqQ
        obtain ⟨u, hu, rfl⟩ := hqQ
        exact ⟨u, hu, hpos⟩
      let Eaff : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵃ[ℝ] ((Fin k → ℝ) × (Fin r → ℝ)) :=
        Sec5BoxesAux.affineEquivProdMap e (AffineEquiv.refl ℝ (Fin r → ℝ))
      have hK_eq : Eaff '' affineWidthBox (unitCube k) f' = affineWidthBox Q f := by
        ext ⟨q, x⟩
        simp only [Set.mem_image, affineWidthBox, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨u, y⟩, ⟨hu, hy⟩, hEq⟩
          have h1 : e u = q := congr_arg Prod.fst hEq
          have h2 : y = x := congr_arg Prod.snd hEq
          subst h1; subst h2
          exact ⟨he_img ▸ Set.mem_image_of_mem e hu, hy⟩
        · rintro ⟨hqQ, hx⟩
          rw [← he_img] at hqQ
          obtain ⟨u, hu, rfl⟩ := hqQ
          exact ⟨(u, x), ⟨hu, hx⟩, rfl⟩
      rw [← hK_eq, ordinaryHadwiger_affineEquiv_iff Eaff]
      by_cases hconst : ∀ i, (f' i).linear = 0
      · have hpar' := Sec5BoxesAux.isParallelotope_affineWidthBox_of_const f' hf'_nz hconst
        have hI' := hpar'.illuminationNumber (by rw [hdimK]; omega)
        exact ⟨hI'.le, ⟨fun _ => hpar', fun _ => hI'⟩⟩
      · obtain ⟨hle, hnp⟩ := Sec5BoxesAux.cube_nonconst_bound hk hr f' hf'_nn hf'_nz hconst
        have hlt : 3 * 2 ^ (k + r - 2) < 2 ^ (k + r) := by
          have hpow : 2 ^ (k + r) = 4 * 2 ^ (k + r - 2) := by
            conv_lhs => rw [show k + r = (k + r - 2) + 2 by omega, pow_add]
            ring
          have hpos : 0 < 2 ^ (k + r - 2) := by positivity
          omega
        unfold OrdinaryHadwiger
        rw [hdimK]
        exact ⟨by omega, ⟨fun h => absurd h (by omega), fun hp => absurd hp hnp⟩⟩
    · have hQlt : illuminationNumber Q < 2 ^ k := by
        rcases hHQ with ⟨hle, hiff⟩
        rw [hdimQ] at hle hiff
        exact lt_of_le_of_ne hle (fun heq => hQpar (hiff.mp heq))
      have hKlt : illuminationNumber (affineWidthBox Q f) < 2 ^ (k + r) := by
        calc illuminationNumber (affineWidthBox Q f)
            ≤ 2 ^ r * illuminationNumber Q := hI_le
          _ < 2 ^ r * 2 ^ k := Nat.mul_lt_mul_of_pos_left hQlt (by positivity)
          _ = 2 ^ (k + r) := by rw [← pow_add, add_comm]
      unfold OrdinaryHadwiger
      rw [hdimK]
      refine ⟨hKlt.le, ⟨fun heq => absurd heq hKlt.ne, fun hpar => ?_⟩⟩
      have hIeq := hpar.illuminationNumber (by rw [hdimK]; omega)
      rw [hdimK] at hIeq
      exact absurd hIeq hKlt.ne
  exact ⟨hBody, hUp, hI_le, hHad, hCube⟩

/-- One-step affine-interval bundle preserves `IsConvexBody` and `OrdinaryHadwiger`. -/
theorem affineIntervalBundle_ordinaryHadwiger
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K) (hH : OrdinaryHadwiger K)
    (f : E →ᵃ[ℝ] ℝ) (hf_nn : ∀ y ∈ K, 0 ≤ f y) (hf_nz : ∃ y ∈ K, 0 < f y) :
    IsConvexBody (affineIntervalBundle K f) ∧
    OrdinaryHadwiger (affineIntervalBundle K f) := by
  let k := Module.finrank ℝ E
  let eE : E ≃ᵃ[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  let eR : ℝ ≃ᵃ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toAffineEquiv
  let eP : (E × ℝ) ≃ᵃ[ℝ] ((Fin k → ℝ) × (Fin 1 → ℝ)) := Sec5BoxesAux.affineEquivProdMap eE eR
  let Q : Set (Fin k → ℝ) := eE '' K
  let g : Fin 1 → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun _ => f.comp eE.symm.toAffineMap
  have hQ : IsConvexBody Q := hK.affineEquiv eE
  have hHQ : OrdinaryHadwiger Q := (ordinaryHadwiger_affineEquiv_iff eE).mpr hH
  have hg_nn : ∀ i, ∀ q ∈ Q, 0 ≤ g i q := by
    rintro _ _ ⟨y, hy, rfl⟩
    change 0 ≤ f (eE.symm (eE y)); rw [eE.symm_apply_apply]; exact hf_nn y hy
  have hg_nz : ∀ i, ∃ q ∈ Q, 0 < g i q := fun _ => by
    obtain ⟨y, hy, hpos⟩ := hf_nz
    refine ⟨eE y, Set.mem_image_of_mem eE hy, ?_⟩
    change 0 < f (eE.symm (eE y)); rw [eE.symm_apply_apply]; exact hpos
  have himg : eP '' affineIntervalBundle K f = affineWidthBox Q g := by
    ext ⟨q, x⟩
    simp only [Set.mem_image, affineIntervalBundle, affineWidthBox, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hyK, ht0, htf⟩, hEq⟩
      have h1 : eE y = q := congr_arg Prod.fst hEq
      have h2 : eR t = x := congr_arg Prod.snd hEq
      subst h1; subst h2
      refine ⟨Set.mem_image_of_mem eE hyK, fun i => ?_⟩
      fin_cases i
      change 0 ≤ t ∧ t ≤ f (eE.symm (eE y))
      rw [eE.symm_apply_apply]
      exact ⟨ht0, htf⟩
    · rintro ⟨⟨y, hyK, rfl⟩, hx⟩
      have h0 := hx 0
      change 0 ≤ x 0 ∧ x 0 ≤ f (eE.symm (eE y)) at h0
      rw [eE.symm_apply_apply] at h0
      refine ⟨(y, x 0), ⟨hyK, h0.1, h0.2⟩, Prod.ext rfl ?_⟩
      ext i; fin_cases i; rfl
  obtain ⟨hB, _, _, hHad, _⟩ := theorem_1_4_part3_boxes hdim le_rfl hQ g hg_nn hg_nz
  have hBody' : IsConvexBody (affineIntervalBundle K f) := by
    have := hB.affineEquiv eP.symm
    rw [← himg] at this
    simpa [Set.image_image] using this
  have hHad' : OrdinaryHadwiger (affineIntervalBundle K f) := by
    rw [← ordinaryHadwiger_affineEquiv_iff eP, himg]
    exact hHad hHQ
  exact ⟨hBody', hHad'⟩

/-- Corollary 5.3 (Iterated affine-interval bundles): every iterated nonnegative affine-interval
bundle over a base satisfying `OrdinaryHadwiger` is a convex body satisfying `OrdinaryHadwiger`. -/
theorem corollary_5_3_iterated_bundles {d : ℕ} {K : Set (Fin d → ℝ)}
    (h : IteratedAffineBundle K) :
    IsConvexBody K ∧ OrdinaryHadwiger K := by
  induction h with
  | base _ hK₀ hH₀ => exact ⟨hK₀, hH₀⟩
  | @step d K hK f hf_nn hf_nz e ih =>
    have hd : 1 ≤ d := by
      cases hK with
      | base hk₀ _ _ => exact hk₀
      | step _ _ _ _ _ => omega
    have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simp; omega
    obtain ⟨hB, hH⟩ := affineIntervalBundle_ordinaryHadwiger hdim ih.1 ih.2 f hf_nn hf_nz
    exact ⟨hB.affineEquiv e, (ordinaryHadwiger_affineEquiv_iff e).mpr hH⟩

/-- Concrete non-vacuous witnesses for Theorem 1.4(3) (`k = r = 1`, `Q = [0, 1]`):
- Vanishing width `f(q) = q` gives `I(K) = 3`.
- Positive constant width `f(q) = 1` gives `I(K) = 4`. -/
theorem witness_affineWidthBox_1x1 :
    let fVanish : Fin 1 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
      fun _ => (LinearMap.proj (0 : Fin 1)).toAffineMap
    let fConst : Fin 1 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
      fun _ => AffineMap.const ℝ (Fin 1 → ℝ) 1
    illuminationNumber (affineWidthBox (unitCube 1) fVanish) = 3 ∧
    illuminationNumber (affineWidthBox (unitCube 1) fConst) = 4 := by
  dsimp only
  let fVanish : Fin 1 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := fun _ => (LinearMap.proj (0 : Fin 1)).toAffineMap
  let fConst : Fin 1 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := fun _ => AffineMap.const ℝ (Fin 1 → ℝ) 1
  have h1 := (theorem_1_4_part3_boxes (k := 1) (r := 1) le_rfl le_rfl (unitCube_isConvexBody 1)
    fVanish (fun _ q hq => (hq 0).1) (fun _ => ⟨fun _ => 1, fun _ => ⟨by norm_num, le_rfl⟩, by simp [fVanish]⟩)).2.2.2.2 rfl
  have h2 := (theorem_1_4_part3_boxes (k := 1) (r := 1) le_rfl le_rfl (unitCube_isConvexBody 1)
    fConst (fun _ _ _ => by simp [fConst]) (fun _ => ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, by simp [fConst]⟩)).2.2.2.2 rfl
  constructor
  · rw [h1.1]
    let b0 : Fin 1 → Bool := fun _ => false
    let b1 : Fin 1 → Bool := fun _ => true
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
      ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hb : b 0
      · left; ext j; fin_cases j; exact hb
      · right; ext j; fin_cases j; exact hb
    have hne : b0 ≠ b1 := fun h => by have := congr_fun h 0; simp [b0, b1] at this
    rw [huniv, Finset.sum_pair hne]
    have ha0 : maxCornerInc fVanish (Sec5BoxesAux.cornerVec b0) = 1 := by
      apply le_antisymm
      · obtain ⟨v, _, hv⟩ := (Sec5BoxesAux.maxCornerInc_attained (k := 1) le_rfl fVanish b0).1
        rw [← hv]; exact (Finset.card_filter_le _ _).trans (by simp)
      · have hv1 : Illuminates (unitCube 1) (fun _ => 1) (Sec5BoxesAux.cornerVec b0) := by
          rw [Sec5BoxesAux.illuminates_unitCube_corner_iff le_rfl]
          intro j; fin_cases j; simp [b0]
        have hinc : incCount fVanish (fun _ => 1) = 1 := by
          unfold incCount; simp [fVanish]
        calc 1 = incCount fVanish (fun _ => 1) := hinc.symm
          _ ≤ maxCornerInc fVanish (Sec5BoxesAux.cornerVec b0) :=
            (Sec5BoxesAux.maxCornerInc_attained (k := 1) le_rfl fVanish b0).2 (fun _ => 1) hv1
    have ha1 : maxCornerInc fVanish (Sec5BoxesAux.cornerVec b1) = 0 := by
      obtain ⟨v, hvill, hveq⟩ := (Sec5BoxesAux.maxCornerInc_attained (k := 1) le_rfl fVanish b1).1
      rw [← hveq]
      have hvneg : v 0 < 0 := by
        simpa [b1] using (Sec5BoxesAux.illuminates_unitCube_corner_iff le_rfl b1 v).mp hvill 0
      unfold incCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp [fVanish]; linarith
    change 2 ^ (1 - maxCornerInc fVanish (Sec5BoxesAux.cornerVec b0)) +
        2 ^ (1 - maxCornerInc fVanish (Sec5BoxesAux.cornerVec b1)) = 3
    rw [ha0, ha1]; norm_num
  · rw [h2.1]
    have hzero : ∀ b : Fin 1 → Bool, maxCornerInc fConst (Sec5BoxesAux.cornerVec b) = 0 := by
      intro b
      obtain ⟨v, _, hveq⟩ := (Sec5BoxesAux.maxCornerInc_attained (k := 1) le_rfl fConst b).1
      rw [← hveq]; unfold incCount; simp [fConst]
    change ∑ b : Fin 1 → Bool, 2 ^ (1 - maxCornerInc fConst (Sec5BoxesAux.cornerVec b)) = 4
    simp [hzero, Fintype.card_bool]

end

end CubeIllumination
