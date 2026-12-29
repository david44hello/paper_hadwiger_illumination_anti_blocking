-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic
public import CubeIllumination.Sec3AntiBlocking

/-!
# Section 6: Convex Bodies with Varying Anti-Blocking Fibers and Facet-Deletion Obstruction

Proves:
- Lemma 6.1 (`lemma_6_1_var_lift`): varying-list lifting bound `minLights K X ≤ ∑ |L_j|` and
  uniform lifting `I(K) ≤ 2^r * I(Q)`.
- Theorem 1.5(1) (`theorem_1_5_part1`): `I(K) ≤ 2^r * I(Q)`, `OrdinaryHadwiger` transfer, and
  parallelotope rigidity `K = Q × ∏ [0, L_i]` when `Q` is a parallelotope and `I(K) = 2^(k + r)`.
- Theorem 1.5(2) (`theorem_1_5_part2`): sharp missing-corner fiber bound
  `I(K) ≤ (2^r - 2^(r - a)) * I(Q)` for `a ≥ 2`.
- Theorem 1.5(3) (`theorem_1_5_part3`): single-facet-deletion boundedness / dual open halfspace
  obstruction for least-dimensional polytope counterexamples to the ordinary Hadwiger assertion.
-/

open Set Finset Filter Topology
open scoped BigOperators Classical

@[expose] public section

namespace CubeIllumination

/-! ### Private geometric helpers for Section 6 -/

private lemma hasAntiBlockingFibers_zero_mem {k r : ℕ}
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hab : HasAntiBlockingFibers K)
    {q : Fin k → ℝ} (hq : q ∈ Prod.fst '' K) : (q, (0 : Fin r → ℝ)) ∈ K := by
  obtain ⟨⟨q', x⟩, hxK, hqq⟩ := hq
  dsimp only at hqq; subst hqq
  exact (hab q' x hxK).2 0 fun i => ⟨le_rfl, (hab q' x hxK).1 i⟩

private lemma hasAntiBlockingFibers_interior_pos {k r : ℕ}
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hab : HasAntiBlockingFibers K)
    {q : Fin k → ℝ} {x : Fin r → ℝ} (hmem : (q, x) ∈ interior K) :
    ∀ i : Fin r, 0 < x i := by
  intro i
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (q, x) hmem
  have hpt : (q, x - (ρ / 2) • Pi.single i (1 : ℝ)) ∈ K := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (q, x - (ρ / 2) • Pi.single i (1 : ℝ)) - (q, x) =
        (0, -(ρ / 2) • Pi.single i (1 : ℝ)) := by
      apply Prod.ext <;> simp
    rw [hsub, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ ρ / 2), Pi.norm_single, norm_one, mul_one]
    exact half_lt_self hρ
  have hnn := (hab q _ hpt).1 i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hnn
  linarith

private lemma hasAntiBlockingFibers_interior_fiber {k r : ℕ}
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hK : IsConvexBody K)
    (hab : HasAntiBlockingFibers K)
    {z : Fin k → ℝ} (hz : z ∈ interior (Prod.fst '' K)) :
    ∃ w : Fin r → ℝ, (∀ i, 0 < w i) ∧ (z, w) ∈ interior K := by
  obtain ⟨⟨q₀, x₀⟩, hp₀⟩ := hK.2.2
  have hx0_pos : ∀ i, 0 < x₀ i := hasAntiBlockingFibers_interior_pos hab hp₀
  by_cases hzq : z = q₀
  · subst hzq; exact ⟨x₀, hx0_pos, hp₀⟩
  · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hnorm : 0 < ‖z - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
    let t : ℝ := ρ / (2 * ‖z - q₀‖)
    have ht : 0 < t := div_pos hρ (mul_pos two_pos hnorm)
    let q₁ : Fin k → ℝ := z + t • (z - q₀)
    have hq₁ : q₁ ∈ Prod.fst '' K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q₁ - z = t • (z - q₀) := by dsimp [q₁]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖z - q₀‖ = ρ / 2 := by dsimp [t]; field_simp [hnorm.ne']
      rw [this]; exact half_lt_self hρ
    have hq₁0 : (q₁, (0 : Fin r → ℝ)) ∈ K := hasAntiBlockingFibers_zero_mem hab hq₁
    let α : ℝ := t / (1 + t)
    have hα_pos : 0 < α := div_pos ht (by linarith)
    have hβ_pos : 0 < 1 / (1 + t) := div_pos one_pos (by linarith)
    refine ⟨α • x₀, fun i => mul_pos hα_pos (hx0_pos i), ?_⟩
    have hseg : (z, α • x₀) ∈ openSegment ℝ (q₀, x₀) (q₁, (0 : Fin r → ℝ)) := by
      have hne : (1 : ℝ) + t ≠ 0 := by linarith
      refine ⟨α, 1 / (1 + t), hα_pos, hβ_pos, by dsimp [α]; field_simp [hne]; ring, ?_⟩
      apply Prod.ext
      · simp only [Prod.smul_mk, Prod.fst_add, q₁, smul_add, smul_sub, smul_smul]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α]
        field_simp [hne]; ring
      · simp only [Prod.smul_mk, Prod.snd_add, smul_zero, add_zero]
    exact hK.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hq₁0) hseg

private lemma hasAntiBlockingFibers_interior_downward {k r : ℕ} (hr : 1 ≤ r)
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hab : HasAntiBlockingFibers K)
    {z : Fin k → ℝ} {w w' : Fin r → ℝ}
    (hw : (z, w) ∈ interior K) (hw'_pos : ∀ i, 0 < w' i) (hw'_le : ∀ i, w' i ≤ w i) :
    (z, w') ∈ interior K := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (z, w) hw
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty w'
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hw'_pos i
  let ρ : ℝ := min ρ₀ m
  have hρ : 0 < ρ := lt_min hρ₀ hm_pos
  have hsub : Metric.ball (z, w') ρ ⊆ K := by
    rintro ⟨z', y'⟩ hmem
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hsub_eq : (z', y') - (z, w') = (z' - z, y' - w') := rfl
    rw [hsub_eq, Prod.norm_mk, max_lt_iff] at hmem
    have hy_norm : ‖y' - w'‖ < ρ := hmem.2
    have hpt_ball : (z', y' + (w - w')) ∈ Metric.ball (z, w) ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (z', y' + (w - w')) - (z, w) = (z' - z, y' - w') := by
        apply Prod.ext
        · rfl
        · ext i; simp; ring
      rw [hdiff, Prod.norm_mk, max_lt_iff]
      exact ⟨lt_of_lt_of_le hmem.1 (min_le_left _ _), lt_of_lt_of_le hy_norm (min_le_left _ _)⟩
    have hptK : (z', y' + (w - w')) ∈ K := interior_subset (hball hpt_ball)
    refine (hab z' (y' + (w - w')) hptK).2 y' fun i => ?_
    have hi_dist : |y' i - w' i| < ρ := by
      have := norm_le_pi_norm (y' - w') i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this hy_norm
    have hwi_ge : ρ ≤ w' i := le_trans (min_le_right _ _) (Finset.inf'_le w' (Finset.mem_univ i))
    have hlo : 0 ≤ y' i := by linarith [(abs_lt.mp hi_dist).1]
    have hhi : y' i ≤ (y' + (w - w')) i := by simp only [Pi.add_apply, Pi.sub_apply]; linarith [hw'_le i]
    exact ⟨hlo, hhi⟩
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hρ)

private lemma compact_shrink_cover {k N : ℕ} {Q : Set (Fin k → ℝ)} (hQ : IsCompact Q)
    {U : Fin N → Set (Fin k → ℝ)} (hUopen : ∀ j, IsOpen (U j))
    (hcov : Q ⊆ ⋃ j, U j) :
    ∃ Qj : Fin N → Set (Fin k → ℝ),
      (∀ j, Qj j ⊆ Q ∧ IsCompact (Qj j) ∧ Qj j ⊆ U j) ∧ Q ⊆ ⋃ j, Qj j := by
  have hpick : ∀ q ∈ Q, ∃ j : Fin N, ∃ r : ℝ, 0 < r ∧ Metric.closedBall q r ⊆ U j := by
    intro q hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hq)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hUopen j) q hj
    exact ⟨j, ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  -- Handle `Q = ∅` cleanly first so `Fin N` nonemptiness is automatic
  by_cases hQe : Q = ∅
  · subst hQe
    exact ⟨fun _ => ∅, fun _ => ⟨Subset.rfl, isCompact_empty, Set.empty_subset _⟩, Set.empty_subset _⟩
  · obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.mpr hQe
    obtain ⟨j₀, _⟩ := Set.mem_iUnion.mp (hcov hq₀)
    let jOf' : (Fin k → ℝ) → Fin N := fun q =>
      if hq : q ∈ Q then Classical.choose (hpick q hq) else j₀
    let rOf : (Fin k → ℝ) → ℝ := fun q =>
      if hq : q ∈ Q then Classical.choose (Classical.choose_spec (hpick q hq)) else 1
    have hrOf_pos : ∀ q ∈ Q, 0 < rOf q := fun q hq => by
      dsimp [rOf]; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hpick q hq))).1
    have hrOf_sub : ∀ q ∈ Q, Metric.closedBall q (rOf q) ⊆ U (jOf' q) := fun q hq => by
      dsimp [rOf, jOf']; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hpick q hq))).2
    have hcov_ball : Q ⊆ ⋃ q ∈ Q, Metric.ball q (rOf q) := fun q hq =>
      Set.mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self (hrOf_pos q hq)⟩
    obtain ⟨S, hSQ, hSfin, hScov⟩ := hQ.elim_finite_subcover_image
      (fun q _ => Metric.isOpen_ball) hcov_ball
    let Sfin : Finset (Fin k → ℝ) := hSfin.toFinset
    let Qj : Fin N → Set (Fin k → ℝ) := fun j =>
      ⋃ q ∈ Sfin.filter (fun q => jOf' q = j), (Q ∩ Metric.closedBall q (rOf q))
    refine ⟨Qj, fun j => ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨q, _, hxq⟩ := Set.mem_iUnion₂.mp hx
        exact hxq.1
      · exact (Sfin.filter (fun q => jOf' q = j)).finite_toSet.isCompact_biUnion fun q _ =>
          hQ.inter_right Metric.isClosed_closedBall
      · intro x hx
        obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨hqS, hqj⟩ := Finset.mem_filter.mp hq
        rw [← hqj]
        exact hrOf_sub q (hSQ (hSfin.mem_toFinset.mp hqS)) hxq.2
    · intro x hxQ
      obtain ⟨q, hqS, hxq⟩ := Set.mem_iUnion₂.mp (hScov hxQ)
      refine Set.mem_iUnion.mpr ⟨jOf' q, Set.mem_iUnion₂.mpr ⟨q, ?_, hxQ, Metric.ball_subset_closedBall hxq⟩⟩
      exact Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hqS, rfl⟩

private lemma isConvexBody_fst_image {k r : ℕ}
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hK : IsConvexBody K) :
    IsConvexBody (Prod.fst '' K) := by
  refine ⟨hK.1.linear_image (LinearMap.fst ℝ (Fin k → ℝ) (Fin r → ℝ)),
    hK.2.1.image continuous_fst, ?_⟩
  obtain ⟨p, hp⟩ := hK.2.2
  exact ⟨p.1, interior_maximal (Set.image_mono interior_subset)
    (isOpenMap_fst (interior K) isOpen_interior) ⟨p, hp, rfl⟩⟩

private def fiberDir {r : ℕ} (δ M : ℝ) (T : Finset (Fin r)) : Fin r → ℝ :=
  fun i => if i ∈ T then δ - M else δ

/-- Lemma 6.1 (Interior fibers and varying-list lifting):
Let `K ⊆ ℝ^k × ℝ^r` (`k, r ≥ 1`) be a compact convex body with projection `Q = Prod.fst '' K`
and `HasAntiBlockingFibers K`.
1. If `X ⊆ K` is compact, `Q_j ⊆ Q` (`j : Fin N`) are compact covering `Prod.fst '' X`,
   each `v_j ≠ 0` illuminates `Q_j` in `Q`, and `L_j : Finset (Finset (Fin r))` satisfy that
   every `(q, x) ∈ X` admits `j` with `q ∈ Q_j` and an admissible `T ∈ L_j`, then
   `minLights K X ≤ ∑ j, (L_j j).card`.
2. In particular, `IsConvexBody Q` and `I(K) ≤ 2 ^ r * I(Q)`. -/
theorem lemma_6_1_var_lift {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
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
    illuminationNumber K ≤ 2 ^ r * illuminationNumber Q := by
  intro Q
  have hQ : IsConvexBody Q := isConvexBody_fst_image hK
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hvar :
      ∀ (X : Set ((Fin k → ℝ) × (Fin r → ℝ))), X ⊆ K → IsCompact X →
        ∀ (N : ℕ) (Qj : Fin N → Set (Fin k → ℝ)) (vj : Fin N → Fin k → ℝ)
          (Lj : Fin N → Finset (Finset (Fin r))),
          (∀ j, Qj j ⊆ Q ∧ IsCompact (Qj j)) →
          (Prod.fst '' X ⊆ ⋃ j, Qj j) →
          (∀ j, ∀ q ∈ Qj j, Illuminates Q (vj j) q) →
          (∀ p ∈ X, ∃ j, p.1 ∈ Qj j ∧ ∃ T ∈ Lj j, IsAdmissibleSign K p.1 p.2 T) →
          minLights K X ≤ ∑ j, (Lj j).card := by
    intro X hXK hXcomp N Qj vj Lj hQj _hcov hvj hadm
    -- Step 1: For each `j`, obtain a uniform `δ j > 0` on compact `Qj j`.
    have hdelta_ex : ∀ j : Fin N, ∃ δ : ℝ, 0 < δ ∧
        ∀ q ∈ Qj j, ∃ τ : ℝ, 0 < τ ∧ (q + τ • vj j, fun _ : Fin r => τ * δ) ∈ interior K := by
      intro j
      by_cases hje : Qj j = ∅
      · exact ⟨1, one_pos, fun q hq => absurd hq (by rw [hje]; exact Set.notMem_empty q)⟩
      · have hlocal : ∀ q ∈ Qj j, ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧
            (q + τ • vj j, fun _ : Fin r => τ * δ) ∈ interior K := by
          intro q hq
          obtain ⟨_, τ, hτ, hqτ⟩ := hvj j q hq
          obtain ⟨w, hw_pos, hw_int⟩ := hasAntiBlockingFibers_interior_fiber hK hab hqτ
          let m : ℝ := Finset.univ.inf' Finset.univ_nonempty w
          have hm_pos : 0 < m := by rw [Finset.lt_inf'_iff]; intro i _; exact hw_pos i
          refine ⟨τ, hτ, m / τ, div_pos hm_pos hτ, ?_⟩
          refine hasAntiBlockingFibers_interior_downward hr hab hw_int
            (fun _ => by rw [mul_div_cancel₀ _ hτ.ne']; exact hm_pos)
            (fun i => by rw [mul_div_cancel₀ _ hτ.ne']; exact Finset.inf'_le w (Finset.mem_univ i))
        let τOf : (Fin k → ℝ) → ℝ := fun q =>
          if hq : q ∈ Qj j then Classical.choose (hlocal q hq) else 1
        let δOf : (Fin k → ℝ) → ℝ := fun q =>
          if hq : q ∈ Qj j then Classical.choose (Classical.choose_spec (hlocal q hq)).2 else 1
        have hτ_pos : ∀ q ∈ Qj j, 0 < τOf q := fun q hq => by
          dsimp [τOf]; simp only [hq, ↓reduceDIte]
          exact (Classical.choose_spec (hlocal q hq)).1
        have hδ_pos : ∀ q ∈ Qj j, 0 < δOf q := fun q hq => by
          dsimp [δOf]; simp only [hq, ↓reduceDIte]
          exact (Classical.choose_spec (Classical.choose_spec (hlocal q hq)).2).1
        have hmem_int : ∀ q ∈ Qj j, (q + τOf q • vj j, fun _ : Fin r => τOf q * δOf q) ∈ interior K := by
          intro q hq
          dsimp [τOf, δOf]; simp only [hq, ↓reduceDIte]
          exact (Classical.choose_spec (Classical.choose_spec (hlocal q hq)).2).2
        let U : (Fin k → ℝ) → Set (Fin k → ℝ) := fun q =>
          {q' | (q' + τOf q • vj j, fun _ : Fin r => τOf q * δOf q) ∈ interior K}
        have hU_open : ∀ q, IsOpen (U q) := fun q =>
          isOpen_interior.preimage ((continuous_id.add continuous_const).prodMk continuous_const)
        have hU_cov : Qj j ⊆ ⋃ q ∈ Qj j, U q := fun q hq =>
          Set.mem_iUnion₂.mpr ⟨q, hq, hmem_int q hq⟩
        obtain ⟨S, hSQ, hSfin, hScov⟩ := (hQj j).2.elim_finite_subcover_image
          (fun q _ => hU_open q) hU_cov
        let Sfin : Finset (Fin k → ℝ) := hSfin.toFinset
        have hSne : Sfin.Nonempty := by
          obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.mpr hje
          obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hScov hq₀)
          exact ⟨q, hSfin.mem_toFinset.mpr hqS⟩
        let δj : ℝ := Sfin.inf' hSne δOf
        have hδj_pos : 0 < δj := by
          rw [Finset.lt_inf'_iff]; intro q hq
          exact hδ_pos q (hSQ (hSfin.mem_toFinset.mp hq))
        refine ⟨δj, hδj_pos, fun q' hq' => ?_⟩
        obtain ⟨q, hqS, hq'U⟩ := Set.mem_iUnion₂.mp (hScov hq')
        have hqQj : q ∈ Qj j := hSQ hqS
        have hle : δj ≤ δOf q := Finset.inf'_le δOf (hSfin.mem_toFinset.mpr hqS)
        refine ⟨τOf q, hτ_pos q hqQj, ?_⟩
        exact hasAntiBlockingFibers_interior_downward hr hab hq'U
          (fun _ => mul_pos (hτ_pos q hqQj) hδj_pos)
          (fun _ => mul_le_mul_of_nonneg_left hle (hτ_pos q hqQj).le)
    choose δ hδ_pos hδ_spec using hdelta_ex
    -- Step 2: Single-point illumination for sufficiently large `M`
    have hpt_ill : ∀ p ∈ X, ∃ (j : Fin N) (T : Finset (Fin r)) (M : ℝ),
        T ∈ Lj j ∧ δ j < M ∧ Illuminates K (vj j, fiberDir (δ j) M T) p := by
      rintro ⟨q, x⟩ hpx
      obtain ⟨j, hqQj, T, hTL, hTsub, s, hs_pos, hsy⟩ := hadm (q, x) hpx
      obtain ⟨τ, hτ_pos, hqτ_int⟩ := hδ_spec j q hqQj
      have hvj_ne : vj j ≠ 0 := (hvj j q hqQj).1
      let xmax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
      have hxmax_nn : 0 ≤ xmax :=
        le_trans ((hab q x (hXK hpx)).1 ⟨0, hr⟩) (Finset.le_sup' x (Finset.mem_univ ⟨0, hr⟩))
      let M : ℝ := max (δ j + 1) (((1 + 1 / s) / τ) * xmax + 1)
      have hM_gt : δ j < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hM_ge : ∀ i : Fin r, ((1 + 1 / s) / τ) * x i ≤ M := fun i => by
        have hxi : x i ≤ xmax := Finset.le_sup' x (Finset.mem_univ i)
        have hfac : 0 ≤ (1 + 1 / s) / τ := by positivity
        calc ((1 + 1 / s) / τ) * x i ≤ ((1 + 1 / s) / τ) * xmax := mul_le_mul_of_nonneg_left hxi hfac
          _ ≤ ((1 + 1 / s) / τ) * xmax + 1 := by linarith
          _ ≤ M := le_max_right _ _
      refine ⟨j, T, M, hTL, hM_gt, ?_⟩
      -- Pick `b > 0` small enough
      have hb_ex : ∃ b : ℝ, 0 < b ∧ 0 < 1 - b - b / s ∧
          ∀ i ∈ T, 0 < x i + (b * τ) * (δ j - M) := by
        by_cases hTe : T = ∅
        · let b : ℝ := (1 / (2 * (1 + 1 / s)))
          refine ⟨b, by positivity, ?_, fun i hi => absurd hi (by rw [hTe]; exact Finset.notMem_empty i)⟩
          have hpos : 0 < 1 + 1 / s := by positivity
          have : b * (1 + 1 / s) = 1 / 2 := by dsimp [b]; field_simp [hpos.ne']
          linarith [show b + b / s = b * (1 + 1 / s) by ring]
        · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
          let xmin : ℝ := T.inf' hTne x
          have hxmin_pos : 0 < xmin := by
            rw [Finset.lt_inf'_iff]; intro i hi
            exact (Finset.mem_filter.mp (hTsub hi)).2
          let b : ℝ := min (1 / (2 * (1 + 1 / s))) (xmin / (2 * τ * (M - δ j)))
          have hb_pos : 0 < b := lt_min (by positivity)
            (div_pos hxmin_pos (mul_pos (mul_pos two_pos hτ_pos) (sub_pos.mpr hM_gt)))
          refine ⟨b, hb_pos, ?_, fun i hi => ?_⟩
          · have hpos : 0 < 1 + 1 / s := by positivity
            have hble : b ≤ 1 / (2 * (1 + 1 / s)) := min_le_left _ _
            have hmul : b * (1 + 1 / s) ≤ 1 / 2 := by
              calc b * (1 + 1 / s) ≤ (1 / (2 * (1 + 1 / s))) * (1 + 1 / s) :=
                    mul_le_mul_of_nonneg_right hble hpos.le
                _ = 1 / 2 := by field_simp [hpos.ne']
            linarith [show b + b / s = b * (1 + 1 / s) by ring]
          · have hble : b ≤ xmin / (2 * τ * (M - δ j)) := min_le_right _ _
            have hden : 0 < τ * (M - δ j) := mul_pos hτ_pos (sub_pos.mpr hM_gt)
            have hmul : b * (τ * (M - δ j)) ≤ xmin / 2 := by
              calc b * (τ * (M - δ j))
                  ≤ (xmin / (2 * τ * (M - δ j))) * (τ * (M - δ j)) :=
                    mul_le_mul_of_nonneg_right hble hden.le
                _ = xmin / 2 := by field_simp [hτ_pos.ne', (sub_pos.mpr hM_gt).ne']
            have hxi : xmin ≤ x i := Finset.inf'_le x hi
            linarith [show b * τ * (δ j - M) = -(b * (τ * (M - δ j))) by ring]
      obtain ⟨b, hb_pos, h1b_pos, hT_pos⟩ := hb_ex
      refine ⟨fun h0 => hvj_ne (congr_arg Prod.fst h0), b * τ, mul_pos hb_pos hτ_pos, ?_⟩
      -- Build convex combination inside `interior K`
      let w0 : ℝ := 1 - b - b / s
      let w1 : ℝ := b / s
      have hw01_pos : 0 < w0 + w1 := by dsimp [w0, w1]; linarith [div_pos hb_pos hs_pos]
      have hw01_eq : w0 + w1 = 1 - b := by dsimp [w0, w1]; ring
      let p_mid : (Fin k → ℝ) × (Fin r → ℝ) :=
        (w0 / (1 - b)) • (q, x) + (w1 / (1 - b)) • (q, (1 + s) • zeroOut x T)
      have hp_mid : p_mid ∈ K := by
        have h1mb : 0 < 1 - b := by linarith [hw01_eq]
        refine hK.1 (hXK hpx) hsy (div_nonneg h1b_pos.le h1mb.le)
          (div_nonneg (div_nonneg hb_pos.le hs_pos.le) h1mb.le) ?_
        rw [← add_div, hw01_eq, div_self h1mb.ne']
      let z_int : (Fin k → ℝ) × (Fin r → ℝ) :=
        (1 - b) • p_mid + b • (q + τ • vj j, fun _ : Fin r => τ * δ j)
      have hz_int : z_int ∈ interior K := by
        have h1mb : 0 < 1 - b := by linarith [hw01_eq]
        have hseg : z_int ∈ openSegment ℝ (q + τ • vj j, fun _ : Fin r => τ * δ j) p_mid :=
          ⟨b, 1 - b, hb_pos, h1mb, by ring, by dsimp [z_int]; abel⟩
        exact hK.1.openSegment_interior_closure_subset_interior hqτ_int (subset_closure hp_mid) hseg
      have hz_fst : z_int.1 = q + (b * τ) • vj j := by
        have h1mb : 0 < 1 - b := by linarith [hw01_eq]
        simp only [z_int, p_mid, Prod.fst_add, Prod.smul_mk, smul_add, smul_smul,
          mul_div_cancel₀ _ h1mb.ne']
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w0, w1]
        field_simp [hs_pos.ne']; ring
      have hz_snd : ∀ i : Fin r,
          z_int.2 i = (1 - b - b / s) * x i + (b / s) * ((1 + s) * zeroOut x T i) + b * (τ * δ j) := by
        intro i
        have h1mb : 0 < 1 - b := by linarith [hw01_eq]
        simp only [z_int, p_mid, Prod.snd_add, Prod.smul_mk, smul_add, smul_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, w0, w1]
        field_simp [h1mb.ne']
      have hz_eq : (q + (b * τ) • vj j, z_int.2) ∈ interior K := by
        rw [← hz_fst]; exact hz_int
      change (q + (b * τ) • vj j, x + (b * τ) • fiberDir (δ j) M T) ∈ interior K
      refine hasAntiBlockingFibers_interior_downward hr hab hz_eq (fun i => ?_) (fun i => ?_)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fiberDir]
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceIte]; exact hT_pos i hi
        · simp only [hi, ↓reduceIte]
          have hxi : 0 ≤ x i := (hab q x (hXK hpx)).1 i
          have hpos : 0 < b * τ * δ j := mul_pos (mul_pos hb_pos hτ_pos) (hδ_pos j)
          linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fiberDir, hz_snd i]
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceIte, zeroOut, mul_zero, add_zero]
          have hleM := hM_ge i
          have hcalc : (b * τ) * (((1 + 1 / s) / τ) * x i) = (b + b / s) * x i := by
            field_simp [hτ_pos.ne', hs_pos.ne']
          have hmul : (b * τ) * (((1 + 1 / s) / τ) * x i) ≤ (b * τ) * M :=
            mul_le_mul_of_nonneg_left hleM (mul_pos hb_pos hτ_pos).le
          linarith
        · simp only [hi, ↓reduceIte, zeroOut]
          have hcalc : (1 - b - b / s) * x i + b / s * ((1 + s) * x i) = x i := by
            field_simp [hs_pos.ne']; ring
          linarith
    -- Step 3: Monotonicity of illumination in `M`
    have hM_mono : ∀ {j : Fin N} {T : Finset (Fin r)} {M M' : ℝ}
        (hδM : δ j < M) (hMM' : M ≤ M') {p : (Fin k → ℝ) × (Fin r → ℝ)},
        p ∈ K → Illuminates K (vj j, fiberDir (δ j) M T) p →
        Illuminates K (vj j, fiberDir (δ j) M' T) p := by
      rintro j T M M' hδM hMM' ⟨q, x⟩ hpx ⟨hv_ne, t, ht_pos, ht_int⟩
      have hxT_pos : ∀ i ∈ T, 0 < x i := by
        intro i hi
        have hpos := hasAntiBlockingFibers_interior_pos hab ht_int i
        simp only [Prod.snd_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          fiberDir, hi, ↓reduceIte] at hpos
        nlinarith
      have ht'_ex : ∃ t' : ℝ, 0 < t' ∧ t' ≤ t ∧ ∀ i ∈ T, 0 < x i + t' * (δ j - M') := by
        by_cases hTe : T = ∅
        · exact ⟨t, ht_pos, le_rfl, fun i hi => absurd hi (by rw [hTe]; exact Finset.notMem_empty i)⟩
        · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
          let xmin : ℝ := T.inf' hTne x
          have hxmin_pos : 0 < xmin := by rw [Finset.lt_inf'_iff]; intro i hi; exact hxT_pos i hi
          have hM'gt : 0 < M' - δ j := by linarith
          let t' : ℝ := min t (xmin / (2 * (M' - δ j)))
          refine ⟨t', lt_min ht_pos (div_pos hxmin_pos (mul_pos two_pos hM'gt)), min_le_left _ _,
            fun i hi => ?_⟩
          have htle : t' ≤ xmin / (2 * (M' - δ j)) := min_le_right _ _
          have hmul : t' * (M' - δ j) ≤ xmin / 2 := by
            calc t' * (M' - δ j) ≤ (xmin / (2 * (M' - δ j))) * (M' - δ j) :=
                  mul_le_mul_of_nonneg_right htle hM'gt.le
              _ = xmin / 2 := by field_simp [hM'gt.ne']
          have hxi : xmin ≤ x i := Finset.inf'_le x hi
          linarith [show t' * (δ j - M') = -(t' * (M' - δ j)) by ring]
      obtain ⟨t', ht'_pos, ht'_le, hT'_pos⟩ := ht'_ex
      have ht'_int := Illuminates.mono hK.1 hpx ht_pos ht_int ht'_pos ht'_le
      refine ⟨?_, t', ht'_pos, ?_⟩
      · intro h0
        have hvj0 : vj j = 0 := congr_arg Prod.fst h0
        have hfib0 : fiberDir (δ j) M' T = 0 := congr_arg Prod.snd h0
        have hne_i : ∀ i, fiberDir (δ j) M' T i ≠ 0 := fun i => by
          dsimp [fiberDir]; split_ifs <;> linarith [hδ_pos j]
        exact hne_i ⟨0, hr⟩ (congr_fun hfib0 ⟨0, hr⟩)
      · change (q + t' • vj j, x + t' • fiberDir (δ j) M' T) ∈ interior K
        have ht'_int' : (q + t' • vj j, x + t' • fiberDir (δ j) M T) ∈ interior K := ht'_int
        refine hasAntiBlockingFibers_interior_downward hr hab ht'_int' (fun i => ?_) (fun i => ?_)
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fiberDir]
          by_cases hi : i ∈ T
          · simp only [hi, ↓reduceIte]; exact hT'_pos i hi
          · simp only [hi, ↓reduceIte]
            have hxi := (hab q x hpx).1 i
            have hpos := mul_pos ht'_pos (hδ_pos j)
            linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fiberDir]
          split_ifs
          · nlinarith
          · exact le_rfl
    -- Step 4: Compactness of `X` yields one uniform `M_max`
    by_cases hXe : X = ∅
    · subst hXe
      have h0 : minLights K ∅ = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact (minLights_le_of_illuminatesSet (U := ∅) fun x hx => False.elim hx)
      omega
    · let jP : ((Fin k → ℝ) × (Fin r → ℝ)) → Fin N := fun p =>
        if hp : p ∈ X then Classical.choose (hpt_ill p hp)
        else Classical.choose (hpt_ill (Classical.choose (Set.nonempty_iff_ne_empty.mpr hXe))
          (Classical.choose_spec (Set.nonempty_iff_ne_empty.mpr hXe)))
      let TP : ((Fin k → ℝ) × (Fin r → ℝ)) → Finset (Fin r) := fun p =>
        if hp : p ∈ X then Classical.choose (Classical.choose_spec (hpt_ill p hp)) else ∅
      let MP : ((Fin k → ℝ) × (Fin r → ℝ)) → ℝ := fun p =>
        if hp : p ∈ X then Classical.choose (Classical.choose_spec (Classical.choose_spec (hpt_ill p hp))) else 0
      have hP_spec : ∀ p ∈ X, TP p ∈ Lj (jP p) ∧ δ (jP p) < MP p ∧
          Illuminates K (vj (jP p), fiberDir (δ (jP p)) (MP p) (TP p)) p := fun p hp => by
        dsimp [jP, TP, MP]; simp only [hp, ↓reduceDIte]
        exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpt_ill p hp)))
      have hcov_X : X ⊆ ⋃ p ∈ X, {p' | Illuminates K (vj (jP p), fiberDir (δ (jP p)) (MP p) (TP p)) p'} :=
        fun p hp => Set.mem_iUnion₂.mpr ⟨p, hp, (hP_spec p hp).2.2⟩
      obtain ⟨S, hSX, hSfin, hScov⟩ := hXcomp.elim_finite_subcover_image
        (fun p _ => isOpen_illuminated_points K _) hcov_X
      let Sfin : Finset ((Fin k → ℝ) × (Fin r → ℝ)) := hSfin.toFinset
      have hSne : Sfin.Nonempty := by
        obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hXe
        obtain ⟨p, hpS, _⟩ := Set.mem_iUnion₂.mp (hScov hp₀)
        exact ⟨p, hSfin.mem_toFinset.mpr hpS⟩
      let M_max : ℝ := Sfin.sup' hSne MP
      let D : Finset ((Fin k → ℝ) × (Fin r → ℝ)) :=
        Finset.univ.biUnion fun j : Fin N => (Lj j).image fun T => (vj j, fiberDir (δ j) M_max T)
      have hD_ill : IlluminatesSet K D X := by
        intro p' hp'
        obtain ⟨p, hpS, hill⟩ := Set.mem_iUnion₂.mp (hScov hp')
        have hpX : p ∈ X := hSX hpS
        have hspec := hP_spec p hpX
        have hle : MP p ≤ M_max := Finset.le_sup' MP (hSfin.mem_toFinset.mpr hpS)
        refine ⟨(vj (jP p), fiberDir (δ (jP p)) M_max (TP p)), ?_,
          hM_mono hspec.2.1 hle (hXK hp') hill⟩
        exact Finset.mem_biUnion.mpr ⟨jP p, Finset.mem_univ _, Finset.mem_image_of_mem _ hspec.1⟩
      calc minLights K X ≤ D.card := minLights_le_of_illuminatesSet hD_ill
        _ ≤ ∑ j : Fin N, ((Lj j).image fun T => (vj j, fiberDir (δ j) M_max T)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j : Fin N, (Lj j).card := Finset.sum_le_sum fun j _ => Finset.card_image_le
  refine ⟨hQ, hvar, ?_⟩
  -- Deduce `I(K) ≤ 2^r * I(Q)`
  have hkdim : 1 ≤ Module.finrank ℝ (Fin k → ℝ) := by simp; omega
  obtain ⟨DQ, hDQ_card, hDQ⟩ := exists_minLights_attained hkdim hQ hQ.frontier_subset
  let DQ' : Finset (Fin k → ℝ) := DQ.filter (· ≠ 0)
  have hDQ'_ne : DQ'.Nonempty := by
    have hQfr : (frontier Q).Nonempty := by
      have hdim : 0 < Module.finrank ℝ (Fin k → ℝ) := by simp; omega
      obtain ⟨p, hp⟩ := hQ.2.2
      let v : Fin k → ℝ := Pi.single ⟨0, hk⟩ 1
      have hv : v ≠ 0 := by intro h0; have := congr_fun h0 ⟨0, hk⟩; simp [v] at this
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ Q}
      have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp⟩
      have hSbdd : BddAbove S := by
        obtain ⟨R, hR⟩ := hQ.2.1.isBounded.subset_closedBall p
        refine ⟨R / ‖v‖, fun t ht => ?_⟩
        have hmem := hR ht.2
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1] at hmem
        exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hmem
      have hScl : IsClosed S :=
        (isClosed_Ici (a := (0 : ℝ))).inter
          (hQ.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
      have ht0 := hScl.csSup_mem hSne hSbdd
      refine ⟨p + sSup S • v, ?_⟩
      rw [hQ.frontier_eq_sdiff]
      refine ⟨ht0.2, fun hint => ?_⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      let δ : ℝ := ρ / (2 * ‖v‖)
      have hδ : 0 < δ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hv))
      have hmem : p + (sSup S + δ) • v ∈ Q := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le]
        have : δ * ‖v‖ = ρ / 2 := by dsimp [δ]; field_simp [norm_ne_zero_iff.mpr hv]
        rw [this]; exact half_lt_self hρ
      have := le_csSup hSbdd ⟨by linarith [ht0.1], hmem⟩
      linarith
    obtain ⟨q₀, hq₀⟩ := hQfr
    obtain ⟨v, hv, hvill⟩ := hDQ q₀ hq₀
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvill.1⟩⟩
  have hDQ'_all : IlluminatesSet Q DQ' Q := by
    intro q hq
    by_cases hqint : q ∈ interior Q
    · obtain ⟨v, hv⟩ := hDQ'_ne
      exact ⟨v, hv, illuminates_of_mem_interior (Finset.mem_filter.mp hv).2 hqint⟩
    · have hqF : q ∈ frontier Q := by rw [hQ.frontier_eq_sdiff]; exact ⟨hq, hqint⟩
      obtain ⟨v, hv, hvill⟩ := hDQ q hqF
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvill.1⟩, hvill⟩
  let N : ℕ := DQ'.card
  let eDQ : Fin N ≃ DQ' := (Fintype.equivFinOfCardEq (Fintype.card_coe DQ')).symm
  let vj : Fin N → (Fin k → ℝ) := fun j => (eDQ j).1
  have hcov_U : Q ⊆ ⋃ j : Fin N, {q | Illuminates Q (vj j) q} := by
    intro q hq
    obtain ⟨v, hv, hvill⟩ := hDQ'_all q hq
    refine Set.mem_iUnion.mpr ⟨eDQ.symm ⟨v, hv⟩, ?_⟩
    simpa [vj] using hvill
  obtain ⟨Qj, hQj_spec, hQj_cov⟩ := compact_shrink_cover hQ.2.1
    (fun j => isOpen_illuminated_points Q (vj j)) hcov_U
  have hle_K := hvar (frontier K) hK.frontier_subset
    (hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset)
    N Qj vj (fun _ => Finset.univ)
    (fun j => ⟨(hQj_spec j).1, (hQj_spec j).2.1⟩)
    (fun q ⟨p, hp, hpeq⟩ => hQj_cov (hpeq ▸ ⟨p, hK.frontier_subset hp, rfl⟩))
    (fun j q hq => (hQj_spec j).2.2 hq)
    (fun p hp => by
      have hpQ : p.1 ∈ Q := ⟨p, hK.frontier_subset hp, rfl⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQj_cov hpQ)
      refine ⟨j, hj, posSupport p.2, Finset.mem_univ _, Finset.Subset.rfl, 1, one_pos, ?_⟩
      have hz : zeroOut p.2 (posSupport p.2) = 0 := by
        ext i; simp only [zeroOut, posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
        split_ifs with h
        · rfl
        · exact le_antisymm (not_lt.mp h) ((hab p.1 p.2 (hK.frontier_subset hp)).1 i)
      rw [hz, smul_zero]
      exact hasAntiBlockingFibers_zero_mem hab hpQ)
  calc illuminationNumber K ≤ ∑ _ : Fin N, (Finset.univ : Finset (Finset (Fin r))).card := hle_K
    _ = N * 2 ^ r := by simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]
    _ = 2 ^ r * DQ'.card := by dsimp [N]; ring
    _ ≤ 2 ^ r * DQ.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
    _ = 2 ^ r * illuminationNumber Q := by unfold illuminationNumber; rw [hDQ_card]

/-- Theorem 1.5(1): Uniform lifting `I(K) ≤ 2^r * I(Q)`, `OrdinaryHadwiger Q → OrdinaryHadwiger K`,
and parallelotope rigidity: if `Q` is a parallelotope and `I(K) = 2^(k + r)`, then
`K = Q ×ˢ ∏_{i=1}^r [0, L_i]` for some `L_i > 0`. -/
theorem theorem_1_5_part1 {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {K : Set ((Fin k → ℝ) × (Fin r → ℝ))} (hK : IsConvexBody K)
    (hab : HasAntiBlockingFibers K) :
    let Q := Prod.fst '' K
    illuminationNumber K ≤ 2 ^ r * illuminationNumber Q ∧
    (OrdinaryHadwiger Q → OrdinaryHadwiger K) ∧
    (IsParallelotope Q → illuminationNumber K = 2 ^ (k + r) →
      ∃ L : Fin r → ℝ, (∀ i, 0 < L i) ∧
        K = Q ×ˢ {x : Fin r → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) (L i)}) := by
  intro Q
  obtain ⟨hQ, hvar, hIK_le⟩ := lemma_6_1_var_lift hk hr hK hab
  have hdimE : Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) = k + r := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hdimQ : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
  have hrig : IsParallelotope Q → illuminationNumber K = 2 ^ (k + r) →
      ∃ L : Fin r → ℝ, (∀ i, 0 < L i) ∧
        K = Q ×ˢ {x : Fin r → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) (L i)} := by
    intro hQpar hIK_eq
    obtain ⟨ψ, hψ⟩ := hQpar
    let ψk : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)).toAffineEquiv.trans ψ
    have hψk : ψk '' unitCube k = Q := by
      rw [← hψ]; ext y; simp only [ψk, AffineEquiv.trans_apply, Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)) u, fun i => hu _, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)).symm u, fun i => hu _, ?_⟩
        simp only [LinearEquiv.coe_toAffineEquiv, LinearEquiv.apply_symm_apply]
    let Φ : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵃ[ℝ] ((Fin k → ℝ) × (Fin r → ℝ)) :=
      { toFun := fun p => (ψk p.1, p.2)
        invFun := fun p => (ψk.symm p.1, p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp
        linear := ψk.linear.prodCongr (LinearEquiv.refl ℝ (Fin r → ℝ))
        map_vadd' := fun p v => by
          apply Prod.ext
          · change ψk (v.1 +ᵥ p.1) = ψk.linear v.1 +ᵥ ψk p.1
            exact ψk.map_vadd p.1 v.1
          · rfl }
    let K' : Set ((Fin k → ℝ) × (Fin r → ℝ)) := Φ.symm '' K
    have hK' : IsConvexBody K' := hK.affineEquiv Φ.symm
    have hab' : HasAntiBlockingFibers K' := by
      intro q x hqx
      obtain ⟨⟨q₀, x₀⟩, h0K, heq⟩ := hqx
      have hqeq : ψk.symm q₀ = q := congr_arg Prod.fst heq
      have hxeq : x₀ = x := congr_arg Prod.snd heq
      subst hxeq
      refine ⟨(hab q₀ x₀ h0K).1, fun y hy => ?_⟩
      exact ⟨(q₀, y), (hab q₀ x₀ h0K).2 y hy, Prod.ext hqeq rfl⟩
    have hK'_proj : Prod.fst '' K' = unitCube k := by
      ext q; constructor
      · rintro ⟨⟨q', x⟩, ⟨⟨q₀, x₀⟩, h0K, heq⟩, rfl⟩
        have hqeq : ψk.symm q₀ = q' := congr_arg Prod.fst heq
        have hq0Q : q₀ ∈ Q := ⟨(q₀, x₀), h0K, rfl⟩
        rw [← hψk] at hq0Q
        obtain ⟨u, hu, rfl⟩ := hq0Q
        rw [← hqeq, ψk.symm_apply_apply]; exact hu
      · intro hq
        have hψq : ψk q ∈ Q := hψk ▸ Set.mem_image_of_mem ψk hq
        obtain ⟨⟨q₀, x₀⟩, h0K, hq0⟩ := hψq
        dsimp only at hq0
        exact ⟨(q, x₀), ⟨(q₀, x₀), h0K, Prod.ext (by change ψk.symm q₀ = q; rw [hq0, ψk.symm_apply_apply]) rfl⟩, rfl⟩
    have hIK'_eq : illuminationNumber K' = 2 ^ (k + r) := by
      rw [illuminationNumber_affineEquiv Φ.symm, hIK_eq]
    obtain ⟨_, hvar', _⟩ := lemma_6_1_var_lift hk hr hK' hab'
    let corner : (Fin k → Bool) → (Fin k → ℝ) := fun b i => if b i then 1 else 0
    have hcorner_mem : ∀ b, corner b ∈ unitCube k := fun b i => by
      dsimp [corner]; split_ifs <;> simp
    -- Step A: No corner fiber `{corner b} ×ˢ fiber K' (corner b)` can be illuminated in `K'` by ≤ `2^r - 1` directions
    have hno_save : ∀ b : Fin k → Bool, ∀ D : Finset ((Fin k → ℝ) × (Fin r → ℝ)),
        D.card ≤ 2 ^ r - 1 → ¬ IlluminatesSet K' D ({corner b} ×ˢ fiber K' (corner b)) := by
      intro b₀ D hD_card hD_ill
      let U_D : Set ((Fin k → ℝ) × (Fin r → ℝ)) := ⋃ w ∈ D, {p | Illuminates K' w p}
      have hU_open : IsOpen U_D := isOpen_biUnion fun w _ => isOpen_illuminated_points K' w
      let X : Set ((Fin k → ℝ) × (Fin r → ℝ)) := frontier K' \ U_D
      have hXfr : X ⊆ frontier K' := Set.sdiff_subset
      have hXcomp : IsCompact X :=
        (hK'.2.1.of_isClosed_subset isClosed_frontier hK'.frontier_subset).diff hU_open
      have hX_avoid : corner b₀ ∉ Prod.fst '' X := by
        rintro ⟨⟨q, x⟩, ⟨hfr, hnotU⟩, hqeq⟩
        dsimp only at hqeq; subst hqeq
        have hx_fib : x ∈ fiber K' (corner b₀) := hK'.frontier_subset hfr
        obtain ⟨w, hwD, hwill⟩ := hD_ill (corner b₀, x) ⟨Set.mem_singleton _, hx_fib⟩
        exact hnotU (Set.mem_iUnion₂.mpr ⟨w, hwD, hwill⟩)
      -- Cover `Prod.fst '' X` by `2^k - 1` compact sets illuminated by the remaining corner directions
      let restB : Finset (Fin k → Bool) := Finset.univ.erase b₀
      have hrest_card : restB.card = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ b₀)]
        simp [Fintype.card_bool, Fintype.card_fin]
      let eB : Fin restB.card ≃ restB := (Fintype.equivFinOfCardEq (Fintype.card_coe restB)).symm
      let dirB : (Fin k → Bool) → (Fin k → ℝ) := fun b i => if b i then -1 else 1
      let vj : Fin restB.card → (Fin k → ℝ) := fun j => dirB (eB j).1
      have hX_proj_comp : IsCompact (Prod.fst '' X) := hXcomp.image continuous_fst
      have hX_proj_cov : Prod.fst '' X ⊆ ⋃ j : Fin restB.card, {y | Illuminates (unitCube k) (vj j) y} := by
        intro y hy
        have hycube : y ∈ unitCube k := by
          obtain ⟨p, hp, rfl⟩ := hy
          rw [← hK'_proj]; exact ⟨p, hK'.frontier_subset (hXfr hp), rfl⟩
        have hy_ne : y ≠ corner b₀ := fun h => hX_avoid (h ▸ hy)
        obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ corner b₀ i := by
          by_contra hall; push Not at hall; exact hy_ne (funext hall)
        let b : Fin k → Bool := fun i =>
          if y i = 1 then true else if y i = 0 then false else !b₀ i
        have hb_ne : b ≠ b₀ := by
          intro heq
          have hi := congr_fun heq i₀; dsimp [b] at hi
          by_cases h1 : y i₀ = 1
          · simp only [h1, ↓reduceIte] at hi; exact hi₀ (by simp [corner, h1, ← hi])
          · simp only [h1, ↓reduceIte] at hi
            by_cases h0 : y i₀ = 0
            · simp only [h0, ↓reduceIte] at hi; exact hi₀ (by simp [corner, h0, ← hi])
            · simp only [h0, ↓reduceIte] at hi; cases hb0 : b₀ i₀ <;> simp [hb0] at hi
        have hb_mem : b ∈ restB := Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b⟩
        refine Set.mem_iUnion.mpr ⟨eB.symm ⟨b, hb_mem⟩, ?_⟩
        change Illuminates (unitCube k) (dirB (eB (eB.symm ⟨b, hb_mem⟩)).1) y
        rw [Equiv.apply_symm_apply]
        have hdir_ne : dirB b ≠ 0 := by
          intro h0; have := congr_fun h0 ⟨0, hk⟩
          dsimp [dirB] at this; split_ifs at this <;> norm_num at this
        have hpos_dist : ∀ i : Fin k, 0 < if b i then y i else 1 - y i := by
          intro i; dsimp [b]
          by_cases h1 : y i = 1
          · simp [h1]
          · by_cases h0 : y i = 0
            · simp [h0]
            · have hlo' : 0 < y i := lt_of_le_of_ne (hycube i).1 (Ne.symm h0)
              have hhi' : y i < 1 := lt_of_le_of_ne (hycube i).2 h1
              simp [h1, h0]; split_ifs <;> linarith
        let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        let s : ℝ := (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin k => if b i then y i else 1 - y i)) / 2
        have hs_pos : 0 < s := half_pos ((Finset.lt_inf'_iff _).mpr fun i _ => hpos_dist i)
        have hs_le : ∀ i, s ≤ (if b i then y i else 1 - y i) / 2 := fun i =>
          div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) zero_le_two
        refine ⟨hdir_ne, s, hs_pos, ?_⟩
        have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
          ext u; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
        rw [hpi, interior_pi_set Set.finite_univ]
        intro i _; dsimp only; rw [interior_Icc]
        have hsi := hs_le i; have hbi_pos := hpos_dist i
        have h01_lo : 0 ≤ y i := (hycube i).1; have h01_hi : y i ≤ 1 := (hycube i).2
        dsimp [dirB]
        cases hbi : b i <;> simp [hbi] at hsi hbi_pos ⊢ <;> constructor <;> linarith
      obtain ⟨Qj, hQj_spec, hQj_cov⟩ := compact_shrink_cover hX_proj_comp
        (fun j => isOpen_illuminated_points (unitCube k) (vj j)) hX_proj_cov
      have hX_lights : minLights K' X ≤ restB.card * 2 ^ r := by
        have hle := hvar' X (hXfr.trans hK'.frontier_subset) hXcomp restB.card Qj vj
          (fun _ => Finset.univ)
          (fun j => ⟨(hQj_spec j).1.trans (by
            rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hK'.frontier_subset (hXfr hp), rfl⟩), (hQj_spec j).2.1⟩)
          hQj_cov
          (fun j q hq => hK'_proj.symm ▸ (hQj_spec j).2.2 hq)
          (fun p hp => by
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQj_cov ⟨p, hp, rfl⟩)
            refine ⟨j, hj, posSupport p.2, Finset.mem_univ _, Finset.Subset.rfl, 1, one_pos, ?_⟩
            have hz : zeroOut p.2 (posSupport p.2) = 0 := by
              ext i; simp only [zeroOut, posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
              split_ifs with h
              · rfl
              · exact le_antisymm (not_lt.mp h) ((hab' p.1 p.2 (hK'.frontier_subset (hXfr hp))).1 i)
            rw [hz, smul_zero]
            exact hasAntiBlockingFibers_zero_mem hab' ⟨p, hK'.frontier_subset (hXfr hp), rfl⟩)
        simpa [Finset.sum_const, Fintype.card_finset, Fintype.card_fin] using hle
      have hdim_pos : 1 ≤ Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) := by rw [hdimE]; omega
      obtain ⟨DX, hDX_card, hDX_ill⟩ := exists_minLights_attained hdim_pos hK'
        (hXfr.trans hK'.frontier_subset)
      have hall : IlluminatesSet K' (D ∪ DX) (frontier K') := by
        intro p hp
        by_cases hpU : p ∈ U_D
        · obtain ⟨w, hwD, hwill⟩ := Set.mem_iUnion₂.mp hpU
          exact ⟨w, Finset.mem_union_left _ hwD, hwill⟩
        · obtain ⟨w, hwDX, hwill⟩ := hDX_ill p ⟨hp, hpU⟩
          exact ⟨w, Finset.mem_union_right _ hwDX, hwill⟩
      have hI_le : illuminationNumber K' ≤ 2 ^ (k + r) - 1 := by
        have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        calc illuminationNumber K' ≤ (D ∪ DX).card := minLights_le_of_illuminatesSet hall
          _ ≤ D.card + DX.card := Finset.card_union_le _ _
          _ ≤ (2 ^ r - 1) + restB.card * 2 ^ r := by omega
          _ = (2 ^ r - 1) + (2 ^ k - 1) * 2 ^ r := by rw [hrest_card]
          _ = 2 ^ (k + r) - 1 := by
              rw [pow_add]
              have hmul : (2 ^ k - 1) * 2 ^ r + 2 ^ r = 2 ^ k * 2 ^ r := by
                rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
                exact Nat.le_mul_of_pos_left _ (by omega)
              omega
      have h2kr : 1 ≤ 2 ^ (k + r) := Nat.one_le_pow (k + r) 2 (by norm_num)
      omega
    -- Step B: Every corner fiber `fiber K' (corner b)` is a full positive box `∏ [0, l b i]`
    let l : (Fin k → Bool) → Fin r → ℝ := fun b i =>
      sSup ((fun x : Fin r → ℝ => x i) '' fiber K' (corner b))
    have hfib_comp : ∀ b, IsCompact (fiber K' (corner b)) := fun b => by
      have heq : fiber K' (corner b) = Prod.snd '' (K' ∩ ({corner b} ×ˢ Set.univ)) := by
        ext x; constructor
        · intro hx; exact ⟨(corner b, x), ⟨hx, Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
        · rintro ⟨⟨q, x'⟩, ⟨hqK, hq, _⟩, rfl⟩
          have hq' : q = corner b := Set.mem_singleton_iff.mp hq
          rw [hq'] at hqK; exact hqK
      rw [heq]
      exact (hK'.2.1.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
    have hfib_ne : ∀ b, (fiber K' (corner b)).Nonempty := fun b =>
      ⟨0, hasAntiBlockingFibers_zero_mem hab' (hK'_proj.symm ▸ hcorner_mem b)⟩
    have hfib_conv : ∀ b, Convex ℝ (fiber K' (corner b)) := fun b x₁ hx₁ x₂ hx₂ α β hα hβ hαβ => by
      have := hK'.1 hx₁ hx₂ hα hβ hαβ
      change (α • corner b + β • corner b, α • x₁ + β • x₂) ∈ K' at this
      rw [← add_smul, hαβ, one_smul] at this; exact this
    have hl_att : ∀ b i, (∃ x ∈ fiber K' (corner b), x i = l b i) ∧
        ∀ x ∈ fiber K' (corner b), x i ≤ l b i := by
      intro b i
      obtain ⟨x₀, hx₀, hmax⟩ := (hfib_comp b).exists_isMaxOn (hfib_ne b) (continuous_apply i).continuousOn
      have hbdd : BddAbove ((fun x : Fin r → ℝ => x i) '' fiber K' (corner b)) :=
        ⟨x₀ i, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
      have heq : l b i = x₀ i :=
        le_antisymm (csSup_le ((hfib_ne b).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
          (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
      exact ⟨⟨x₀, hx₀, heq.symm⟩, fun x hx => heq ▸ hmax hx⟩
    have hl_nn : ∀ b i, 0 ≤ l b i := fun b i => by
      obtain ⟨x, hx, hxi⟩ := (hl_att b i).1
      rw [← hxi]; exact (hab' (corner b) x hx).1 i
    have hcorner_not_int : ∀ b, corner b ∉ interior (unitCube k) := by
      intro b hcb_int
      have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
        ext z; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      rw [hpi, interior_pi_set Set.finite_univ] at hcb_int
      have h0' := hcb_int ⟨0, hk⟩ (Set.mem_univ _)
      dsimp only at h0'; rw [interior_Icc] at h0'
      dsimp [corner] at h0'
      cases hb : b ⟨0, hk⟩ <;> simp [hb] at h0'
    have hcorner_fr : ∀ b x, x ∈ fiber K' (corner b) → (corner b, x) ∈ frontier K' := by
      intro b x hx
      rw [hK'.frontier_eq_sdiff]
      refine ⟨hx, fun hint => hcorner_not_int b ?_⟩
      rw [← hK'_proj]
      exact interior_maximal (Set.image_mono interior_subset)
        (isOpenMap_fst (interior K') isOpen_interior) ⟨(corner b, x), hint, rfl⟩
    have hbox_corner : ∀ b : Fin k → Bool, (∀ i : Fin r, 0 < l b i) ∧ l b ∈ fiber K' (corner b) := by
      intro b
      by_contra hnot
      obtain ⟨p₀, hp₀⟩ := hK'.2.2
      let S_pos : Finset (Fin r) := Finset.univ.filter fun i => 0 < l b i
      have h2r : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      by_cases hSe : S_pos = ∅
      · -- `fiber K' (corner b) = {0}`
        have hfib0 : fiber K' (corner b) = {0} := by
          ext x; constructor
          · intro hx
            rw [Set.mem_singleton_iff]; ext i
            have hi0 : l b i = 0 := by
              have hnotmem : i ∉ S_pos := by rw [hSe]; exact Finset.notMem_empty i
              have hle : l b i ≤ 0 := not_lt.mp (by simpa [S_pos] using hnotmem)
              exact le_antisymm hle (hl_nn b i)
            have hle' := (hl_att b i).2 x hx
            rw [hi0] at hle'
            exact le_antisymm hle' ((hab' (corner b) x hx).1 i)
          · rintro rfl; exact hasAntiBlockingFibers_zero_mem hab' (hK'_proj.symm ▸ hcorner_mem b)
        have hne_p0 : (corner b, (0 : Fin r → ℝ)) ≠ p₀ := fun h =>
          (hcorner_fr b 0 (hasAntiBlockingFibers_zero_mem hab' (hK'_proj.symm ▸ hcorner_mem b))).2 (h ▸ hp₀)
        apply hno_save b {p₀ - (corner b, (0 : Fin r → ℝ))} (by simp; omega)
        rintro ⟨q, x⟩ ⟨hq, hx⟩
        have hq' : q = corner b := Set.mem_singleton_iff.mp hq
        have hx' : x = 0 := Set.mem_singleton_iff.mp (hfib0 ▸ hx)
        subst hq'; subst hx'
        exact ⟨p₀ - (corner b, 0), Finset.mem_singleton_self _, illuminates_sub_of_mem_interior hne_p0 hp₀⟩
      · have hSne : S_pos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        let r' : ℕ := S_pos.card
        have hr'1 : 1 ≤ r' := Finset.card_pos.mpr hSne
        have hr'le : r' ≤ r := (Finset.card_le_univ S_pos).trans (by simp)
        let eS : Fin r' ≃ S_pos := (Fintype.equivFinOfCardEq (Fintype.card_coe S_pos)).symm
        have hl_eS_pos : ∀ j : Fin r', 0 < l b (eS j).1 := fun j =>
          (Finset.mem_filter.mp (eS j).2).2
        let πS : (Fin r → ℝ) →ₗ[ℝ] (Fin r' → ℝ) :=
          { toFun := fun x j => x (eS j).1 / l b (eS j).1
            map_add' := fun x y => by ext j; simp [add_div]
            map_smul' := fun c x => by ext j; simp [mul_div_assoc] }
        let ιS : (Fin r' → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
          { toFun := fun y i => if h : i ∈ S_pos then l b i * y (eS.symm ⟨i, h⟩) else 0
            map_add' := fun y₁ y₂ => by
              ext i
              change (if h : i ∈ S_pos then l b i * (y₁ (eS.symm ⟨i, h⟩) + y₂ (eS.symm ⟨i, h⟩)) else 0) =
                (if h : i ∈ S_pos then l b i * y₁ (eS.symm ⟨i, h⟩) else 0) +
                (if h : i ∈ S_pos then l b i * y₂ (eS.symm ⟨i, h⟩) else 0)
              split_ifs <;> ring
            map_smul' := fun c y => by
              ext i
              change (if h : i ∈ S_pos then l b i * (c * y (eS.symm ⟨i, h⟩)) else 0) =
                c * (if h : i ∈ S_pos then l b i * y (eS.symm ⟨i, h⟩) else 0)
              split_ifs <;> ring }
        have hπι : ∀ y : Fin r' → ℝ, πS (ιS y) = y := fun y => by
          ext j
          change (if h : (eS j).1 ∈ S_pos then l b (eS j).1 * y (eS.symm ⟨(eS j).1, h⟩) else 0) /
            l b (eS j).1 = y j
          have hm : (eS j).1 ∈ S_pos := (eS j).2
          simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          exact mul_div_cancel_left₀ _ (hl_eS_pos j).ne'
        have hιπ : ∀ x ∈ fiber K' (corner b), ιS (πS x) = x := fun x hx => by
          ext i
          change (if h : i ∈ S_pos then l b i * (x (eS (eS.symm ⟨i, h⟩)).1 / l b (eS (eS.symm ⟨i, h⟩)).1) else 0) = x i
          by_cases hi : i ∈ S_pos
          · simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply]
            have hpos : 0 < l b i := (Finset.mem_filter.mp hi).2
            exact mul_div_cancel₀ _ hpos.ne'
          · simp only [hi, ↓reduceDIte]
            have hl0 : l b i = 0 := le_antisymm (not_lt.mp (by simpa [S_pos] using hi)) (hl_nn b i)
            exact (le_antisymm (hl0 ▸ (hl_att b i).2 x hx) ((hab' (corner b) x hx).1 i)).symm
        let Bb : Set (Fin r' → ℝ) := πS '' fiber K' (corner b)
        have hι_mem : ∀ y ∈ Bb, ιS y ∈ fiber K' (corner b) := by
          rintro y ⟨x, hx, rfl⟩; rwa [hιπ x hx]
        have hBb_single : ∀ j : Fin r', Pi.single j (1 : ℝ) ∈ Bb := by
          intro j
          obtain ⟨x, hx, hxj⟩ := (hl_att b (eS j).1).1
          let x' : Fin r → ℝ := l b (eS j).1 • Pi.single (eS j).1 1
          have hx' : x' ∈ fiber K' (corner b) := by
            refine (hab' (corner b) x hx).2 x' fun i => ?_
            dsimp [x']; by_cases hi : i = (eS j).1
            · subst hi; simp [hxj, hl_nn b _]
            · simp [hi, (hab' (corner b) x hx).1 i]
          refine ⟨x', hx', ?_⟩
          ext j'
          change (l b (eS j).1 * (Pi.single (eS j).1 (1 : ℝ) : Fin r → ℝ) (eS j').1) / l b (eS j').1 =
            (Pi.single j (1 : ℝ) : Fin r' → ℝ) j'
          by_cases hjj : j' = j
          · subst hjj; simp [(hl_eS_pos j').ne']
          · have hne : (eS j').1 ≠ (eS j).1 := fun h => hjj (eS.injective (Subtype.ext h))
            simp [hjj, hne]
        have hBb_ab : IsAntiBlocking Bb := by
          have hconv : Convex ℝ Bb := (hfib_conv b).linear_image πS
          have hcomp : IsCompact Bb := (hfib_comp b).image πS.continuous_of_finiteDimensional
          have hnn : ∀ y ∈ Bb, ∀ j, 0 ≤ y j := by
            rintro _ ⟨x, hx, rfl⟩ j
            exact div_nonneg ((hab' (corner b) x hx).1 _) (hl_eS_pos j).le
          have hdown : ∀ y ∈ Bb, ∀ z : Fin r' → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ y j) → z ∈ Bb := by
            intro y hy z hz
            have hιy : ιS y ∈ fiber K' (corner b) := hι_mem y hy
            have hιz : ιS z ∈ fiber K' (corner b) := by
              refine (hab' (corner b) (ιS y) hιy).2 (ιS z) fun i => ?_
              change (0 ≤ if h : i ∈ S_pos then l b i * z (eS.symm ⟨i, h⟩) else 0) ∧
                (if h : i ∈ S_pos then l b i * z (eS.symm ⟨i, h⟩) else 0) ≤
                  (if h : i ∈ S_pos then l b i * y (eS.symm ⟨i, h⟩) else 0)
              by_cases hi : i ∈ S_pos
              · simp only [hi, ↓reduceDIte]
                have hpos : 0 < l b i := (Finset.mem_filter.mp hi).2
                exact ⟨mul_nonneg hpos.le (hz _).1, mul_le_mul_of_nonneg_left (hz _).2 hpos.le⟩
              · simp [hi]
            exact ⟨ιS z, hιz, hπι z⟩
          have hint : (interior Bb).Nonempty := by
            have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'1
            let ystar : Fin r' → ℝ := fun _ => (r' : ℝ)⁻¹
            have hystar : ystar ∈ Bb := by
              have heq : ystar = ∑ j : Fin r', (r' : ℝ)⁻¹ • Pi.single j (1 : ℝ) := by
                ext j'
                simp only [ystar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                  mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              rw [heq]
              refine hconv.sum_mem (fun _ _ => inv_nonneg.mpr hr'_pos.le) ?_ (fun j _ => hBb_single j)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_inv_cancel₀ hr'_pos.ne']
            let U : Set (Fin r' → ℝ) := Set.univ.pi fun _ : Fin r' => Set.Ioo (0 : ℝ) (r' : ℝ)⁻¹
            have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
            have hU_sub : U ⊆ Bb := fun z hz => hdown ystar hystar z fun j =>
              ⟨(hz j (Set.mem_univ j)).1.le, (hz j (Set.mem_univ j)).2.le⟩
            exact ⟨fun _ => (2 * (r' : ℝ))⁻¹, interior_maximal hU_sub hU_open fun j _ =>
              ⟨by positivity, by
                have h1 : (r' : ℝ) < 2 * (r' : ℝ) := by linarith
                exact inv_strictAnti₀ hr'_pos h1⟩⟩
          exact ⟨⟨hconv, hcomp, hint⟩, hnn, hdown⟩
        have hBb_norm : IsNormalizedAntiBlocking Bb := by
          refine ⟨hBb_ab, fun j => ⟨⟨Pi.single j 1, hBb_single j, by simp⟩, ?_⟩⟩
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact (div_le_one (hl_eS_pos j)).mpr ((hl_att b (eS j).1).2 x hx)
        have hIBb_le : illuminationNumber Bb ≤ 2 ^ r - 1 := by
          obtain ⟨hEmpty, hNonEmpty⟩ := (theorem_1_2_part1 hr'1).1 Bb hBb_norm
          by_cases hH : minMissingCorners Bb = ∅
          · obtain ⟨hBb_cube, hIBb_eq⟩ := hEmpty hH
            by_cases hfull : S_pos = Finset.univ
            · exfalso; apply hnot
              refine ⟨fun i => (Finset.mem_filter.mp (show i ∈ S_pos by rw [hfull]; exact Finset.mem_univ i)).2, ?_⟩
              have h1Bb : (fun _ : Fin r' => (1 : ℝ)) ∈ Bb :=
                hBb_cube.symm ▸ fun _ => ⟨zero_le_one, le_rfl⟩
              have hι1 : ιS (fun _ : Fin r' => (1 : ℝ)) = l b := by
                ext i
                have hi : i ∈ S_pos := by rw [hfull]; exact Finset.mem_univ i
                change (if h : i ∈ S_pos then l b i * 1 else 0) = l b i
                simp [hi]
              rw [← hι1]; exact hι_mem _ h1Bb
            · have hr'_lt : r' < r := by
                have hss : S_pos ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hfull
                have hlt := Finset.card_lt_card hss
                simp only [Finset.card_univ, Fintype.card_fin] at hlt
                exact hlt
              have hpow : 2 ^ r' ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              have hpow2 : 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ r := by
                have : r = (r - 1) + 1 := by omega
                conv_rhs => rw [this, pow_succ]
                omega
              have hpos1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by norm_num)
              omega
          · have hHne : (minMissingCorners Bb).Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
            obtain ⟨_, _, hIub, _, _⟩ := hNonEmpty hHne
            have hpow_ge : 1 ≤ 2 ^ (r' - (minMissingCorners Bb).inf' hHne Finset.card) :=
              Nat.one_le_pow _ 2 (by norm_num)
            have hpow_le : 2 ^ r' ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr'le
            omega
        -- Obtain an optimal illuminating set `UB` for `Bb` (card `≤ 2^r - 1`) illuminating all of `Bb`
        have hr'dim : 1 ≤ Module.finrank ℝ (Fin r' → ℝ) := by simp; omega
        obtain ⟨UB, hUB_card, hUB_fr⟩ := exists_minLights_attained hr'dim hBb_ab.1 hBb_ab.1.frontier_subset
        let UB' : Finset (Fin r' → ℝ) := UB.filter (· ≠ 0)
        have hUB'_ne : UB'.Nonempty := by
          have h0fr : (0 : Fin r' → ℝ) ∈ frontier Bb := by
            rw [hBb_ab.1.frontier_eq_sdiff]
            refine ⟨hBb_ab.2.2 (Pi.single ⟨0, hr'1⟩ 1) (hBb_single _) 0 (fun j => ⟨le_rfl, by
              by_cases hj : j = ⟨0, hr'1⟩ <;> simp [hj]⟩), fun hint => ?_⟩
            obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hint
            have hneg : (-(ρ / 2)) • Pi.single ⟨0, hr'1⟩ (1 : ℝ) ∈ Bb := interior_subset <| hball <| by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
                abs_of_pos (half_pos hρ), Pi.norm_single, norm_one, mul_one]
              exact half_lt_self hρ
            have hnn := hBb_ab.2.1 _ hneg ⟨0, hr'1⟩
            simp at hnn; linarith
          obtain ⟨u, hu, huill⟩ := hUB_fr 0 h0fr
          exact ⟨u, Finset.mem_filter.mpr ⟨hu, huill.1⟩⟩
        have hUB'_all : IlluminatesSet Bb UB' Bb := by
          intro y hy
          by_cases hyint : y ∈ interior Bb
          · obtain ⟨u, hu⟩ := hUB'_ne
            exact ⟨u, hu, illuminates_of_mem_interior (Finset.mem_filter.mp hu).2 hyint⟩
          · have hyF : y ∈ frontier Bb := by rw [hBb_ab.1.frontier_eq_sdiff]; exact ⟨hy, hyint⟩
            obtain ⟨u, hu, huill⟩ := hUB_fr y hyF
            exact ⟨u, Finset.mem_filter.mpr ⟨hu, huill.1⟩, huill⟩
        -- For each `y ∈ Bb`, pick `(u, t, c)` with `c > 1` and `c • (y + t • u) ∈ interior Bb`
        have hloc_B : ∀ y ∈ Bb, ∃ u ∈ UB', ∃ t : ℝ, 0 < t ∧ ∃ c : ℝ, 1 < c ∧
            c • (y + t • u) ∈ interior Bb := by
          intro y hy
          obtain ⟨u, huU, _, t, ht, hint⟩ := hUB'_all y hy
          have hcont : Continuous fun s : ℝ => s • (y + t • u) := continuous_id.smul continuous_const
          have hopen : IsOpen ((fun s : ℝ => s • (y + t • u)) ⁻¹' interior Bb) :=
            isOpen_interior.preimage hcont
          have h1 : (1 : ℝ) ∈ (fun s : ℝ => s • (y + t • u)) ⁻¹' interior Bb := by simpa using hint
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1
          refine ⟨u, huU, t, ht, 1 + ρ / 2, by linarith, hball ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hρ)]
          exact half_lt_self hρ
        let uOf : (Fin r' → ℝ) → (Fin r' → ℝ) := fun y =>
          if hy : y ∈ Bb then Classical.choose (hloc_B y hy) else 0
        let tOf : (Fin r' → ℝ) → ℝ := fun y =>
          if hy : y ∈ Bb then Classical.choose (Classical.choose_spec (hloc_B y hy)).2 else 1
        let cOf : (Fin r' → ℝ) → ℝ := fun y =>
          if hy : y ∈ Bb then Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc_B y hy)).2).2 else 2
        have hloc_spec : ∀ y ∈ Bb, uOf y ∈ UB' ∧ 0 < tOf y ∧ 1 < cOf y ∧
            cOf y • (y + tOf y • uOf y) ∈ interior Bb := fun y hy => by
          dsimp [uOf, tOf, cOf]; simp only [hy, ↓reduceDIte]
          have h1 := Classical.choose_spec (hloc_B y hy)
          have h2 := Classical.choose_spec h1.2
          have h3 := Classical.choose_spec h2.2
          exact ⟨h1.1, h2.1, h3.1, h3.2⟩
        let U_y : (Fin r' → ℝ) → Set (Fin r' → ℝ) := fun y =>
          {y' | cOf y • (y' + tOf y • uOf y) ∈ interior Bb}
        have hUy_open : ∀ y, IsOpen (U_y y) := fun y =>
          isOpen_interior.preimage (by fun_prop)
        have hUy_cov : Bb ⊆ ⋃ y ∈ Bb, U_y y := fun y hy =>
          Set.mem_iUnion₂.mpr ⟨y, hy, (hloc_spec y hy).2.2.2⟩
        obtain ⟨S, hSBb, hSfin, hScov⟩ := hBb_ab.1.2.1.elim_finite_subcover_image
          (fun y _ => hUy_open y) hUy_cov
        let Sfin : Finset (Fin r' → ℝ) := hSfin.toFinset
        have hSne_S : Sfin.Nonempty := by
          obtain ⟨y₀, hy₀⟩ := hBb_ab.1.nonempty
          obtain ⟨y, hyS, _⟩ := Set.mem_iUnion₂.mp (hScov hy₀)
          exact ⟨y, hSfin.mem_toFinset.mpr hyS⟩
        let εOf : (Fin r' → ℝ) → ℝ := fun y => (1 - (cOf y)⁻¹) / (2 * tOf y)
        have hεOf_pos : ∀ y ∈ Sfin, 0 < εOf y := fun y hy => by
          have hyBb := hSBb (hSfin.mem_toFinset.mp hy)
          have hsp := hloc_spec y hyBb
          exact div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hsp.2.2.1)) (mul_pos two_pos hsp.2.1)
        let ε₀ : ℝ := Sfin.inf' hSne_S εOf
        have hε0_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr hεOf_pos
        let D : Finset ((Fin k → ℝ) × (Fin r → ℝ)) :=
          UB'.image fun u => ((0 : Fin k → ℝ), ιS u) + ε₀ • (p₀ - (corner b, (0 : Fin r → ℝ)))
        have hD_card : D.card ≤ 2 ^ r - 1 := by
          calc D.card ≤ UB'.card := Finset.card_image_le
            _ ≤ UB.card := Finset.card_filter_le _ _
            _ = illuminationNumber Bb := hUB_card
            _ ≤ 2 ^ r - 1 := hIBb_le
        apply hno_save b D hD_card
        rintro ⟨q, x⟩ ⟨hq, hx⟩
        have hq' : q = corner b := Set.mem_singleton_iff.mp hq
        subst hq'
        have hy' : πS x ∈ Bb := ⟨x, hx, rfl⟩
        obtain ⟨y, hyS, hmemUy⟩ := Set.mem_iUnion₂.mp (hScov hy')
        have hyBb : y ∈ Bb := hSBb hyS
        have hsp := hloc_spec y hyBb
        let u := uOf y; let t := tOf y; let c := cOf y
        have hεle : ε₀ ≤ (1 - c⁻¹) / (2 * t) := by
          change ε₀ ≤ εOf y
          exact Finset.inf'_le εOf (hSfin.mem_toFinset.mpr hyS)
        have htε_pos : 0 < t * ε₀ := mul_pos hsp.2.1 hε0_pos
        have htε_lt : t * ε₀ < 1 - c⁻¹ := by
          have h1 : t * ε₀ ≤ t * ((1 - c⁻¹) / (2 * t)) := mul_le_mul_of_nonneg_left hεle hsp.2.1.le
          have h2 : t * ((1 - c⁻¹) / (2 * t)) = (1 - c⁻¹) / 2 := by
            have htne : t ≠ 0 := hsp.2.1.ne'
            field_simp [htne]
          have h3 : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsp.2.2.1)
          linarith
        have h1m_pos : 0 < 1 - t * ε₀ := by
          have : 0 < c⁻¹ := inv_pos.mpr (by linarith [hsp.2.2.1])
          linarith
        have hcy'_fib : c • (x + t • ιS u) ∈ fiber K' (corner b) := by
          have hmemB : c • (πS x + t • u) ∈ Bb := interior_subset hmemUy
          have hιeq : ιS (c • (πS x + t • u)) = c • (x + t • ιS u) := by
            rw [map_smul, map_add, map_smul, hιπ x hx]
          rw [← hιeq]; exact hι_mem _ hmemB
        have hsc_mem : ((1 - t * ε₀)⁻¹) • (x + t • ιS u) ∈ fiber K' (corner b) := by
          have hcpos : 0 < c := by linarith [hsp.2.2.1]
          have hlam_pos : 0 < (1 - t * ε₀)⁻¹ / c := div_pos (inv_pos.mpr h1m_pos) hcpos
          have hlam_le : (1 - t * ε₀)⁻¹ / c ≤ 1 := by
            rw [div_le_one hcpos]
            have : c⁻¹ < 1 - t * ε₀ := by linarith
            exact (inv_le_comm₀ hcpos h1m_pos).mp this.le
          have h0mem : (0 : Fin r → ℝ) ∈ fiber K' (corner b) :=
            hasAntiBlockingFibers_zero_mem hab' (hK'_proj.symm ▸ hcorner_mem b)
          have hcomb := hfib_conv b h0mem hcy'_fib (sub_nonneg.mpr hlam_le) hlam_pos.le (by ring)
          have heq : (1 - (1 - t * ε₀)⁻¹ / c) • (0 : Fin r → ℝ) +
              ((1 - t * ε₀)⁻¹ / c) • (c • (x + t • ιS u)) = (1 - t * ε₀)⁻¹ • (x + t • ιS u) := by
            rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hcpos.ne']
          rwa [heq] at hcomb
        have hdir_ne : ((0 : Fin k → ℝ), ιS u) + ε₀ • (p₀ - (corner b, (0 : Fin r → ℝ))) ≠ 0 := by
          intro h0
          have hfst := congr_arg Prod.fst h0
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, zero_add, Prod.fst_zero] at hfst
          have hp01 : p₀.1 = corner b := sub_eq_zero.mp ((smul_eq_zero.mp hfst).resolve_left hε0_pos.ne')
          exact hcorner_not_int b (by
            rw [← hK'_proj]
            exact interior_maximal (Set.image_mono interior_subset)
              (isOpenMap_fst (interior K') isOpen_interior) ⟨p₀, hp₀, hp01⟩)
        refine ⟨((0 : Fin k → ℝ), ιS u) + ε₀ • (p₀ - (corner b, (0 : Fin r → ℝ))),
          Finset.mem_image_of_mem _ hsp.1, hdir_ne, t, hsp.2.1, ?_⟩
        have hseg : (corner b, x) + t • (((0 : Fin k → ℝ), ιS u) + ε₀ • (p₀ - (corner b, (0 : Fin r → ℝ)))) ∈
            openSegment ℝ p₀ (corner b, (1 - t * ε₀)⁻¹ • (x + t • ιS u)) := by
          refine ⟨t * ε₀, 1 - t * ε₀, htε_pos, h1m_pos, by ring, ?_⟩
          apply Prod.ext
          · ext j
            simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
            ring
          · ext j
            simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
            field_simp [h1m_pos.ne']; ring
        exact hK'.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hsc_mem) hseg
    -- Step C: Each `(corner b, 0)` and `(corner b, l b i • e_i)` are antipodal in `K'`,
    -- forcing `x i ≤ l b i` throughout `K'` and hence `l b i = L i` independent of `b`.
    have hbox_eq : ∀ b : Fin k → Bool,
        fiber K' (corner b) = {x : Fin r → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) (l b i)} := by
      intro b; ext x; constructor
      · intro hx i; exact ⟨(hab' (corner b) x hx).1 i, (hl_att b i).2 x hx⟩
      · intro hx; exact (hab' (corner b) (l b) (hbox_corner b).2).2 x hx
    have hcoord_le : ∀ (b : Fin k → Bool) (i : Fin r) (z : (Fin k → ℝ) × (Fin r → ℝ)),
        z ∈ K' → z.2 i ≤ l b i := by
      intro b i
      let ei : Fin r → ℝ := l b i • Pi.single i 1
      have hei_fib : ei ∈ fiber K' (corner b) := by
        rw [hbox_eq b]; intro j; dsimp [ei]; by_cases hj : j = i
        · subst hj; simp [(hbox_corner b).1 j |>.le]
        · simp [hj, (hbox_corner b).1 j |>.le]
      have hnotcompat : ¬ AreCompatible K' (corner b, 0) (corner b, ei) := by
        rintro ⟨_, w, hw0, hwi⟩
        obtain ⟨p₀, hp₀⟩ := hK'.2.2
        let vc : (Fin r → Bool) → (Fin r → ℝ) := fun c j => if c j then l b j else 0
        let c0 : Fin r → Bool := fun _ => false
        let ci : Fin r → Bool := fun j => decide (j = i)
        have hvc0 : vc c0 = 0 := by ext j; simp [vc, c0]
        have hvci : vc ci = ei := by
          ext j; dsimp [vc, ci, ei]; by_cases hj : j = i <;> simp [hj]
        have hc0_ne_ci : c0 ≠ ci := fun h => by
          have := congr_fun h i; simp [c0, ci] at this
        let restC : Finset (Fin r → Bool) := (Finset.univ.erase c0).erase ci
        let D : Finset ((Fin k → ℝ) × (Fin r → ℝ)) :=
          insert w (restC.image fun c => p₀ - (corner b, vc c))
        have hD_card : D.card ≤ 2 ^ r - 1 := by
          have h2r : 2 ≤ 2 ^ r := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
          have hrc : restC.card = 2 ^ r - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc0_ne_ci.symm, Finset.mem_univ ci⟩),
              Finset.card_erase_of_mem (Finset.mem_univ c0)]
            simp [Fintype.card_bool, Fintype.card_fin]; omega
          calc D.card ≤ (restC.image fun c => p₀ - (corner b, vc c)).card + 1 := Finset.card_insert_le _ _
            _ ≤ restC.card + 1 := by gcongr; exact Finset.card_image_le
            _ = 2 ^ r - 1 := by omega
        have hD_vc : ∀ c : Fin r → Bool, ∃ u ∈ D, Illuminates K' u (corner b, vc c) := by
          intro c
          by_cases h1 : c = c0
          · subst h1; rw [hvc0]; exact ⟨w, Finset.mem_insert_self _ _, hw0⟩
          · by_cases h2 : c = ci
            · subst h2; rw [hvci]; exact ⟨w, Finset.mem_insert_self _ _, hwi⟩
            · have hc_mem : c ∈ restC := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ c⟩⟩
              have hvc_fib : vc c ∈ fiber K' (corner b) := by
                rw [hbox_eq b]; intro j; dsimp [vc]; split_ifs <;> simp [(hbox_corner b).1 j |>.le]
              have hne : (corner b, vc c) ≠ p₀ := fun h =>
                (hcorner_fr b (vc c) hvc_fib).2 (h ▸ hp₀)
              exact ⟨p₀ - (corner b, vc c), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc_mem),
                illuminates_sub_of_mem_interior hne hp₀⟩
        apply hno_save b D hD_card
        rintro ⟨q, x⟩ ⟨hq, hx⟩
        have hq' : q = corner b := Set.mem_singleton_iff.mp hq
        subst hq'
        rw [hbox_eq b] at hx
        -- Express `x` as convex combination of `{vc c}`
        let wt : (Fin r → Bool) → ℝ := fun c =>
          ∏ j : Fin r, if c j then x j / l b j else 1 - x j / l b j
        have hwt_nn : ∀ c, 0 ≤ wt c := fun c => Finset.prod_nonneg fun j _ => by
          have hjpos := (hbox_corner b).1 j
          split_ifs
          · exact div_nonneg (hx j).1 hjpos.le
          · exact sub_nonneg.mpr ((div_le_one hjpos).mpr (hx j).2)
        have hwt_sum : ∑ c : Fin r → Bool, wt c = 1 := by
          have h := Fintype.prod_sum (fun (j : Fin r) (t : Bool) =>
            if t then x j / l b j else 1 - x j / l b j)
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
            Finset.prod_const_one] at h
          exact h.symm
        have hwt_pt : ∑ c : Fin r → Bool, wt c • vc c = x := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wt, vc]
          have h := Fintype.prod_sum (fun (j' : Fin r) (t : Bool) =>
            (if t then x j' / l b j' else 1 - x j' / l b j') *
              (if j' = j then (if t then l b j else 0) else 1))
          have hL : (∏ j' : Fin r, ∑ t : Bool,
              (if t then x j' / l b j' else 1 - x j' / l b j') *
                (if j' = j then (if t then l b j else 0) else 1)) = x j := by
            rw [Finset.prod_eq_single j]
            · simp [div_mul_cancel₀ _ ((hbox_corner b).1 j).ne']
            · intro j' _ hj'; simp [hj']
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hL] at h; rw [h]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.prod_mul_distrib]; congr 1
          rw [Finset.prod_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        have hex_pos : ∃ c : Fin r → Bool, 0 < wt c := by
          by_contra hall; push Not at hall
          have h0 : ∑ c, wt c = 0 := Finset.sum_eq_zero fun c _ => le_antisymm (hall c) (hwt_nn c)
          linarith
        obtain ⟨c₀, hc₀⟩ := hex_pos
        obtain ⟨u, huD, hu_ne, s, hs, hs_int⟩ := hD_vc c₀
        refine ⟨u, huD, hu_ne, wt c₀ * s, mul_pos hc₀ hs, ?_⟩
        by_cases hw1 : wt c₀ = 1
        · have hrest : ∀ c, c ≠ c₀ → wt c = 0 := fun c hc => by
            have hle : wt c₀ + wt c ≤ ∑ c', wt c' := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (s := {c₀, c}) (t := Finset.univ)
                (Finset.subset_univ _) (fun c' _ _ => hwt_nn c')
              rwa [Finset.sum_pair hc.symm] at this
            linarith [hwt_nn c]
          have hxeq : x = vc c₀ := by
            rw [← hwt_pt, Finset.sum_eq_single c₀ (fun c _ hc => by rw [hrest c hc, zero_smul])
              (fun h => absurd (Finset.mem_univ c₀) h), hw1, one_smul]
          rw [hxeq, hw1, one_mul]; exact hs_int
        · have hwlt : wt c₀ < 1 := lt_of_le_of_ne
            (by calc wt c₀ ≤ ∑ c, wt c := Finset.single_le_sum (fun c _ => hwt_nn c) (Finset.mem_univ c₀)
                  _ = 1 := hwt_sum) hw1
          have h1m : 0 < 1 - wt c₀ := sub_pos.mpr hwlt
          let y : Fin r → ℝ := (1 - wt c₀)⁻¹ • ∑ c ∈ Finset.univ.erase c₀, wt c • vc c
          have hy_fib : y ∈ fiber K' (corner b) := by
            have hsum_er : ∑ c ∈ Finset.univ.erase c₀, (1 - wt c₀)⁻¹ * wt c = 1 := by
              rw [← Finset.mul_sum]
              have hadd := Finset.add_sum_erase Finset.univ wt (Finset.mem_univ c₀)
              have : ∑ c ∈ Finset.univ.erase c₀, wt c = 1 - wt c₀ := by linarith
              rw [this, inv_mul_cancel₀ h1m.ne']
            have hy_eq : y = ∑ c ∈ Finset.univ.erase c₀, ((1 - wt c₀)⁻¹ * wt c) • vc c := by
              dsimp [y]; rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun c _ => by rw [mul_smul]
            rw [hy_eq]
            refine (hfib_conv b).sum_mem (fun c _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hwt_nn c))
              hsum_er fun c _ => ?_
            rw [hbox_eq b]; intro j; dsimp [vc]; split_ifs <;> simp [(hbox_corner b).1 j |>.le]
          have hseg : (corner b, x) + (wt c₀ * s) • u ∈
              openSegment ℝ ((corner b, vc c₀) + s • u) (corner b, y) := by
            refine ⟨wt c₀, 1 - wt c₀, hc₀, h1m, by ring, ?_⟩
            apply Prod.ext
            · simp only [Prod.smul_mk, Prod.fst_add, smul_add, smul_smul]
              calc wt c₀ • corner b + (wt c₀ * s) • u.1 + (1 - wt c₀) • corner b
                  = (wt c₀ + (1 - wt c₀)) • corner b + (wt c₀ * s) • u.1 := by rw [add_smul]; abel
                _ = corner b + (wt c₀ * s) • u.1 := by ring_nf; simp
            · simp only [Prod.smul_mk, Prod.snd_add, smul_add, smul_smul, y]
              rw [mul_inv_cancel₀ h1m.ne', one_smul]
              have hadd := Finset.add_sum_erase Finset.univ (fun c => wt c • vc c) (Finset.mem_univ c₀)
              rw [← hwt_pt, ← hadd]; abel
          exact hK'.1.openSegment_interior_closure_subset_interior hs_int (subset_closure hy_fib) hseg
      have hne0i : (corner b, (0 : Fin r → ℝ)) ≠ (corner b, ei) := by
        intro h; have := congr_fun (congr_arg Prod.snd h) i
        simp [ei] at this; exact ((hbox_corner b).1 i).ne this
      have hant : AreAntipodal K' (corner b, 0) (corner b, ei) :=
        (not_areCompatible_iff_areAntipodal hK'
          (hcorner_fr b 0 (hasAntiBlockingFibers_zero_mem hab' (hK'_proj.symm ▸ hcorner_mem b)))
          (hcorner_fr b ei hei_fib) hne0i).mp hnotcompat
      obtain ⟨_, _, ℓ, hℓlt, hℓbd⟩ := hant
      have hci_pos : 0 < ℓ (0, Pi.single i 1) := by
        have hdiff : (corner b, ei) = (corner b, 0) + l b i • ((0 : Fin k → ℝ), Pi.single i 1) := by
          apply Prod.ext <;> simp [ei]
        rw [hdiff, map_add, map_smul, smul_eq_mul] at hℓlt
        nlinarith [(hbox_corner b).1 i]
      have hcm_zero : ∀ m : Fin r, m ≠ i → ℓ (0, Pi.single m 1) = 0 := by
        intro m hmi
        let em : Fin r → ℝ := l b m • Pi.single m 1
        have hem_fib : em ∈ fiber K' (corner b) := by
          rw [hbox_eq b]; intro j; dsimp [em]; by_cases hj : j = m
          · subst hj; simp [(hbox_corner b).1 j |>.le]
          · simp [hj, (hbox_corner b).1 j |>.le]
        have heiem_fib : ei + em ∈ fiber K' (corner b) := by
          rw [hbox_eq b]; intro j; dsimp [ei, em]
          by_cases hji : j = i
          · subst hji; simp [hmi.symm, (hbox_corner b).1 j |>.le]
          · by_cases hjm : j = m
            · subst hjm; simp [hji, (hbox_corner b).1 j |>.le]
            · simp [hji, hjm, (hbox_corner b).1 j |>.le]
        have hge := (hℓbd (corner b, em) hem_fib).1
        have hle := (hℓbd (corner b, ei + em) heiem_fib).2
        have h1 : (corner b, em) = (corner b, 0) + l b m • ((0 : Fin k → ℝ), Pi.single m 1) := by
          apply Prod.ext <;> simp [em]
        have h2 : (corner b, ei + em) = (corner b, ei) + l b m • ((0 : Fin k → ℝ), Pi.single m 1) := by
          apply Prod.ext <;> simp [em]
        rw [h1, map_add, map_smul, smul_eq_mul] at hge
        rw [h2, map_add, map_smul, smul_eq_mul] at hle
        nlinarith [(hbox_corner b).1 m]
      intro ⟨q', x'⟩ hqx'
      have hsplit : (q', x') = (q', 0) + ∑ m : Fin r, x' m • ((0 : Fin k → ℝ), Pi.single m 1) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk, zero_add]
          ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hℓq'x' : ℓ (q', x') = ℓ (q', 0) + x' i * ℓ (0, Pi.single i 1) := by
        rw [hsplit, map_add, map_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · rw [map_smul, smul_eq_mul]
        · intro m _ hmi; rw [map_smul, smul_eq_mul, hcm_zero m hmi, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hℓei : ℓ (corner b, ei) = ℓ (corner b, 0) + l b i * ℓ (0, Pi.single i 1) := by
        have hdiff : (corner b, ei) = (corner b, 0) + l b i • ((0 : Fin k → ℝ), Pi.single i 1) := by
          apply Prod.ext <;> simp [ei]
        rw [hdiff, map_add, map_smul, smul_eq_mul]
      have h0le := (hℓbd (q', 0) (hasAntiBlockingFibers_zero_mem hab' ⟨(q', x'), hqx', rfl⟩)).1
      have hle_max := (hℓbd (q', x') hqx').2
      rw [hℓq'x', hℓei] at hle_max
      nlinarith
    -- Define `L i = l (fun _ => false) i > 0` and verify `K' = unitCube k ×ˢ ∏ [0, L i]`
    let b0 : Fin k → Bool := fun _ => false
    let L : Fin r → ℝ := l b0
    have hL_pos : ∀ i, 0 < L i := (hbox_corner b0).1
    have hl_eq_L : ∀ b i, l b i = L i := fun b i =>
      le_antisymm (hcoord_le b0 i (corner b, l b) (hbox_corner b).2)
        (hcoord_le b i (corner b0, l b0) (hbox_corner b0).2)
    have hK'_eq : K' = unitCube k ×ˢ {x : Fin r → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) (L i)} := by
      ext ⟨q, x⟩; constructor
      · intro hqx
        exact ⟨hK'_proj ▸ ⟨(q, x), hqx, rfl⟩,
          fun i => ⟨(hab' q x hqx).1 i, hcoord_le b0 i (q, x) hqx⟩⟩
      · rintro ⟨hqcube, hxL⟩
        have hqhull : q ∈ convexHull ℝ ((unitCube k).extremePoints ℝ) := by
          rw [(unitCube_isPolytope k).convexHull_extremePoints]; exact hqcube
        obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hqhull
        have heq : (q, x) = ∑ m, w m • (z m, x) := by
          apply Prod.ext
          · rw [Prod.fst_sum]; simpa using hsum.symm
          · rw [Prod.snd_sum]
            simp only [Prod.smul_mk, ← Finset.sum_smul, hw₁, one_smul]
        rw [heq]
        refine hK'.1.sum_mem (fun m _ => hw₀ m) hw₁ fun m _ => ?_
        have hzm := hz m
        rw [unitCube_extremePoints_eq] at hzm
        obtain ⟨b, hb⟩ := hzm
        rw [← hb]; change x ∈ fiber K' (corner b)
        rw [hbox_eq b]; intro i; rw [hl_eq_L b i]; exact hxL i
    refine ⟨L, hL_pos, ?_⟩
    have hK_img : K = Φ '' K' := by
      ext p; constructor
      · intro hp; exact ⟨Φ.symm p, ⟨p, hp, rfl⟩, Φ.apply_symm_apply p⟩
      · rintro ⟨_, ⟨p', hp', rfl⟩, rfl⟩; simpa using hp'
    rw [hK_img, hK'_eq]
    ext ⟨q, x⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Φ]
    constructor
    · rintro ⟨⟨q', x'⟩, ⟨hq', hx'⟩, heq⟩
      have h1 : ψk q' = q := congr_arg Prod.fst heq
      have h2 : x' = x := congr_arg Prod.snd heq
      subst h2
      exact ⟨h1 ▸ (hψk ▸ Set.mem_image_of_mem ψk hq'), hx'⟩
    · rintro ⟨hqQ, hxL⟩
      rw [← hψk] at hqQ
      obtain ⟨q', hq', rfl⟩ := hqQ
      exact ⟨(q', x), ⟨hq', hxL⟩, rfl⟩
  refine ⟨hIK_le, ?_, hrig⟩
  intro hOHQ
  have hdim1 : 1 ≤ Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) := by rw [hdimE]; omega
  by_cases hQpar : IsParallelotope Q
  · have hIQ : illuminationNumber Q = 2 ^ k := by
      have := hQpar.illuminationNumber (by rw [hdimQ]; omega)
      simpa [hdimQ] using this
    have hIle : illuminationNumber K ≤ 2 ^ (k + r) := by
      calc illuminationNumber K ≤ 2 ^ r * illuminationNumber Q := hIK_le
        _ = 2 ^ r * 2 ^ k := by rw [hIQ]
        _ = 2 ^ (k + r) := by rw [pow_add, mul_comm]
    unfold OrdinaryHadwiger; rw [hdimE]
    refine ⟨hIle, ⟨fun hIeq => ?_, fun hKpar => by
      have := hKpar.illuminationNumber hdim1; rwa [hdimE] at this⟩⟩
    obtain ⟨L, hLpos, hKeq⟩ := hrig hQpar hIeq
    obtain ⟨ψ, hψ⟩ := hQpar
    let eqvFin : (Fin (k + r) → ℝ) ≃ₗ[ℝ] ((Fin k → ℝ) × (Fin r → ℝ)) :=
      { toFun := fun u => (fun i => u (Fin.castAdd r i), fun j => u (Fin.natAdd k j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p => Fin.append p.1 p.2
        left_inv := fun u => by
          ext i; refine Fin.addCases ?_ ?_ i
          · intro j; simp [Fin.append_left]
          · intro j; simp [Fin.append_right]
        right_inv := fun p => by
          apply Prod.ext
          · ext j; simp [Fin.append_left]
          · ext j; simp [Fin.append_right] }
    let scaleL : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun x i => L i * x i
        map_add' := fun x y => by ext i; simp [mul_add]
        map_smul' := fun c x => by ext i; simp; ring
        invFun := fun x i => (L i)⁻¹ * x i
        left_inv := fun x => by ext i; dsimp only; field_simp [(hLpos i).ne']
        right_inv := fun x => by ext i; dsimp only; field_simp [(hLpos i).ne'] }
    let ψk : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)).toAffineEquiv.trans ψ
    have hψk : ψk '' unitCube k = Q := by
      rw [← hψ]; ext y; simp only [ψk, AffineEquiv.trans_apply, Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)) u, fun i => hu _, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimQ)).symm u, fun i => hu _, ?_⟩
        simp only [LinearEquiv.coe_toAffineEquiv, LinearEquiv.apply_symm_apply]
    let prodA : ((Fin k → ℝ) × (Fin r → ℝ)) ≃ᵃ[ℝ] ((Fin k → ℝ) × (Fin r → ℝ)) :=
      { toFun := fun p => (ψk p.1, scaleL p.2)
        invFun := fun p => (ψk.symm p.1, scaleL.symm p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp
        linear := ψk.linear.prodCongr scaleL
        map_vadd' := fun p v => by
          apply Prod.ext
          · exact ψk.map_vadd p.1 v.1
          · change scaleL (v.2 + p.2) = scaleL v.2 + scaleL p.2; exact map_add scaleL v.2 p.2 }
    refine ⟨((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimE.symm)).trans eqvFin).toAffineEquiv.trans prodA, ?_⟩
    rw [hKeq]
    ext ⟨q, x⟩; simp only [AffineEquiv.trans_apply, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, heq⟩
      have h1 : ψk ((eqvFin ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimE.symm)) u)).1) = q :=
        congr_arg Prod.fst heq
      have h2 : scaleL ((eqvFin ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimE.symm)) u)).2) = x :=
        congr_arg Prod.snd heq
      refine ⟨h1 ▸ (hψk ▸ Set.mem_image_of_mem ψk (fun i => hu _)), fun i => ?_⟩
      have hxi : L i * u ((finCongr hdimE.symm) (Fin.natAdd k i)) = x i := congr_fun h2 i
      have hu01 := hu ((finCongr hdimE.symm) (Fin.natAdd k i))
      rw [← hxi]; exact ⟨mul_nonneg (hLpos i).le hu01.1, by nlinarith [hu01.2, hLpos i]⟩
    · rintro ⟨hqQ, hxL⟩
      rw [← hψk] at hqQ
      obtain ⟨y, hycube, rfl⟩ := hqQ
      let z : Fin r → ℝ := fun i => (L i)⁻¹ * x i
      have hzcube : z ∈ unitCube r := fun i =>
        ⟨mul_nonneg (inv_nonneg.mpr (hLpos i).le) (hxL i).1, by
          have : (L i)⁻¹ * x i ≤ (L i)⁻¹ * L i := mul_le_mul_of_nonneg_left (hxL i).2 (inv_nonneg.mpr (hLpos i).le)
          rwa [inv_mul_cancel₀ (hLpos i).ne'] at this⟩
      refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdimE.symm)).symm (eqvFin.symm (y, z)),
        fun j => ?_, ?_⟩
      · change Fin.append y z ((finCongr hdimE.symm).symm j) ∈ Set.Icc (0 : ℝ) 1
        generalize (finCongr hdimE.symm).symm j = idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simpa [Fin.append_left] using hycube i
        · intro i; simpa [Fin.append_right] using hzcube i
      · simp only [LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        apply Prod.ext
        · rfl
        · ext i; change L i * ((L i)⁻¹ * x i) = x i; field_simp [(hLpos i).ne']
  · have hIQ_lt : illuminationNumber Q < 2 ^ k := by
      have hle := hOHQ.1; rw [hdimQ] at hle
      have hne : illuminationNumber Q ≠ 2 ^ k := fun heq => hQpar (hOHQ.2.mp (by rwa [hdimQ]))
      omega
    have hIK_lt : illuminationNumber K < 2 ^ (k + r) := by
      have h2r : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      calc illuminationNumber K ≤ 2 ^ r * illuminationNumber Q := hIK_le
        _ < 2 ^ r * 2 ^ k := Nat.mul_lt_mul_of_pos_left hIQ_lt h2r
        _ = 2 ^ (k + r) := by rw [pow_add, mul_comm]
    unfold OrdinaryHadwiger; rw [hdimE]
    refine ⟨hIK_lt.le, ⟨fun heq => absurd heq hIK_lt.ne, fun hKpar => ?_⟩⟩
    have := hKpar.illuminationNumber hdim1
    rw [hdimE] at this; omega

/-- Theorem 1.5(2) (Sharp missing-corner fiber bound):
If a fixed subset `A ⊆ Fin r` of size `a ≥ 2` never forms a present normalized corner of any
fiber `F_q` in which all coordinates of `A` have positive maximum `m_i(q) > 0`, then
`I(K) ≤ (2^r - 2^(r - a)) * I(Q)`. Moreover, this bound is sharp for every `2 ≤ a ≤ r`. -/
theorem theorem_1_5_part2 {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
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
        illuminationNumber K = (2 ^ r - 2 ^ (r - a)) * illuminationNumber (Prod.fst '' K)) := by
  have hcount : ∀ A : Finset (Fin r),
      (Finset.univ.filter fun T : Finset (Fin r) => ¬ A ⊆ T).card = 2 ^ r - 2 ^ (r - A.card) := by
    intro A
    let S_sup : Finset (Finset (Fin r)) := Finset.univ.filter fun T => A ⊆ T
    let S_avoid : Finset (Finset (Fin r)) := Finset.univ.filter fun T => ¬ A ⊆ T
    have hdisj : Disjoint S_sup S_avoid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S_sup ∪ S_avoid = Finset.univ := by
      ext T; simp [S_sup, S_avoid]; tauto
    have hsum : S_sup.card + S_avoid.card = 2 ^ r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      simp [Fintype.card_finset, Fintype.card_fin]
    have hsup_card : S_sup.card = 2 ^ (r - A.card) := by
      have hbij : S_sup = (Finset.univ \ A).powerset.image (fun U => A ∪ U) := by
        ext T; simp only [S_sup, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powerset]
        constructor
        · intro hAT
          refine ⟨T \ A, fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩, ?_⟩
          exact Finset.union_sdiff_of_subset hAT
        · rintro ⟨U, _, rfl⟩; exact Finset.subset_union_left
      rw [hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
        simp [Fintype.card_fin]
      · intro U₁ hU₁ U₂ hU₂ heq
        dsimp only at heq
        have hd1 : Disjoint A U₁ := Finset.disjoint_left.mpr fun i hiA hiU =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₁ hiU)).2 hiA
        have hd2 : Disjoint A U₂ := Finset.disjoint_left.mpr fun i hiA hiU =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₂ hiU)).2 hiA
        have h1 : (A ∪ U₁) \ A = U₁ := Finset.union_sdiff_cancel_left hd1
        have h2 : (A ∪ U₂) \ A = U₂ := Finset.union_sdiff_cancel_left hd2
        rw [← h1, ← h2, heq]
    change S_avoid.card = 2 ^ r - 2 ^ (r - A.card)
    omega
  have hupper : ∀ (K : Set ((Fin k → ℝ) × (Fin r → ℝ))), IsConvexBody K → HasAntiBlockingFibers K →
      ∀ A : Finset (Fin r), 2 ≤ A.card →
        (∀ q ∈ Prod.fst '' K,
          let m : Fin r → ℝ := fun i => sSup ((fun x : Fin r → ℝ => x i) '' fiber K q)
          (∀ i ∈ A, 0 < m i) →
          (fun i => if i ∈ A then m i else 0) ∉ fiber K q) →
        illuminationNumber K ≤ (2 ^ r - 2 ^ (r - A.card)) * illuminationNumber (Prod.fst '' K) := by
    intro K hK hab A _ hmiss
    obtain ⟨hQ, hvar, _⟩ := lemma_6_1_var_lift hk hr hK hab
    let Q := Prod.fst '' K
    have hkdim : 1 ≤ Module.finrank ℝ (Fin k → ℝ) := by simp; omega
    obtain ⟨DQ, hDQ_card, hDQ⟩ := exists_minLights_attained hkdim hQ hQ.frontier_subset
    let DQ' : Finset (Fin k → ℝ) := DQ.filter (· ≠ 0)
    have hDQ'_all : IlluminatesSet Q DQ' Q := by
      have hDQ'_ne : DQ'.Nonempty := by
        obtain ⟨p, hp⟩ := hQ.2.2
        let v : Fin k → ℝ := Pi.single ⟨0, hk⟩ 1
        have hv : v ≠ 0 := by intro h0; have := congr_fun h0 ⟨0, hk⟩; simp [v] at this
        let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ Q}
        have hSne : S.Nonempty := ⟨0, le_rfl, by have hpQ : p ∈ Q := interior_subset hp; simpa using hpQ⟩
        have hSbdd : BddAbove S := by
          obtain ⟨R, hR⟩ := hQ.2.1.isBounded.subset_closedBall p
          refine ⟨R / ‖v‖, fun t ht => ?_⟩
          have hmem := hR ht.2
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.1] at hmem
          exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hmem
        have hScl : IsClosed S :=
          (isClosed_Ici (a := (0 : ℝ))).inter
            (hQ.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
        have ht0 := hScl.csSup_mem hSne hSbdd
        have hq₀ : p + sSup S • v ∈ frontier Q := by
          rw [hQ.frontier_eq_sdiff]
          refine ⟨ht0.2, fun hint => ?_⟩
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
          let δ : ℝ := ρ / (2 * ‖v‖)
          have hδ : 0 < δ := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hv))
          have hmem : p + (sSup S + δ) • v ∈ Q := interior_subset <| hball <| by
            rw [Metric.mem_ball, dist_eq_norm, add_smul, ← add_assoc, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hδ.le]
            have : δ * ‖v‖ = ρ / 2 := by dsimp [δ]; field_simp [norm_ne_zero_iff.mpr hv]
            rw [this]; exact half_lt_self hρ
          have := le_csSup hSbdd ⟨by linarith [ht0.1], hmem⟩
          linarith
        obtain ⟨u, hu, huill⟩ := hDQ _ hq₀
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, huill.1⟩⟩
      intro q hq
      by_cases hqint : q ∈ interior Q
      · obtain ⟨u, hu⟩ := hDQ'_ne
        exact ⟨u, hu, illuminates_of_mem_interior (Finset.mem_filter.mp hu).2 hqint⟩
      · have hqF : q ∈ frontier Q := by rw [hQ.frontier_eq_sdiff]; exact ⟨hq, hqint⟩
        obtain ⟨u, hu, huill⟩ := hDQ q hqF
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, huill.1⟩, huill⟩
    let N : ℕ := DQ'.card
    let eDQ : Fin N ≃ DQ' := (Fintype.equivFinOfCardEq (Fintype.card_coe DQ')).symm
    let vj : Fin N → (Fin k → ℝ) := fun j => (eDQ j).1
    have hcov_U : Q ⊆ ⋃ j : Fin N, {q | Illuminates Q (vj j) q} := by
      intro q hq
      obtain ⟨v, hv, hvill⟩ := hDQ'_all q hq
      refine Set.mem_iUnion.mpr ⟨eDQ.symm ⟨v, hv⟩, ?_⟩
      simpa [vj] using hvill
    obtain ⟨Qj, hQj_spec, hQj_cov⟩ := compact_shrink_cover hQ.2.1
      (fun j => isOpen_illuminated_points Q (vj j)) hcov_U
    let L : Finset (Finset (Fin r)) := Finset.univ.filter fun T => ¬ A ⊆ T
    have hle := hvar (frontier K) hK.frontier_subset
      (hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset)
      N Qj vj (fun _ => L)
      (fun j => ⟨(hQj_spec j).1, (hQj_spec j).2.1⟩)
      (fun q ⟨p, hp, hpeq⟩ => hQj_cov (hpeq ▸ ⟨p, hK.frontier_subset hp, rfl⟩))
      (fun j q hq => (hQj_spec j).2.2 hq)
      (fun ⟨q, x⟩ hp => by
        have hqxK : (q, x) ∈ K := hK.frontier_subset hp
        have hqQ : q ∈ Q := ⟨(q, x), hqxK, rfl⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQj_cov hqQ)
        let S := posSupport x
        by_cases hAS : A ⊆ S
        · let m : Fin r → ℝ := fun i => sSup ((fun y : Fin r → ℝ => y i) '' fiber K q)
          have hfib_comp : IsCompact (fiber K q) := by
            have heq : fiber K q = Prod.snd '' (K ∩ ({q} ×ˢ Set.univ)) := by
              ext y; constructor
              · intro hy; exact ⟨(q, y), ⟨hy, Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
              · rintro ⟨⟨q', y'⟩, ⟨hq'K, hqq', _⟩, rfl⟩
                have hq' : q' = q := Set.mem_singleton_iff.mp hqq'
                rw [hq'] at hq'K; exact hq'K
            rw [heq]
            exact (hK.2.1.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
          have hfib_ne : (fiber K q).Nonempty := ⟨x, hqxK⟩
          have hm_att : ∀ i, (∃ y ∈ fiber K q, y i = m i) ∧ ∀ y ∈ fiber K q, y i ≤ m i := by
            intro i
            obtain ⟨y₀, hy₀, hmax⟩ := hfib_comp.exists_isMaxOn hfib_ne (continuous_apply i).continuousOn
            have hbdd : BddAbove ((fun y : Fin r → ℝ => y i) '' fiber K q) :=
              ⟨y₀ i, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
            have heq : m i = y₀ i :=
              le_antisymm (csSup_le (hfib_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))
                (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
            exact ⟨⟨y₀, hy₀, heq.symm⟩, fun y hy => heq ▸ hmax hy⟩
          have hm_pos : ∀ i ∈ A, 0 < m i := fun i hi =>
            lt_of_lt_of_le (Finset.mem_filter.mp (hAS hi)).2 ((hm_att i).2 x hqxK)
          have hnot_mem := hmiss q hqQ hm_pos
          have hex_lt : ∃ i ∈ A, x i < m i := by
            by_contra hall; push Not at hall
            apply hnot_mem
            refine (hab q x hqxK).2 (fun i => if i ∈ A then m i else 0) fun i => ?_
            split_ifs with hi
            · exact ⟨(hm_pos i hi).le, hall i hi⟩
            · exact ⟨le_rfl, (hab q x hqxK).1 i⟩
          obtain ⟨i₀, hi₀A, hi₀_lt⟩ := hex_lt
          have hxi0_pos : 0 < x i₀ := (Finset.mem_filter.mp (hAS hi₀A)).2
          let T := S.erase i₀
          have hTL : T ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsub =>
            (Finset.notMem_erase i₀ S) (hsub hi₀A)⟩
          refine ⟨j, hj, T, hTL, Finset.erase_subset i₀ S, (m i₀ - x i₀) / x i₀,
            div_pos (sub_pos.mpr hi₀_lt) hxi0_pos, ?_⟩
          obtain ⟨y₀, hy₀, hy₀_eq⟩ := (hm_att i₀).1
          refine (hab q y₀ hy₀).2 _ fun i => ?_
          simp only [Pi.smul_apply, smul_eq_mul, zeroOut, T, Finset.mem_erase]
          by_cases hi : i = i₀
          · subst hi
            have hnot : ¬ (i ≠ i ∧ i ∈ S) := fun h => h.1 rfl
            rw [if_neg hnot]
            have hval : (1 + (m i - x i) / x i) * x i = m i := by
              field_simp [hxi0_pos.ne']; ring
            rw [hval, ← hy₀_eq]; exact ⟨(hab q y₀ hy₀).1 i, le_rfl⟩
          · by_cases hiS : i ∈ S
            · have hyes : i ≠ i₀ ∧ i ∈ S := ⟨hi, hiS⟩
              rw [if_pos hyes, mul_zero]
              exact ⟨le_rfl, (hab q y₀ hy₀).1 i⟩
            · have hxi0 : x i = 0 := le_antisymm
                (not_lt.mp (by simpa [S, posSupport] using hiS)) ((hab q x hqxK).1 i)
              have hnot : ¬ (i ≠ i₀ ∧ i ∈ S) := fun h => hiS h.2
              rw [if_neg hnot, hxi0, mul_zero]
              exact ⟨le_rfl, (hab q y₀ hy₀).1 i⟩
        · refine ⟨j, hj, S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS⟩, Finset.Subset.rfl, 1, one_pos, ?_⟩
          have hz : zeroOut x S = 0 := by
            ext i; simp only [zeroOut, S, posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
            split_ifs with h
            · rfl
            · exact le_antisymm (not_lt.mp h) ((hab q x hqxK).1 i)
          rw [hz, smul_zero]
          exact hasAntiBlockingFibers_zero_mem hab hqQ)
    calc illuminationNumber K ≤ ∑ _ : Fin N, L.card := hle
      _ = N * (2 ^ r - 2 ^ (r - A.card)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcount A]
      _ = (2 ^ r - 2 ^ (r - A.card)) * DQ'.card := by dsimp [N]; ring
      _ ≤ (2 ^ r - 2 ^ (r - A.card)) * DQ.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
      _ = (2 ^ r - 2 ^ (r - A.card)) * illuminationNumber Q := by unfold illuminationNumber; rw [hDQ_card]
  refine ⟨hupper, fun a ha2 har => ?_⟩
  -- Sharpness witness `K = unitCube k ×ˢ (unitCube r ∩ {∑_{i ∈ A} x_i ≤ a - 1/2})`
  let A : Finset (Fin r) := Finset.univ.filter fun i : Fin r => i.1 < a
  have hA_card : A.card = a := by
    let emb : Fin a → Fin r := fun j => ⟨j.1, lt_of_lt_of_le j.2 har⟩
    have hemb_inj : Function.Injective emb := fun _ _ h => Fin.ext (by simpa [emb] using congr_arg Fin.val h)
    have hbij : A = (Finset.univ : Finset (Fin a)).image emb := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hbij, Finset.card_image_of_injective _ hemb_inj]
    simp
  let B : Set (Fin r → ℝ) := {x : Fin r → ℝ | x ∈ unitCube r ∧ ∑ i ∈ A, x i ≤ (a : ℝ) - 1 / 2}
  let K : Set ((Fin k → ℝ) × (Fin r → ℝ)) := unitCube k ×ˢ B
  have hB_conv : Convex ℝ B := by
    intro x hx y hy α β hα hβ hαβ
    refine ⟨(unitCube_isConvexBody r).1 hx.1 hy.1 hα hβ hαβ, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]
  have hB_comp : IsCompact B := by
    have hcl : IsClosed {x : Fin r → ℝ | ∑ i ∈ A, x i ≤ (a : ℝ) - 1 / 2} :=
      isClosed_le (by fun_prop) continuous_const
    exact (unitCube_isConvexBody r).2.1.inter_right hcl
  have hB_int : (interior B).Nonempty := by
    let x₀ : Fin r → ℝ := fun _ => 1 / 4
    have hopen : IsOpen ({x : Fin r → ℝ | ∀ i, 0 < x i ∧ x i < 1} ∩
        {x : Fin r → ℝ | ∑ i ∈ A, x i < (a : ℝ) - 1 / 2}) := by
      have h1 : IsOpen {x : Fin r → ℝ | ∀ i, 0 < x i ∧ x i < 1} := by
        have : {x : Fin r → ℝ | ∀ i, 0 < x i ∧ x i < 1} =
            ⋂ i : Fin r, ({x : Fin r → ℝ | 0 < x i} ∩ {x : Fin r → ℝ | x i < 1}) := by
          ext x; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i =>
          (isOpen_lt continuous_const (continuous_apply i)).inter
            (isOpen_lt (continuous_apply i) continuous_const)
      exact h1.inter (isOpen_lt (by fun_prop) continuous_const)
    have hsub : ({x : Fin r → ℝ | ∀ i, 0 < x i ∧ x i < 1} ∩
        {x : Fin r → ℝ | ∑ i ∈ A, x i < (a : ℝ) - 1 / 2}) ⊆ B := fun x ⟨h1, h2⟩ =>
      ⟨fun i => ⟨(h1 i).1.le, (h1 i).2.le⟩, h2.le⟩
    refine ⟨x₀, interior_maximal hsub hopen ⟨fun _ => by norm_num [x₀], ?_⟩⟩
    change ∑ _ ∈ A, (1 / 4 : ℝ) < (a : ℝ) - 1 / 2
    rw [Finset.sum_const, nsmul_eq_mul, hA_card]
    have ha2' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    linarith
  have hB_body : IsConvexBody B := ⟨hB_conv, hB_comp, hB_int⟩
  have hK_body : IsConvexBody K := (unitCube_isConvexBody k).prod hB_body
  have hK_ab : HasAntiBlockingFibers K := by
    intro q x hqx
    refine ⟨fun i => (hqx.2.1 i).1, fun y hy => ⟨hqx.1, fun i => ⟨(hy i).1, (hy i).2.trans (hqx.2.1 i).2⟩, ?_⟩⟩
    exact le_trans (Finset.sum_le_sum fun i _ => (hy i).2) hqx.2.2
  have hK_proj : Prod.fst '' K = unitCube k := by
    ext q; constructor
    · rintro ⟨⟨_, _⟩, ⟨hq, _⟩, rfl⟩; exact hq
    · intro hq
      obtain ⟨x, hx⟩ := hB_body.nonempty
      exact ⟨(q, x), ⟨hq, hx⟩, rfl⟩
  have hsingle_B : ∀ i : Fin r, Pi.single i (1 : ℝ) ∈ B := by
    intro i
    refine ⟨fun j => by by_cases hj : j = i <;> simp [hj], ?_⟩
    have hle : ∑ j ∈ A, (Pi.single i (1 : ℝ) : Fin r → ℝ) j ≤ 1 := by
      by_cases hi : i ∈ A
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro j hj; have hji : j ≠ i := fun h => hi (h ▸ hj); simp [hji]
    have ha2' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    linarith
  have hmiss : ∀ q ∈ Prod.fst '' K,
      let m : Fin r → ℝ := fun i => sSup ((fun x : Fin r → ℝ => x i) '' fiber K q)
      (∀ i ∈ A, 0 < m i) → (fun i => if i ∈ A then m i else 0) ∉ fiber K q := by
    intro q hqQ m _ hmem
    have hqcube : q ∈ unitCube k := hK_proj ▸ hqQ
    have hfib_eq : fiber K q = B := by ext x; simp [fiber, K, hqcube]
    have hm1 : ∀ i : Fin r, m i = 1 := fun i => by
      dsimp [m]; rw [hfib_eq]
      apply le_antisymm
      · refine csSup_le (hB_body.nonempty.image _) ?_
        rintro _ ⟨x, hx, rfl⟩; exact (hx.1 i).2
      · refine le_csSup ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (hx.1 i).2⟩ ⟨Pi.single i 1, hsingle_B i, by simp⟩
    rw [hfib_eq] at hmem
    have hsum := hmem.2
    have hval : ∑ i ∈ A, (if i ∈ A then m i else 0) = (a : ℝ) := by
      have : ∑ i ∈ A, (if i ∈ A then m i else 0) = ∑ _ ∈ A, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by simp [hi, hm1 i]
      rw [this, Finset.sum_const, nsmul_eq_mul, hA_card, mul_one]
    linarith
  refine ⟨K, A, hK_body, hK_ab, hA_card, hmiss, ?_⟩
  apply le_antisymm
  · have := hupper K hK_body hK_ab A (by omega) hmiss
    rwa [hA_card] at this
  · rw [hK_proj, unitCube_illuminationNumber hk]
    let S_avoid : Finset (Finset (Fin r)) := Finset.univ.filter fun S => ¬ A ⊆ S
    let cornerK : (Fin k → Bool) → (Fin k → ℝ) := fun b i => if b i then 1 else 0
    let V : Finset ((Fin k → ℝ) × (Fin r → ℝ)) :=
      (Finset.univ ×ˢ S_avoid).image fun p => (cornerK p.1, indicatorVec p.2)
    have hV_inj : Function.Injective (fun p : (Fin k → Bool) × Finset (Fin r) =>
        (cornerK p.1, indicatorVec p.2)) := by
      rintro ⟨b₁, S₁⟩ ⟨b₂, S₂⟩ heq
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      apply Prod.ext
      · ext i; have hi := congr_fun h1 i
        cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [cornerK, hb1, hb2] at hi ⊢
      · ext i; have hi := congr_fun h2 i
        by_cases hS1 : i ∈ S₁ <;> by_cases hS2 : i ∈ S₂ <;> simp [indicatorVec, hS1, hS2] at hi ⊢
    have hV_card : V.card = (2 ^ r - 2 ^ (r - a)) * 2 ^ k := by
      rw [Finset.card_image_of_injective _ hV_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      change 2 ^ k * S_avoid.card = _
      rw [hcount A, hA_card, mul_comm]
    have hV_sub : (V : Set ((Fin k → ℝ) × (Fin r → ℝ))) ⊆ K := by
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨⟨b, S⟩, hp, rfl⟩ := hmem
      have hS : ¬ A ⊆ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine ⟨fun i => by dsimp [cornerK]; split_ifs <;> simp,
        fun i => by dsimp [indicatorVec]; split_ifs <;> simp, ?_⟩
      have hlt : (A ∩ S).card < A.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
          fun heq => hS (heq ▸ Finset.inter_subset_right)⟩)
      have hsum_eq : ∑ i ∈ A, indicatorVec S i = ((A ∩ S).card : ℝ) := by
        have h1 : ∑ i ∈ A, indicatorVec S i = ∑ i ∈ A.filter (· ∈ S), (1 : ℝ) := by
          conv_rhs => rw [Finset.sum_filter]
          rfl
        have h2 : A.filter (· ∈ S) = A ∩ S := by ext i; simp
        rw [h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      have hle_nat : (A ∩ S).card + 1 ≤ a := by omega
      have hle_real : ((A ∩ S).card : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hle_nat
      linarith
    have hV_fr : (V : Set ((Fin k → ℝ) × (Fin r → ℝ))) ⊆ frontier K := by
      intro p hp
      rw [hK_body.frontier_eq_sdiff]
      refine ⟨hV_sub hp, fun hint => ?_⟩
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨⟨b, S⟩, _, rfl⟩ := hp
      rw [interior_prod_eq] at hint
      have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
        ext u; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      have h1 := hint.1
      rw [hpi, interior_pi_set Set.finite_univ] at h1
      have h0 := h1 ⟨0, hk⟩ (Set.mem_univ _)
      dsimp only at h0; rw [interior_Icc] at h0
      cases hb : b ⟨0, hk⟩ <;> simp [cornerK, hb] at h0
    have hV_ant : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → AreAntipodal K p q := by
      intro p hp q hq hpq
      have hpK : p ∈ K := hV_sub (Finset.mem_coe.mpr hp)
      have hqK : q ∈ K := hV_sub (Finset.mem_coe.mpr hq)
      obtain ⟨⟨b₁, S₁⟩, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨b₂, S₂⟩, _, rfl⟩ := Finset.mem_image.mp hq
      by_cases hb : b₁ = b₂
      · subst hb
        have hS_ne : S₁ ≠ S₂ := fun h => hpq (by rw [h])
        have hdiff : ∃ i : Fin r, (i ∈ S₁ ∧ i ∉ S₂) ∨ (i ∉ S₁ ∧ i ∈ S₂) := by
          by_contra hall; push Not at hall
          apply hS_ne; ext i
          exact ⟨fun h => (hall i).1 h, fun h => by_contra fun hn => (hall i).2 hn h⟩
        obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hdiff
        · refine ⟨hpK, hqK, -(LinearMap.proj i).comp (LinearMap.snd ℝ (Fin k → ℝ) (Fin r → ℝ)),
            by simp [indicatorVec, h1, h2], fun z hz => by
              simp [indicatorVec, h1, h2]; exact ⟨(hz.2.1 i).2, (hz.2.1 i).1⟩⟩
        · refine ⟨hpK, hqK, (LinearMap.proj i).comp (LinearMap.snd ℝ (Fin k → ℝ) (Fin r → ℝ)),
            by simp [indicatorVec, h1, h2], fun z hz => by
              simp [indicatorVec, h1, h2]; exact hz.2.1 i⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin k, b₁ i ≠ b₂ i := by
          by_contra hall; push Not at hall; exact hb (funext hall)
        cases hb1 : b₁ i <;> cases hb2 : b₂ i
        · exact absurd (hb1.trans hb2.symm) hi
        · refine ⟨hpK, hqK, (LinearMap.proj i).comp (LinearMap.fst ℝ (Fin k → ℝ) (Fin r → ℝ)),
            by simp [cornerK, hb1, hb2], fun z hz => by simp [cornerK, hb1, hb2]; exact hz.1 i⟩
        · refine ⟨hpK, hqK, -(LinearMap.proj i).comp (LinearMap.fst ℝ (Fin k → ℝ) (Fin r → ℝ)),
            by simp [cornerK, hb1, hb2], fun z hz => by
              simp [cornerK, hb1, hb2]; exact ⟨(hz.1 i).2, (hz.1 i).1⟩⟩
        · exact absurd (hb1.trans hb2.symm) hi
    have hdim1 : 1 ≤ Module.finrank ℝ ((Fin k → ℝ) × (Fin r → ℝ)) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; omega
    calc (2 ^ r - 2 ^ (r - a)) * 2 ^ k = V.card := hV_card.symm
      _ ≤ minLights K (V : Set _) := card_le_minLights_of_pairwise_antipodal hdim1 hK_body hV_sub hV_ant
      _ ≤ illuminationNumber K := minLights_mono hdim1 hK_body hK_body.frontier_subset hV_fr

/-- Theorem 1.5(3) (Single-facet-deletion / dual-halfspace obstruction):
1. For any `d ≥ 2`, polytope convex body `P ⊆ ℝ^d` with irredundant facet representation `(n, b)`:
   `P` remains bounded upon deleting every single facet inequality iff every open linear halfspace
   `{u : u v > 0}` (`v ≠ 0`) contains at least two outward facet normals `n_j`.
2. If every `(d - 1)`-polytope convex body satisfies `OrdinaryHadwiger` and `P` is a `d`-polytope
   convex body failing `OrdinaryHadwiger`, then `P` satisfies both equivalent properties for every
   irredundant facet representation `(n, b)`. -/
theorem theorem_1_5_part3 {d : ℕ} (hd : 2 ≤ d) :
    (∀ (P : Set (Fin d → ℝ)) (m : ℕ) (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      IsPolytope P → IsConvexBody P → IsIrredundantFacetRep P n b →
      ((∀ j₀ : Fin m, Bornology.IsBounded (deleteFacet n b j₀)) ↔
        ∀ v : Fin d → ℝ, v ≠ 0 → 2 ≤ (Finset.univ.filter fun j : Fin m => 0 < n j v).card)) ∧
    ((∀ F : Set (Fin (d - 1) → ℝ), IsPolytope F → IsConvexBody F → OrdinaryHadwiger F) →
      ∀ (P : Set (Fin d → ℝ)) (m : ℕ) (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
        IsPolytope P → IsConvexBody P → ¬ OrdinaryHadwiger P → IsIrredundantFacetRep P n b →
        (∀ j₀ : Fin m, Bornology.IsBounded (deleteFacet n b j₀)) ∧
        (∀ v : Fin d → ℝ, v ≠ 0 → 2 ≤ (Finset.univ.filter fun j : Fin m => 0 < n j v).card)) := by
  have hequiv : ∀ (P : Set (Fin d → ℝ)) (m : ℕ) (n : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      IsPolytope P → IsConvexBody P → IsIrredundantFacetRep P n b →
      ((∀ j₀ : Fin m, Bornology.IsBounded (deleteFacet n b j₀)) ↔
        ∀ v : Fin d → ℝ, v ≠ 0 → 2 ≤ (Finset.univ.filter fun j : Fin m => 0 < n j v).card) := by
    intro P m n b _ hP hrep
    constructor
    · intro hbdd v hv
      by_contra hlt; push Not at hlt
      let posJ : Finset (Fin m) := Finset.univ.filter fun j => 0 < n j v
      obtain ⟨z₀, hz₀⟩ := hP.nonempty
      have hz₀_ineq : ∀ j, n j z₀ ≤ b j := by rwa [hrep.2.1] at hz₀
      have hcard_le : posJ.card ≤ 1 := by change posJ.card < 2 at hlt; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
      · have hray : ∀ t : ℝ, 0 ≤ t → z₀ + t • v ∈ P := fun t ht => by
          rw [hrep.2.1]; intro j
          have hj_le : n j v ≤ 0 := by
            by_contra hpos; push Not at hpos
            have : j ∈ posJ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
            have hne : posJ.Nonempty := ⟨j, this⟩
            exact (Finset.card_pos.mpr hne).ne' h0
          rw [map_add, map_smul, smul_eq_mul]
          nlinarith [hz₀_ineq j]
        obtain ⟨R, hR⟩ := hP.2.1.isBounded.subset_closedBall z₀
        let t : ℝ := (R + 1) / ‖v‖
        have ht : 0 ≤ t := div_nonneg (by
          have h0R : 0 ≤ R := by
            have := hR hz₀; rw [Metric.mem_closedBall, dist_self] at this; exact this
          linarith) (norm_nonneg v)
        have hmem := hR (hray t ht)
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht] at hmem
        have : t * ‖v‖ = R + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
        linarith
      · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp h1
        have hray : ∀ t : ℝ, 0 ≤ t → z₀ + t • v ∈ deleteFacet n b j₀ := fun t ht j hjj0 => by
          have hj_le : n j v ≤ 0 := by
            by_contra hpos; push Not at hpos
            have hmem : j ∈ posJ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
            rw [hj₀_eq, Finset.mem_singleton] at hmem
            exact hjj0 hmem
          rw [map_add, map_smul, smul_eq_mul]
          nlinarith [hz₀_ineq j]
        obtain ⟨R, hR⟩ := (hbdd j₀).subset_closedBall z₀
        have h0R : 0 ≤ R := by
          have := hR (fun j _ => hz₀_ineq j)
          rw [Metric.mem_closedBall, dist_self] at this; exact this
        let t : ℝ := (R + 1) / ‖v‖
        have ht : 0 ≤ t := div_nonneg (by linarith) (norm_nonneg v)
        have hmem := hR (hray t ht)
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht] at hmem
        have : t * ‖v‖ = R + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
        linarith
    · intro hcard j₀
      by_contra hunbdd
      have hseq : ∀ k : ℕ, ∃ z ∈ deleteFacet n b j₀, ((k : ℝ) + 1) ≤ ‖z‖ := by
        intro k
        by_contra hall; push Not at hall
        apply hunbdd
        exact (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := (k : ℝ) + 1)).subset fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hall z hz).le
      choose z hz_mem hz_norm using hseq
      have hzn_pos : ∀ k, 0 < ‖z k‖ := fun k => lt_of_lt_of_le (by positivity) (hz_norm k)
      let vseq : ℕ → Fin d → ℝ := fun k => ‖z k‖⁻¹ • z k
      have hv_sphere : ∀ k, vseq k ∈ Metric.sphere (0 : Fin d → ℝ) 1 := fun k => by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hzn_pos k).le),
          inv_mul_cancel₀ (hzn_pos k).ne']
      obtain ⟨v, hv_mem, φ, hφmono, hφtend⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).tendsto_subseq hv_sphere
      have hv_ne : v ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hv_mem
        intro h0; rw [h0, norm_zero] at hv_mem; norm_num at hv_mem
      have hnj_le : ∀ j : Fin m, j ≠ j₀ → n j v ≤ 0 := by
        intro j hjj0
        have htend_j : Tendsto (fun k => n j (vseq (φ k))) atTop (nhds (n j v)) :=
          ((n j).continuous_of_finiteDimensional.tendsto v).comp hφtend
        have hinv_tend : Tendsto (fun k => ‖z (φ k)‖⁻¹ * max (b j) 0) atTop (nhds 0) := by
          have h1 : Tendsto (fun k => ‖z (φ k)‖⁻¹) atTop (nhds 0) := by
            refine squeeze_zero (g := fun k => (((φ k : ℕ) : ℝ) + 1)⁻¹)
              (fun k => inv_nonneg.mpr (hzn_pos _).le) (fun k => ?_) ?_
            · exact (inv_le_inv₀ (hzn_pos _) (by positivity)).mpr (hz_norm (φ k))
            · have : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
                simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
              exact this.comp hφmono.tendsto_atTop
          simpa using h1.mul_const (max (b j) 0)
        refine le_of_tendsto_of_tendsto htend_j hinv_tend (Eventually.of_forall fun k => ?_)
        change n j (‖z (φ k)‖⁻¹ • z (φ k)) ≤ ‖z (φ k)‖⁻¹ * max (b j) 0
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left ((hz_mem (φ k) j hjj0).trans (le_max_left _ _))
          (inv_nonneg.mpr (hzn_pos _).le)
      have hsub : (Finset.univ.filter fun j : Fin m => 0 < n j v) ⊆ {j₀} := by
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hne
        exact not_lt.mpr (hnj_le j hne) (Finset.mem_filter.mp hj).2
      have hle1 : (Finset.univ.filter fun j : Fin m => 0 < n j v).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hge2 := hcard v hv_ne
      omega
  refine ⟨hequiv, fun hIH P m n b hPoly hP hnotOH hrep => ?_⟩
  have hbdd : ∀ j₀ : Fin m, Bornology.IsBounded (deleteFacet n b j₀) := by
    intro j₀
    by_contra hunbdd
    have hnot_all : ¬ ∀ j : Fin m, Bornology.IsBounded (deleteFacet n b j) := fun h => hunbdd (h j₀)
    have hnot_card := mt (hequiv P m n b hPoly hP hrep).mpr hnot_all
    -- Actually extract recession direction directly for `j₀`:
    have hseq : ∀ k : ℕ, ∃ z ∈ deleteFacet n b j₀, ((k : ℝ) + 1) ≤ ‖z‖ := by
      intro k
      by_contra hall; push Not at hall
      apply hunbdd
      exact (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := (k : ℝ) + 1)).subset fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hall z hz).le
    choose z hz_mem hz_norm using hseq
    have hzn_pos : ∀ k, 0 < ‖z k‖ := fun k => lt_of_lt_of_le (by positivity) (hz_norm k)
    let vseq : ℕ → Fin d → ℝ := fun k => ‖z k‖⁻¹ • z k
    have hv_sphere : ∀ k, vseq k ∈ Metric.sphere (0 : Fin d → ℝ) 1 := fun k => by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hzn_pos k).le),
        inv_mul_cancel₀ (hzn_pos k).ne']
    obtain ⟨v, hv_mem, φ, hφmono, hφtend⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).tendsto_subseq hv_sphere
    have hv_ne : v ≠ 0 := by
      rw [Metric.mem_sphere, dist_zero_right] at hv_mem
      intro h0; rw [h0, norm_zero] at hv_mem; norm_num at hv_mem
    have hnj_le : ∀ j : Fin m, j ≠ j₀ → n j v ≤ 0 := by
      intro j hjj0
      have htend_j : Tendsto (fun k => n j (vseq (φ k))) atTop (nhds (n j v)) :=
        ((n j).continuous_of_finiteDimensional.tendsto v).comp hφtend
      have hinv_tend : Tendsto (fun k => ‖z (φ k)‖⁻¹ * max (b j) 0) atTop (nhds 0) := by
        have h1 : Tendsto (fun k => ‖z (φ k)‖⁻¹) atTop (nhds 0) := by
          refine squeeze_zero (g := fun k => (((φ k : ℕ) : ℝ) + 1)⁻¹)
            (fun k => inv_nonneg.mpr (hzn_pos _).le) (fun k => ?_) ?_
          · exact (inv_le_inv₀ (hzn_pos _) (by positivity)).mpr (hz_norm (φ k))
          · have : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
              simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            exact this.comp hφmono.tendsto_atTop
        simpa using h1.mul_const (max (b j) 0)
      refine le_of_tendsto_of_tendsto htend_j hinv_tend (Eventually.of_forall fun k => ?_)
      change n j (‖z (φ k)‖⁻¹ • z (φ k)) ≤ ‖z (φ k)‖⁻¹ * max (b j) 0
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ((hz_mem (φ k) j hjj0).trans (le_max_left _ _))
        (inv_nonneg.mpr (hzn_pos _).le)
    have hnj0_pos : 0 < n j₀ v := by
      by_contra hle; push Not at hle
      obtain ⟨p₀, hp₀⟩ := hP.nonempty
      have hp₀_ineq : ∀ j, n j p₀ ≤ b j := by rwa [hrep.2.1] at hp₀
      have hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • v ∈ P := fun t ht => by
        rw [hrep.2.1]; intro j
        rw [map_add, map_smul, smul_eq_mul]
        by_cases hj : j = j₀
        · subst hj; nlinarith [hp₀_ineq j]
        · nlinarith [hp₀_ineq j, hnj_le j hj]
      obtain ⟨R, hR⟩ := hP.2.1.isBounded.subset_closedBall p₀
      have h0R : 0 ≤ R := by
        have := hR hp₀; rw [Metric.mem_closedBall, dist_self] at this; exact this
      let t : ℝ := (R + 1) / ‖v‖
      have ht : 0 ≤ t := div_nonneg (by linarith) (norm_nonneg v)
      have hmem := hR (hray t ht)
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht] at hmem
      have : t * ‖v‖ = R + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)
      linarith
    -- Pick a base point `z₁` on the hyperplane `n j₀ = b j₀`
    obtain ⟨z₁, hz₁_eq⟩ : ∃ z₁ : Fin d → ℝ, n j₀ z₁ = b j₀ :=
      ⟨(b j₀ / n j₀ v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnj0_pos.ne']⟩
    -- Build affine coordinates `Φ : (Fin (d - 1) → ℝ) × (Fin 1 → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)`
    -- mapping `(q, t) ↦ z₁ + eH q - (t 0) • v` where `H = ker (n j₀)`.
    let H : Submodule ℝ (Fin d → ℝ) := LinearMap.ker (n j₀)
    have hHdim : Module.finrank ℝ H = d - 1 := by
      have hsurj : Function.Surjective (n j₀) := fun r =>
        ⟨(r / n j₀ v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnj0_pos.ne']⟩
      have h := LinearMap.finrank_range_add_finrank_ker (n j₀)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at h
      change Module.finrank ℝ (LinearMap.ker (n j₀)) = d - 1
      omega
    let eH : (Fin (d - 1) → ℝ) ≃ₗ[ℝ] H :=
      ((Module.finBasisOfFinrankEq ℝ H hHdim).equivFun).symm
    let linΦ : ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
      (H.subtype.comp eH.toLinearMap).coprod
        (LinearMap.smulRight (LinearMap.proj (0 : Fin 1)) (-v))
    have hlinΦ_inj : Function.Injective linΦ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨q, t⟩ h0
      have hn0 := congr_arg (n j₀) h0
      have hker_q : n j₀ (H.subtype (eH q)) = 0 := LinearMap.mem_ker.mp (eH q).2
      simp only [linΦ, LinearMap.coprod_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.smulRight_apply, LinearMap.proj_apply, map_add, map_smul, map_neg, map_zero,
        hker_q, zero_add, smul_eq_mul] at hn0
      have ht0 : t 0 = 0 := by nlinarith
      have ht_eq : t = 0 := by ext i; fin_cases i; exact ht0
      subst ht_eq
      simp only [linΦ, LinearMap.coprod_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.zero_apply, zero_smul, add_zero] at h0
      have hq0 : q = 0 := eH.injective (Subtype.ext (by simpa using h0))
      exact Prod.ext hq0 rfl
    have hlinΦ_bij : Function.Bijective linΦ := by
      refine ⟨hlinΦ_inj, ?_⟩
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hlinΦ_inj, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    let Φ : ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ) :=
      (LinearEquiv.ofBijective linΦ hlinΦ_bij).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ z₁)
    have hΦ_apply : ∀ (q : Fin (d - 1) → ℝ) (t : Fin 1 → ℝ),
        Φ (q, t) = z₁ + (eH q).1 - t 0 • v := by
      intro q t
      change ((eH q).1 + t 0 • (-v)) + z₁ = z₁ + (eH q).1 - t 0 • v
      rw [smul_neg]; abel
    let K' : Set ((Fin (d - 1) → ℝ) × (Fin 1 → ℝ)) := Φ.symm '' P
    have hK' : IsConvexBody K' := hP.affineEquiv Φ.symm
    have hK'_ab : HasAntiBlockingFibers K' := by
      intro q t hqt
      have hΦqt : Φ (q, t) ∈ P := by
        obtain ⟨z, hzP, hzeq⟩ := hqt
        rw [← hzeq, Φ.apply_symm_apply]; exact hzP
      have hΦineq : ∀ j, n j (Φ (q, t)) ≤ b j := by rwa [hrep.2.1] at hΦqt
      have ht0_nn : 0 ≤ t 0 := by
        have h := hΦineq j₀
        rw [hΦ_apply, map_sub, map_add, map_smul, smul_eq_mul, hz₁_eq,
          LinearMap.mem_ker.mp (eH q).2, add_zero] at h
        nlinarith
      refine ⟨fun i => by fin_cases i; exact ht0_nn, fun t' ht' => ?_⟩
      refine ⟨Φ (q, t'), ?_, Φ.symm_apply_apply _⟩
      rw [hrep.2.1]; intro j
      have hdiff : Φ (q, t') = Φ (q, t) + (t 0 - t' 0) • v := by
        rw [hΦ_apply, hΦ_apply, sub_smul]; abel
      by_cases hj : j = j₀
      · subst hj
        rw [hΦ_apply, map_sub, map_add, map_smul, smul_eq_mul, hz₁_eq,
          LinearMap.mem_ker.mp (eH q).2, add_zero]
        nlinarith [(ht' 0).1]
      · rw [hdiff, map_add, map_smul, smul_eq_mul]
        have hdt : 0 ≤ t 0 - t' 0 := sub_nonneg.mpr (ht' 0).2
        nlinarith [hΦineq j, hnj_le j hj]
    have hK'_poly : IsPolytope K' := by
      obtain ⟨S, rfl⟩ := hPoly
      refine ⟨S.image Φ.symm, ?_⟩
      rw [Finset.coe_image]
      exact Φ.symm.toAffineMap.image_convexHull (S : Set _)
    have hQ_poly : IsPolytope (Prod.fst '' K') := by
      obtain ⟨S, hS⟩ := hK'_poly
      refine ⟨S.image Prod.fst, ?_⟩
      rw [Finset.coe_image, hS]
      exact (LinearMap.fst ℝ (Fin (d - 1) → ℝ) (Fin 1 → ℝ)).toAffineMap.image_convexHull (S : Set _)
    have hQ_body : IsConvexBody (Prod.fst '' K') := isConvexBody_fst_image hK'
    have hOH_Q : OrdinaryHadwiger (Prod.fst '' K') := hIH _ hQ_poly hQ_body
    have hOH_K' : OrdinaryHadwiger K' :=
      (theorem_1_5_part1 (by omega : 1 ≤ d - 1) le_rfl hK' hK'_ab).2.1 hOH_Q
    exact hnotOH ((ordinaryHadwiger_affineEquiv_iff Φ.symm).mp hOH_K')
  exact ⟨hbdd, (hequiv P m n b hPoly hP hrep).mp hbdd⟩

end CubeIllumination
