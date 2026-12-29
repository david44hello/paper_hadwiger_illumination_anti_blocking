-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Powerset

/-!
# Section 3: Anti-Blocking Convex Bodies from Binary Corners

Proves Lemma 3.1 (exact finite sign-covering criterion via polar gauge `γ`) and all four parts
of Theorem 1.2 for arbitrary (not necessarily polyhedral or smooth) normalized anti-blocking
convex bodies `K ⊆ [0, 1]^d`.
-/

open Set Finset Filter
open scoped BigOperators Classical Topology

namespace CubeIllumination

namespace Sec3ABAux

private lemma zero_mem_of_antiBlocking {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsAntiBlocking K) :
    (0 : Fin d → ℝ) ∈ K := by
  obtain ⟨x, hx⟩ := hK.1.nonempty
  exact hK.2.2 x hx 0 (fun i => ⟨le_rfl, hK.2.1 x hx i⟩)

private lemma subset_unitCube_of_normAB {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) : K ⊆ unitCube d := by
  intro x hx i
  exact ⟨hK.1.2.1 x hx i, hK.2 i |>.2 ⟨x, hx, rfl⟩⟩

private lemma single_mem_of_normAB {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) (i : Fin d) :
    (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ K := by
  obtain ⟨x, hxK, hxi⟩ := (hK.2 i).1
  refine hK.1.2.2 x hxK (Pi.single i (1 : ℝ)) fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [hxi]
  · simp [hj, hK.1.2.1 x hxK j]

private lemma indicatorVec_singleton {d : ℕ} (i : Fin d) :
    indicatorVec ({i} : Finset (Fin d)) = Pi.single i (1 : ℝ) := by
  ext j; by_cases hj : j = i <;> simp [indicatorVec, hj]

private lemma dotProduct_single_one {d : ℕ} (i : Fin d) (y : Fin d → ℝ) :
    dotProduct (Pi.single i (1 : ℝ)) y = y i := by
  simp [dotProduct, Pi.single_apply]

private lemma posSupport_indicatorVec {d : ℕ} (S : Finset (Fin d)) :
    posSupport (indicatorVec S) = S := by
  ext i
  rw [posSupport, Finset.mem_filter]
  by_cases hi : i ∈ S <;> simp [indicatorVec, hi]

private lemma singleton_mem_presentCorners {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) (i : Fin d) :
    ({i} : Finset (Fin d)) ∈ presentCorners K := by
  simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and, indicatorVec_singleton]
  exact single_mem_of_normAB hK i

private lemma empty_mem_presentCorners {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) :
    (∅ : Finset (Fin d)) ∈ presentCorners K := by
  simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : indicatorVec (∅ : Finset (Fin d)) = 0 := by ext i; simp [indicatorVec]
  rw [h0]; exact zero_mem_of_antiBlocking hK.1

private lemma presentCorners_downward {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {S T : Finset (Fin d)}
    (hS : S ∈ presentCorners K) (hTS : T ⊆ S) : T ∈ presentCorners K := by
  simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  refine hK.1.2.2 (indicatorVec S) hS (indicatorVec T) fun i => ?_
  dsimp [indicatorVec]
  by_cases hiT : i ∈ T
  · simp [hiT, hTS hiT]
  · by_cases hiS : i ∈ S <;> simp [hiT, hiS]

private lemma zero_mem_polarSet {d : ℕ} (K : Set (Fin d → ℝ)) :
    (0 : Fin d → ℝ) ∈ polarSet K :=
  ⟨fun _ => le_rfl, fun _ _ => by simp⟩

private lemma single_mem_polarSet {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) (i : Fin d) :
    (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ polarSet K := by
  refine ⟨fun j => by by_cases hj : j = i <;> simp [hj], fun z hz => ?_⟩
  rw [dotProduct_single_one]
  exact (subset_unitCube_of_normAB hK hz i).2

private lemma polarSet_subset_unitCube {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) : polarSet K ⊆ unitCube d := by
  intro a ha i
  refine ⟨ha.1 i, ?_⟩
  have hle := ha.2 (Pi.single i (1 : ℝ)) (single_mem_of_normAB hK i)
  simpa [dotProduct, Pi.single_apply] using hle

private lemma isCompact_polarSet {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) : IsCompact (polarSet K) := by
  have hcl : IsClosed (polarSet K) := by
    have heq : polarSet K = (⋂ i : Fin d, {a : Fin d → ℝ | 0 ≤ a i}) ∩
        (⋂ z ∈ K, {a : Fin d → ℝ | dotProduct a z ≤ 1}) := by
      ext a; simp [polarSet]
    rw [heq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    refine isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    unfold dotProduct; fun_prop
  exact (unitCube_isConvexBody d).2.1.of_isClosed_subset hcl (polarSet_subset_unitCube hK)

private lemma polarGauge_attained {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) (y : Fin d → ℝ) :
    (∃ a ∈ polarSet K, dotProduct a y = polarGauge K y) ∧
    (∀ a ∈ polarSet K, dotProduct a y ≤ polarGauge K y) := by
  have hne : (polarSet K).Nonempty := ⟨0, zero_mem_polarSet K⟩
  have hcont : Continuous (fun a : Fin d → ℝ => dotProduct a y) := by
    unfold dotProduct; fun_prop
  obtain ⟨a₀, ha₀, hmax⟩ := (isCompact_polarSet hK).exists_isMaxOn hne hcont.continuousOn
  have hbdo : BddAbove ((fun a => dotProduct a y) '' polarSet K) :=
    ⟨dotProduct a₀ y, by rintro _ ⟨a, ha, rfl⟩; exact hmax ha⟩
  have hge : dotProduct a₀ y ≤ polarGauge K y := le_csSup hbdo ⟨a₀, ha₀, rfl⟩
  have hle : polarGauge K y ≤ dotProduct a₀ y :=
    csSup_le ⟨dotProduct a₀ y, ⟨a₀, ha₀, rfl⟩⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hmax ha)
  have heq : polarGauge K y = dotProduct a₀ y := le_antisymm hle hge
  exact ⟨⟨a₀, ha₀, heq.symm⟩, fun a ha => heq ▸ hmax ha⟩

private lemma polarGauge_nonneg {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) (y : Fin d → ℝ) : 0 ≤ polarGauge K y := by
  have := (polarGauge_attained hK y).2 0 (zero_mem_polarSet K)
  simpa using this

private lemma polarGauge_zero {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) : polarGauge K 0 = 0 := by
  obtain ⟨a, _, ha⟩ := (polarGauge_attained hK 0).1
  simpa using ha.symm

private lemma polarGauge_mono {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {y z : Fin d → ℝ}
    (hyz : ∀ i, y i ≤ z i) : polarGauge K y ≤ polarGauge K z := by
  obtain ⟨a, ha, hay⟩ := (polarGauge_attained hK y).1
  rw [← hay]
  calc dotProduct a y = ∑ i, a i * y i := rfl
    _ ≤ ∑ i, a i * z i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hyz i) (ha.1 i)
    _ ≤ polarGauge K z := (polarGauge_attained hK z).2 a ha

private lemma polarGauge_smul {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {c : ℝ} (hc : 0 ≤ c) (y : Fin d → ℝ) :
    polarGauge K (c • y) = c * polarGauge K y := by
  apply le_antisymm
  · obtain ⟨a, ha, hcy⟩ := (polarGauge_attained hK (c • y)).1
    rw [← hcy, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((polarGauge_attained hK y).2 a ha) hc
  · obtain ⟨a, ha, hy⟩ := (polarGauge_attained hK y).1
    rw [← hy, ← smul_eq_mul, ← dotProduct_smul]
    exact (polarGauge_attained hK (c • y)).2 a ha

private lemma continuous_polarGauge {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) : Continuous (polarGauge K) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / ((d : ℝ) + 1), div_pos hε (by positivity), fun z hdist => ?_⟩
  have hdiff : ∀ u v : Fin d → ℝ, polarGauge K u - polarGauge K v ≤ (d : ℝ) * dist u v := by
    intro u v
    obtain ⟨a, ha, hau⟩ := (polarGauge_attained hK u).1
    have hav := (polarGauge_attained hK v).2 a ha
    have ha1 := polarSet_subset_unitCube hK ha
    have hsum : dotProduct a u - dotProduct a v ≤ (d : ℝ) * dist u v := by
      calc dotProduct a u - dotProduct a v
          = ∑ i : Fin d, a i * (u i - v i) := by
              simp [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
        _ ≤ ∑ _i : Fin d, dist u v := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : |u i - v i| ≤ dist u v := by
                rw [dist_eq_norm]
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
              have h2 : u i - v i ≤ dist u v := (le_abs_self _).trans h1
              calc a i * (u i - v i) ≤ a i * dist u v := mul_le_mul_of_nonneg_left h2 (ha1 i).1
                _ ≤ 1 * dist u v := mul_le_mul_of_nonneg_right (ha1 i).2 dist_nonneg
                _ = dist u v := one_mul _
        _ = (d : ℝ) * dist u v := by simp
    linarith
  rw [Real.dist_eq, abs_lt]
  have h1 := hdiff z y
  have h2 := hdiff y z
  rw [dist_comm] at h2
  have hmul : (d : ℝ) * dist z y < ε := by
    calc (d : ℝ) * dist z y ≤ ((d : ℝ) + 1) * dist z y := by gcongr; linarith
      _ < ((d : ℝ) + 1) * (ε / ((d : ℝ) + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma mem_iff_polarGauge_le_one {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {y : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i) :
    y ∈ K ↔ polarGauge K y ≤ 1 := by
  constructor
  · intro hyK
    obtain ⟨a, ha, hay⟩ := (polarGauge_attained hK y).1
    rw [← hay]; exact ha.2 y hyK
  · intro hle
    by_contra hyK
    obtain ⟨ℓ, u, hℓK, hℓy⟩ := geometric_hahn_banach_closed_point hK.1.1.1 hK.1.1.isClosed hyK
    let b : Fin d → ℝ := fun i => ℓ (Pi.single i (1 : ℝ))
    have hℓ_eq : ∀ z : Fin d → ℝ, ℓ z = dotProduct b z := fun z => by
      have hz : z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu_pos : 0 < u := by
      have := hℓK 0 (zero_mem_of_antiBlocking hK.1)
      simpa using this
    let bp : Fin d → ℝ := fun i => max (b i) 0
    let a : Fin d → ℝ := u⁻¹ • bp
    have ha_mem : a ∈ polarSet K := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hu_pos.le) (le_max_right _ _), fun z hz => ?_⟩
      let z' : Fin d → ℝ := fun i => if 0 ≤ b i then z i else 0
      have hz'K : z' ∈ K := hK.1.2.2 z hz z' fun i => by
        dsimp [z']; split_ifs
        · exact ⟨hK.1.2.1 z hz i, le_rfl⟩
        · exact ⟨le_rfl, hK.1.2.1 z hz i⟩
      have hdot : dotProduct bp z = dotProduct b z' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [bp, z']; split_ifs with h
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h)]; ring
      have hlt : dotProduct bp z < u := by
        rw [hdot, ← hℓ_eq z']; exact hℓK z' hz'K
      rw [smul_dotProduct, smul_eq_mul]
      exact (inv_mul_le_one₀ hu_pos).mpr hlt.le
    have hbp_y : dotProduct b y ≤ dotProduct bp y :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hy i)
    have hay : 1 < dotProduct a y := by
      rw [smul_dotProduct, smul_eq_mul]
      have h1 : u < dotProduct bp y := lt_of_lt_of_le (hℓ_eq y ▸ hℓy) hbp_y
      exact (one_lt_inv_mul₀ hu_pos).mpr h1
    linarith [(polarGauge_attained hK y).2 a ha_mem]

private lemma mem_interior_iff_polarGauge_lt_one {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) (y : Fin d → ℝ) :
    y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1 := by
  let U : Set (Fin d → ℝ) := {z | (∀ i, 0 < z i) ∧ polarGauge K z < 1}
  have hU_open : IsOpen U := by
    have heq : U = (⋂ i : Fin d, {z : Fin d → ℝ | 0 < z i}) ∩
        {z : Fin d → ℝ | polarGauge K z < 1} := by ext z; simp [U]
    rw [heq]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_polarGauge hK) continuous_const)
  have hU_sub : U ⊆ K := fun z hz =>
    (mem_iff_polarGauge_le_one hK fun i => (hz.1 i).le).mpr hz.2.le
  constructor
  · intro hy
    have hyK : y ∈ K := interior_subset hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hpos : ∀ i, 0 < y i := fun i => by
      by_contra hle
      have h0 : y i = 0 := le_antisymm (not_lt.mp hle) (hK.1.2.1 y hyK i)
      have hmem : y - (r / 2) • (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ K := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), Pi.norm_single, norm_one, mul_one]
        exact half_lt_self hr
      have hnn := hK.1.2.1 _ hmem i
      simp [h0] at hnn; linarith
    refine ⟨hpos, ?_⟩
    have hle1 : polarGauge K y ≤ 1 := (mem_iff_polarGauge_le_one hK fun i => (hpos i).le).mp hyK
    by_contra hnotlt
    have heq1 : polarGauge K y = 1 := le_antisymm hle1 (not_lt.mp hnotlt)
    obtain ⟨a, ha, hay⟩ := (polarGauge_attained hK y).1
    rw [heq1] at hay
    have hsum_pos : 0 < ∑ i : Fin d, a i := by
      by_contra hle0
      have h0 : ∑ i : Fin d, a i = 0 := le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun i _ => ha.1 i)
      have ha0 : ∀ i, a i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha.1 j).mp h0 i (Finset.mem_univ i)
      have : dotProduct a y = 0 := Finset.sum_eq_zero fun i _ => by rw [ha0 i, zero_mul]
      linarith
    let y' : Fin d → ℝ := y + (r / 2) • (fun _ => (1 : ℝ))
    have hy'K : y' ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
      have h1 : ‖(fun _ : Fin d => (1 : ℝ))‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; simp
      have : r / 2 * ‖(fun _ : Fin d => (1 : ℝ))‖ ≤ r / 2 * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hdot' : dotProduct a y' = 1 + (r / 2) * ∑ i : Fin d, a i := by
      simp only [y', dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, mul_comm _ (r / 2)]
      exact congrArg (· + (r / 2) * ∑ i : Fin d, a i) hay
    have hle' := ha.2 y' hy'K
    rw [hdot'] at hle'
    nlinarith
  · intro hy
    exact interior_maximal hU_sub hU_open hy

private lemma minABSignCover_attained {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) :
    ∃ F : Finset (Finset (Fin d)), F.card = minABSignCover K ∧
      ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x := by
  have hne : {n : ℕ | ∃ F : Finset (Finset (Fin d)), F.card ≤ n ∧
      ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x}.Nonempty := by
    refine ⟨(Finset.univ : Finset (Finset (Fin d))).card, Finset.univ, le_rfl, fun x _ => ?_⟩
    refine ⟨posSupport x, Finset.mem_univ _, subset_rfl, ?_⟩
    have hz : zeroOut x (posSupport x) = 0 := by
      ext i; simp only [zeroOut, posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
      split_ifs with h
      · rfl
      · exact le_antisymm (not_lt.mp h) (hK.1.2.1 x ‹_› i)
    rw [hz, polarGauge_zero hK]; norm_num
  obtain ⟨F, hFle, hFserv⟩ := Nat.sInf_mem hne
  exact ⟨F, le_antisymm hFle (Nat.sInf_le ⟨F, le_rfl, hFserv⟩), hFserv⟩

private lemma minABSignCover_le_of_serves {d : ℕ} {K : Set (Fin d → ℝ)}
    {F : Finset (Finset (Fin d))} (hF : ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x) :
    minABSignCover K ≤ F.card :=
  Nat.sInf_le ⟨F, le_rfl, hF⟩

private lemma illuminationNumber_eq_minABSignCover {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsNormalizedAntiBlocking K) :
    illuminationNumber K = minABSignCover K := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simp; omega
  have h0fr : (0 : Fin d → ℝ) ∈ frontier K := by
    rw [hK.1.1.frontier_eq_sdiff]
    refine ⟨zero_mem_of_antiBlocking hK.1, fun h0int => ?_⟩
    have hpos := ((mem_interior_iff_polarGauge_lt_one hK 0).mp h0int).1 ⟨0, hd⟩
    simp at hpos
  apply le_antisymm
  · obtain ⟨F, hFcard, hFserv⟩ := minABSignCover_attained hK
    rw [← hFcard]
    let vOf : ℝ → Finset (Fin d) → Fin d → ℝ := fun M T i => if i ∈ T then -M else 1
    have hvOf_ne : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset (Fin d), vOf M T ≠ 0 := by
      intro M hM T h0
      have := congr_fun h0 ⟨0, hd⟩
      dsimp [vOf] at this; split_ifs at this <;> linarith
    have hpt : ∀ x ∈ K, ∃ T ∈ F, ∃ M : ℝ, 1 ≤ M ∧ Illuminates K (vOf M T) x := by
      intro x hxK
      obtain ⟨T, hTF, hTsub, hTlt⟩ := hFserv x hxK
      let Ax : Set (Fin d → ℝ) := {a ∈ polarSet K | dotProduct a x = 1}
      have hAx_cl : IsClosed Ax :=
        (isCompact_polarSet hK).isClosed.inter (isClosed_eq
          (by unfold dotProduct; fun_prop : Continuous fun a : Fin d → ℝ => dotProduct a x)
          continuous_const)
      have hAx_comp : IsCompact Ax := (isCompact_polarSet hK).of_isClosed_subset hAx_cl fun _ h => h.1
      by_cases hAx_ne : Ax.Nonempty
      · have hsum_pos : ∀ a ∈ Ax, 0 < ∑ i ∈ T, a i := by
          intro a ha
          have hnn : 0 ≤ ∑ i ∈ T, a i := Finset.sum_nonneg fun i _ => ha.1.1 i
          refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
          have haT : ∀ i ∈ T, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha.1.1 i).mp h0
          have hdot : dotProduct a (zeroOut x T) = 1 := by
            rw [← ha.2]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [zeroOut]; split_ifs with hi
            · simp [haT i hi]
            · rfl
          linarith [(polarGauge_attained hK (zeroOut x T)).2 a ha.1]
        have hcontS : Continuous (fun a : Fin d → ℝ => ∑ i ∈ T, a i) := by fun_prop
        obtain ⟨a₀, ha₀, hmin⟩ := hAx_comp.exists_isMinOn hAx_ne hcontS.continuousOn
        let δ : ℝ := ∑ i ∈ T, a₀ i
        have hδ : 0 < δ := hsum_pos a₀ ha₀
        let M : ℝ := max 1 (((d : ℝ) + 1) / δ)
        have hM1 : 1 ≤ M := le_max_left _ _
        have hMδ : (d : ℝ) + 1 ≤ M * δ := by
          calc (d : ℝ) + 1 = (((d : ℝ) + 1) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
            _ ≤ M * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
        have hneg_Ax : ∀ a ∈ Ax, dotProduct a (vOf M T) < 0 := by
          intro a ha
          have ha1 := polarSet_subset_unitCube hK ha.1
          have hSge : δ ≤ ∑ i ∈ T, a i := hmin ha
          have hsplit : dotProduct a (vOf M T) =
              (∑ i ∈ Finset.univ \ T, a i) - M * (∑ i ∈ T, a i) := by
            have := (Finset.sum_sdiff (Finset.subset_univ T) (f := fun i => a i * vOf M T i)).symm
            change ∑ i : Fin d, a i * vOf M T i = _
            rw [this]
            have h1 : ∑ i ∈ Finset.univ \ T, a i * vOf M T i = ∑ i ∈ Finset.univ \ T, a i :=
              Finset.sum_congr rfl fun i hi => by simp [vOf, (Finset.mem_sdiff.mp hi).2]
            have h2 : ∑ i ∈ T, a i * vOf M T i = -(M * ∑ i ∈ T, a i) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i hi => by simp [vOf, hi]; ring
            rw [h1, h2]; ring
          have hoff : ∑ i ∈ Finset.univ \ T, a i ≤ (d : ℝ) := by
            calc ∑ i ∈ Finset.univ \ T, a i ≤ ∑ _i : Fin d, (1 : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ha1 i |>.1)
                    |>.trans (Finset.sum_le_sum fun i _ => (ha1 i).2)
              _ = (d : ℝ) := by simp
          rw [hsplit]
          have hprod : M * δ ≤ M * ∑ i ∈ T, a i := mul_le_mul_of_nonneg_left hSge (by linarith)
          linarith
        let Bx : Set (Fin d → ℝ) := {a ∈ polarSet K | 0 ≤ dotProduct a (vOf M T)}
        have hBx_cl : IsClosed Bx :=
          (isCompact_polarSet hK).isClosed.inter (isClosed_le continuous_const
            (by unfold dotProduct; fun_prop : Continuous fun a : Fin d → ℝ => dotProduct a (vOf M T)))
        have hBx_comp : IsCompact Bx := (isCompact_polarSet hK).of_isClosed_subset hBx_cl fun _ h => h.1
        have hμ : ∃ μ : ℝ, μ < 1 ∧ ∀ a ∈ Bx, dotProduct a x ≤ μ := by
          by_cases hBx_ne : Bx.Nonempty
          · obtain ⟨b₀, hb₀, hmax⟩ := hBx_comp.exists_isMaxOn hBx_ne
              (by unfold dotProduct; fun_prop : Continuous fun a : Fin d → ℝ => dotProduct a x).continuousOn
            have hb₀lt : dotProduct b₀ x < 1 := by
              have hle1 : dotProduct b₀ x ≤ 1 := hb₀.1.2 x hxK
              refine lt_of_le_of_ne hle1 fun heq => ?_
              have hneg := hneg_Ax b₀ ⟨hb₀.1, heq⟩
              linarith [hb₀.2]
            exact ⟨dotProduct b₀ x, hb₀lt, fun a ha => hmax ha⟩
          · exact ⟨0, zero_lt_one, fun a ha => absurd ⟨a, ha⟩ hBx_ne⟩
        obtain ⟨μ, hμlt, hμle⟩ := hμ
        have hcoord : ∀ i : Fin d, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < x i + t * vOf M T i := by
          intro i
          by_cases hi : i ∈ T
          · have hxi : 0 < x i := (Finset.mem_filter.mp (hTsub hi)).2
            have hMpos : 0 < M := by linarith
            filter_upwards [Ioo_mem_nhdsGT (div_pos hxi hMpos)] with t ht
            simp only [vOf, hi, ↓reduceIte]
            have hlt : t * M < x i := (lt_div_iff₀ hMpos).mp ht.2
            linarith
          · filter_upwards [self_mem_nhdsWithin] with t ht
            change 0 < t at ht
            simp only [vOf, hi, ↓reduceIte, mul_one]
            linarith [hK.1.2.1 x hxK i]
        have hgt_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            0 < t ∧ t * ((d : ℝ) + 1) < 1 - μ ∧ ∀ i : Fin d, 0 < x i + t * vOf M T i := by
          have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hμlt) hdpos),
            Filter.eventually_all.mpr hcoord] with t ht1 ht2 ht3
          exact ⟨ht1, (lt_div_iff₀ hdpos).mp ht2.2, ht3⟩
        obtain ⟨t, ht0, htμ, htc⟩ := hgt_t.exists
        refine ⟨T, hTF, M, hM1, hvOf_ne M hM1 T, t, ht0, ?_⟩
        rw [mem_interior_iff_polarGauge_lt_one hK]
        refine ⟨fun i => htc i, ?_⟩
        obtain ⟨a, ha, hadot⟩ := (polarGauge_attained hK (x + t • vOf M T)).1
        rw [← hadot, dotProduct_add, dotProduct_smul, smul_eq_mul]
        by_cases haBx : 0 ≤ dotProduct a (vOf M T)
        · have hax : dotProduct a x ≤ μ := hμle a ⟨ha, haBx⟩
          have hav : dotProduct a (vOf M T) ≤ (d : ℝ) := by
            have ha1 := polarSet_subset_unitCube hK ha
            calc dotProduct a (vOf M T) = ∑ i : Fin d, a i * vOf M T i := rfl
              _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                  dsimp [vOf]; split_ifs
                  · nlinarith [(ha1 i).1]
                  · simpa using (ha1 i).2
              _ = (d : ℝ) := by simp
          nlinarith
        · have hav : dotProduct a (vOf M T) < 0 := not_le.mp haBx
          have hax : dotProduct a x ≤ 1 := ha.2 x hxK
          nlinarith
      · have hgx : polarGauge K x < 1 := by
          have hle1 : polarGauge K x ≤ 1 :=
            (mem_iff_polarGauge_le_one hK fun i => hK.1.2.1 x hxK i).mp hxK
          refine lt_of_le_of_ne hle1 fun heq => ?_
          obtain ⟨a, ha, hay⟩ := (polarGauge_attained hK x).1
          exact hAx_ne ⟨a, ha, hay.trans heq⟩
        have hcoord : ∀ i : Fin d, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < x i + t * vOf 1 T i := by
          intro i
          by_cases hi : i ∈ T
          · have hxi : 0 < x i := (Finset.mem_filter.mp (hTsub hi)).2
            filter_upwards [Ioo_mem_nhdsGT hxi] with t ht
            simp only [vOf, hi, ↓reduceIte]; linarith [ht.2]
          · filter_upwards [self_mem_nhdsWithin] with t ht
            change 0 < t at ht
            simp only [vOf, hi, ↓reduceIte, mul_one]; linarith [hK.1.2.1 x hxK i]
        have hcont_t : Continuous (fun t : ℝ => polarGauge K (x + t • vOf 1 T)) :=
          (continuous_polarGauge hK).comp (continuous_const.add (continuous_id.smul continuous_const))
        have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), polarGauge K (x + t • vOf 1 T) < 1 := by
          have h0 : polarGauge K (x + (0 : ℝ) • vOf 1 T) < 1 := by simpa using hgx
          exact nhdsWithin_le_nhds ((isOpen_lt hcont_t continuous_const).mem_nhds h0)
        have hall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            0 < t ∧ polarGauge K (x + t • vOf 1 T) < 1 ∧ ∀ i : Fin d, 0 < x i + t * vOf 1 T i := by
          filter_upwards [self_mem_nhdsWithin, hlt_ev, Filter.eventually_all.mpr hcoord] with t h1 h2 h3
          exact ⟨h1, h2, h3⟩
        obtain ⟨t, ht0, htlt, htc⟩ := hall.exists
        refine ⟨T, hTF, 1, le_rfl, hvOf_ne 1 le_rfl T, t, ht0, ?_⟩
        rw [mem_interior_iff_polarGauge_lt_one hK]
        exact ⟨htc, htlt⟩
    have hmonoM : ∀ {T : Finset (Fin d)} {M M' : ℝ} {x : Fin d → ℝ},
        x ∈ K → 1 ≤ M → M ≤ M' → Illuminates K (vOf M T) x → Illuminates K (vOf M' T) x := by
      intro T M M' x hxK hM1 hMM' ⟨_, t, ht, hmem⟩
      have hint := (mem_interior_iff_polarGauge_lt_one hK _).mp hmem
      have hxT : ∀ i ∈ T, 0 < x i := fun i hi => by
        have := hint.1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vOf, hi, ↓reduceIte] at this
        nlinarith
      have hcoord : ∀ i : Fin d, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < x i + s * vOf M' T i := by
        intro i
        by_cases hi : i ∈ T
        · have hM'pos : 0 < M' := by linarith
          filter_upwards [Ioo_mem_nhdsGT (div_pos (hxT i hi) hM'pos)] with s hs
          simp only [vOf, hi, ↓reduceIte]
          have hlt : s * M' < x i := (lt_div_iff₀ hM'pos).mp hs.2
          linarith
        · filter_upwards [self_mem_nhdsWithin] with s hs
          change 0 < s at hs
          simp only [vOf, hi, ↓reduceIte, mul_one]; linarith [hK.1.2.1 x hxK i]
      have hall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          0 < s ∧ s ≤ t ∧ ∀ i : Fin d, 0 < x i + s * vOf M' T i := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht, Filter.eventually_all.mpr hcoord] with s h1 h2 h3
        exact ⟨h1, h2.2.le, h3⟩
      obtain ⟨s, hs0, hst, hsc⟩ := hall.exists
      refine ⟨hvOf_ne M' (hM1.trans hMM') T, s, hs0, ?_⟩
      rw [mem_interior_iff_polarGauge_lt_one hK]
      refine ⟨hsc, ?_⟩
      have hmono_int := Illuminates.mono hK.1.1.1 hxK ht hmem hs0 hst
      have hlt_s := ((mem_interior_iff_polarGauge_lt_one hK _).mp hmono_int).2
      have hle_pt : ∀ i : Fin d, (x + s • vOf M' T) i ≤ (x + s • vOf M T) i := fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vOf]
        split_ifs
        · nlinarith
        · rfl
      exact lt_of_le_of_lt (polarGauge_mono hK hle_pt) hlt_s
    choose Tx hTxF Mx hMx1 hMx_ill using fun x : K => hpt x.1 x.2
    have hcov : K ⊆ ⋃ x : K, {y : Fin d → ℝ | Illuminates K (vOf (Mx x) (Tx x)) y} := by
      intro y hy; exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hMx_ill ⟨y, hy⟩⟩
    obtain ⟨S, hScov⟩ := hK.1.1.2.1.elim_finite_subcover _
      (fun x : K => isOpen_illuminated_points K (vOf (Mx x) (Tx x))) hcov
    let Mstar : ℝ := S.fold max 1 Mx
    have hMstar_1 : 1 ≤ Mstar := by
      have : ∀ (s : Finset K), 1 ≤ s.fold max 1 Mx := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
      exact this S
    have hMstar_ge : ∀ x ∈ S, Mx x ≤ Mstar := by
      have : ∀ (s : Finset K), ∀ x ∈ s, Mx x ≤ s.fold max 1 Mx := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
        | @insert a s ha ih =>
          intro x hx; rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_max_left _ _
          · exact le_max_of_le_right (ih x hx')
      exact this S
    let D : Finset (Fin d → ℝ) := F.image (vOf Mstar)
    refine (minLights_le_of_illuminatesSet (U := D) ?_).trans Finset.card_image_le
    intro y hyfr
    have hyK : y ∈ K := hK.1.1.frontier_subset hyfr
    obtain ⟨x, hxS, hxy⟩ := Set.mem_iUnion₂.mp (hScov hyK)
    exact ⟨vOf Mstar (Tx x), Finset.mem_image_of_mem _ (hTxF x),
      hmonoM hyK (hMx1 x) (hMstar_ge x hxS) hxy⟩
  · obtain ⟨D, hDcard, hDill⟩ := exists_minLights_attained hdim hK.1.1 hK.1.1.frontier_subset
    change D.card = illuminationNumber K at hDcard
    rw [← hDcard]
    obtain ⟨v₀, hv₀D, hv₀ill⟩ := hDill 0 h0fr
    let signT : (Fin d → ℝ) → Finset (Fin d) := fun v => Finset.univ.filter fun i => v i < 0
    refine (minABSignCover_le_of_serves (F := D.image signT) ?_).trans Finset.card_image_le
    intro x hxK
    obtain ⟨v, hvD, hvill⟩ : ∃ v ∈ D, Illuminates K v x := by
      by_cases hxint : x ∈ interior K
      · exact ⟨v₀, hv₀D, illuminates_of_mem_interior hv₀ill.1 hxint⟩
      · exact hDill x (by rw [hK.1.1.frontier_eq_sdiff]; exact ⟨hxK, hxint⟩)
    refine ⟨signT v, Finset.mem_image_of_mem _ hvD, ?_, ?_⟩
    · intro i hi
      have hvi : v i < 0 := (Finset.mem_filter.mp hi).2
      rcases hvill with ⟨_, ε, hε, hmem⟩
      have hpos := ((mem_interior_iff_polarGauge_lt_one hK _).mp hmem).1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by nlinarith⟩
    · have hle1 : polarGauge K (zeroOut x (signT v)) ≤ 1 := by
        refine (polarGauge_mono hK fun i => ?_).trans
          ((mem_iff_polarGauge_le_one hK fun i => hK.1.2.1 x hxK i).mp hxK)
        dsimp [zeroOut]; split_ifs
        · exact hK.1.2.1 x hxK i
        · exact le_rfl
      refine lt_of_le_of_ne hle1 fun heq1 => ?_
      obtain ⟨a, ha, haz⟩ := (polarGauge_attained hK (zeroOut x (signT v))).1
      rw [heq1] at haz
      have hax : dotProduct a x ≤ 1 := ha.2 x hxK
      have hTsub : signT v ⊆ posSupport x := fun i hi => by
        have hvi : v i < 0 := (Finset.mem_filter.mp hi).2
        rcases hvill with ⟨_, ε, hε, hmem⟩
        have hpos := ((mem_interior_iff_polarGauge_lt_one hK _).mp hmem).1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by nlinarith⟩
      have hsum_zero : ∑ i ∈ signT v, a i * x i = 0 := by
        have hsplit : dotProduct a x = dotProduct a (zeroOut x (signT v)) + ∑ i ∈ signT v, a i * x i := by
          have h1 := (Finset.sum_sdiff (Finset.subset_univ (signT v)) (f := fun i => a i * x i)).symm
          have h2 : dotProduct a (zeroOut x (signT v)) = ∑ i ∈ Finset.univ \ signT v, a i * x i := by
            change ∑ i : Fin d, a i * zeroOut x (signT v) i = _
            rw [← Finset.sum_sdiff (Finset.subset_univ (signT v))]
            have h0 : ∑ i ∈ signT v, a i * zeroOut x (signT v) i = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [zeroOut, hi]
            rw [h0, add_zero]
            exact Finset.sum_congr rfl fun i hi => by simp [zeroOut, (Finset.mem_sdiff.mp hi).2]
          change ∑ i : Fin d, a i * x i = _
          rw [h1, h2]
        have hnn : 0 ≤ ∑ i ∈ signT v, a i * x i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (ha.1 i) (hK.1.2.1 x hxK i)
        linarith
      have haT0 : ∀ i ∈ signT v, a i = 0 := fun i hi => by
        have hprod0 : a i * x i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (ha.1 j) (hK.1.2.1 x hxK j)).mp hsum_zero i hi
        have hxi : 0 < x i := (Finset.mem_filter.mp (hTsub hi)).2
        exact (mul_eq_zero.mp hprod0).resolve_right hxi.ne'
      have hav_nn : 0 ≤ dotProduct a v := by
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hi : i ∈ signT v
        · rw [haT0 i hi, zero_mul]
        · have hvi : 0 ≤ v i := not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact mul_nonneg (ha.1 i) hvi
      have hax_eq : dotProduct a x = 1 := by
        have hle := polarGauge_mono hK (y := zeroOut x (signT v)) (z := x)
        have h1 : 1 ≤ dotProduct a x := by
          rw [← haz]
          exact Finset.sum_le_sum fun i _ => by
            dsimp [zeroOut]; split_ifs
            · rw [mul_zero]; exact mul_nonneg (ha.1 i) (hK.1.2.1 x hxK i)
            · exact le_rfl
        linarith
      rcases hvill with ⟨_, ε, hε, hmem⟩
      have hlt1 := ((mem_interior_iff_polarGauge_lt_one hK _).mp hmem).2
      have hge1 : 1 ≤ dotProduct a (x + ε • v) := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hax_eq]
        nlinarith
      linarith [(polarGauge_attained hK (x + ε • v)).2 a ha]

private lemma card_presentCorners_le_minABSignCover {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) :
    (presentCorners K).card ≤ minABSignCover K := by
  obtain ⟨F, hFcard, hFserv⟩ := minABSignCover_attained hK
  rw [← hFcard]
  refine Finset.card_le_card fun S hS => ?_
  have hSK : indicatorVec S ∈ K := (Finset.mem_filter.mp hS).2
  obtain ⟨T, hTF, hTsub, hTlt⟩ := hFserv (indicatorVec S) hSK
  rw [posSupport_indicatorVec] at hTsub
  have hTS : T = S := by
    apply Finset.Subset.antisymm hTsub
    intro i hiS
    by_contra hiT
    have h1 : dotProduct (Pi.single i (1 : ℝ)) (zeroOut (indicatorVec S) T) = 1 := by
      rw [dotProduct_single_one]; simp [zeroOut, indicatorVec, hiS, hiT]
    have hge := (polarGauge_attained hK (zeroOut (indicatorVec S) T)).2 _ (single_mem_polarSet hK i)
    linarith
  exact hTS ▸ hTF

/-- Convenient sufficient test for `(3)`: if `J = {i : x_i = 1}` and `R ⊆ S(x) \ J` is present,
then `T = S(x) \ R` serves `x`. -/
private lemma abSignServes_of_present_sdiff {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {x : Fin d → ℝ} (hxK : x ∈ K)
    {R : Finset (Fin d)} (hRsub : R ⊆ posSupport x)
    (hRlt : ∀ i ∈ R, x i < 1) (hRC : R ∈ presentCorners K) :
    abSignServes K (posSupport x \ R) x := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  by_cases hRne : R.Nonempty
  · let lam : ℝ := R.sup' hRne x
    have hlam_nn : 0 ≤ lam := by
      obtain ⟨i₀, hi₀⟩ := hRne
      exact (hK.1.2.1 x hxK i₀).trans (Finset.le_sup' x hi₀)
    have hlam_lt : lam < 1 := (Finset.sup'_lt_iff hRne).mpr fun i hi => hRlt i hi
    have hle : ∀ i : Fin d, zeroOut x (posSupport x \ R) i ≤ (lam • indicatorVec R) i := by
      intro i
      simp only [zeroOut, Pi.smul_apply, smul_eq_mul, indicatorVec, Finset.mem_sdiff]
      by_cases hiR : i ∈ R
      · have hiS : i ∈ posSupport x := hRsub hiR
        simp only [hiS, hiR, not_true_eq_false, and_false, ↓reduceIte, mul_one]
        exact Finset.le_sup' x hiR
      · by_cases hiS : i ∈ posSupport x
        · simp [hiS, hiR]
        · have hx0 : x i = 0 := by
            have hnot : ¬ 0 < x i := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            exact le_antisymm (not_lt.mp hnot) (hK.1.2.1 x hxK i)
          simp [hiS, hiR, hx0]
    have h1 : polarGauge K (indicatorVec R) ≤ 1 :=
      (mem_iff_polarGauge_le_one hK fun i => by dsimp [indicatorVec]; split_ifs <;> norm_num).mp
        (Finset.mem_filter.mp hRC).2
    calc polarGauge K (zeroOut x (posSupport x \ R))
        ≤ polarGauge K (lam • indicatorVec R) := polarGauge_mono hK hle
      _ = lam * polarGauge K (indicatorVec R) := polarGauge_smul hK hlam_nn _
      _ ≤ lam * 1 := mul_le_mul_of_nonneg_left h1 hlam_nn
      _ < 1 := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hRne, Finset.sdiff_empty]
    have hz : zeroOut x (posSupport x) = 0 := by
      ext i; simp only [zeroOut, posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
      split_ifs with h
      · rfl
      · exact le_antisymm (not_lt.mp h) (hK.1.2.1 x hxK i)
    rw [hz, polarGauge_zero hK]; norm_num

private lemma onesSet_mem_presentCorners {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {x : Fin d → ℝ} (hxK : x ∈ K) :
    (Finset.univ.filter fun i : Fin d => x i = 1) ∈ presentCorners K := by
  simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and]
  refine hK.1.2.2 x hxK (indicatorVec _) fun i => ?_
  dsimp [indicatorVec]; split_ifs with h
  · have hi : x i = 1 := (Finset.mem_filter.mp h).2
    rw [hi]; exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, hK.1.2.1 x hxK i⟩

private lemma exists_minMissing_subset {d : ℕ} {K : Set (Fin d → ℝ)}
    {S : Finset (Fin d)} (hS : S ∉ presentCorners K) :
    ∃ A ∈ minMissingCorners K, A ⊆ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hall : ∀ B ⊂ S, B ∈ presentCorners K
    · exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, hall⟩, subset_rfl⟩
    · push Not at hall
      obtain ⟨B, hBS, hBnot⟩ := hall
      have hcard : B.card < n := hn ▸ Finset.card_lt_card hBS
      obtain ⟨A, hA, hAB⟩ := ih B.card hcard hBnot rfl
      exact ⟨A, hA, hAB.trans hBS.subset⟩

private lemma card_supersets {d : ℕ} (A : Finset (Fin d)) :
    (Finset.univ.filter fun T : Finset (Fin d) => A ⊆ T).card = 2 ^ (d - A.card) := by
  let e : {T : Finset (Fin d) // A ⊆ T} ≃ Finset {i : Fin d // i ∉ A} :=
    { toFun := fun T => (T.1 \ A).subtype fun i => i ∉ A
      invFun := fun U => ⟨A ∪ U.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.subset_union_left⟩
      left_inv := fun T => by
        ext i; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_subtype, Finset.mem_sdiff]
        constructor
        · rintro (hiA | ⟨⟨j, _⟩, ⟨hjT, _⟩, rfl⟩)
          · exact T.2 hiA
          · exact hjT
        · intro hiT
          by_cases hiA : i ∈ A
          · exact Or.inl hiA
          · exact Or.inr ⟨⟨i, hiA⟩, ⟨hiT, hiA⟩, rfl⟩
      right_inv := fun U => by
        ext ⟨i, hiA⟩
        simp only [Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1 | ⟨⟨j, hj⟩, hjU, heq⟩, _⟩
          · exact absurd h1 hiA
          · have : (⟨j, hj⟩ : {x : Fin d // x ∉ A}) = ⟨i, hiA⟩ := Subtype.ext heq
            exact this ▸ hjU
        · intro hiU
          exact ⟨Or.inr ⟨⟨i, hiA⟩, hiU, rfl⟩, hiA⟩ }
  have h1 : (Finset.univ.filter fun T : Finset (Fin d) => A ⊆ T).card =
      Fintype.card {T : Finset (Fin d) // A ⊆ T} := by rw [Fintype.card_subtype]
  have h2 : Fintype.card {i : Fin d // i ∉ A} = d - A.card := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun i : Fin d => i ∉ A) = Finset.univ \ A := by
      ext i; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [h1, Fintype.card_congr e, Fintype.card_finset, h2]

private lemma card_not_supersets {d : ℕ} (A : Finset (Fin d)) :
    (Finset.univ.filter fun T : Finset (Fin d) => ¬ A ⊆ T).card = 2 ^ d - 2 ^ (d - A.card) := by
  let S1 := Finset.univ.filter fun T : Finset (Fin d) => A ⊆ T
  let S2 := Finset.univ.filter fun T : Finset (Fin d) => ¬ A ⊆ T
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro T h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hun : S1 ∪ S2 = Finset.univ := by ext T; simp [S1, S2, em]
  have hadd : S1.card + S2.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hS1 : S1.card = 2 ^ (d - A.card) := card_supersets A
  change S2.card = 2 ^ d - 2 ^ (d - A.card)
  omega

private lemma two_set_omission {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K) {A B : Finset (Fin d)}
    (hA : A ∈ minMissingCorners K) (hB : B ∈ minMissingCorners K)
    (hcross : ∀ i ∈ A \ B, ∀ j ∈ B \ A, ({i, j} : Finset (Fin d)) ∈ presentCorners K) :
    illuminationNumber K ≤
      (Finset.univ.filter fun T : Finset (Fin d) => ¬ A ⊆ T ∧ ¬ B ⊆ T).card := by
  rw [illuminationNumber_eq_minABSignCover hd hK]
  refine minABSignCover_le_of_serves fun x hxK => ?_
  let S := posSupport x
  let J := Finset.univ.filter fun i : Fin d => x i = 1
  have hJC : J ∈ presentCorners K := onesSet_mem_presentCorners hK hxK
  have hAnotC : A ∉ presentCorners K := (Finset.mem_filter.mp hA).2.1
  have hBnotC : B ∉ presentCorners K := (Finset.mem_filter.mp hB).2.1
  by_cases hAS : A ⊆ S
  · by_cases hBS : B ⊆ S
    · by_cases hABJ : ((A ∩ B) \ J).Nonempty
      · obtain ⟨i, hi⟩ := hABJ
        have hiA : i ∈ A := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).1
        have hiB : i ∈ B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
        have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
        have hxlt : x i < 1 := lt_of_le_of_ne (subset_unitCube_of_normAB hK hxK i).2
          fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        refine ⟨S \ {i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp (h hiA)).2 (Finset.mem_singleton_self i),
          fun h => (Finset.mem_sdiff.mp (h hiB)).2 (Finset.mem_singleton_self i)⟩, ?_⟩
        exact abSignServes_of_present_sdiff hK hxK (Finset.singleton_subset_iff.mpr (hAS hiA))
          (fun j hj => Finset.mem_singleton.mp hj ▸ hxlt) (singleton_mem_presentCorners hK i)
      · have hABsubJ : A ∩ B ⊆ J := fun i hi => by
          by_contra hiJ; exact hABJ ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiJ⟩⟩
        have hAJ : ∃ i ∈ A, i ∉ J := by
          by_contra hall; push Not at hall
          exact hAnotC (presentCorners_downward hK hJC hall)
        have hBJ : ∃ j ∈ B, j ∉ J := by
          by_contra hall; push Not at hall
          exact hBnotC (presentCorners_downward hK hJC hall)
        obtain ⟨i, hiA, hiJ⟩ := hAJ
        obtain ⟨j, hjB, hjJ⟩ := hBJ
        have hiB : i ∉ B := fun hiB => hiJ (hABsubJ (Finset.mem_inter.mpr ⟨hiA, hiB⟩))
        have hjA : j ∉ A := fun hjA => hjJ (hABsubJ (Finset.mem_inter.mpr ⟨hjA, hjB⟩))
        have hpairC : ({i, j} : Finset (Fin d)) ∈ presentCorners K :=
          hcross i (Finset.mem_sdiff.mpr ⟨hiA, hiB⟩) j (Finset.mem_sdiff.mpr ⟨hjB, hjA⟩)
        refine ⟨S \ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_sdiff.mp (h hiA)).2 (Finset.mem_insert_self i _),
          fun h => (Finset.mem_sdiff.mp (h hjB)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩, ?_⟩
        refine abSignServes_of_present_sdiff hK hxK ?_ ?_ hpairC
        · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hAS hiA
          · exact hBS (Finset.mem_singleton.mp ht' ▸ hjB)
        · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact lt_of_le_of_ne (subset_unitCube_of_normAB hK hxK t).2
              fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩)
          · rw [Finset.mem_singleton.mp ht']
            exact lt_of_le_of_ne (subset_unitCube_of_normAB hK hxK j).2
              fun h1 => hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
    · have hAJ : ∃ i ∈ A, i ∉ J := by
        by_contra hall; push Not at hall
        exact hAnotC (presentCorners_downward hK hJC hall)
      obtain ⟨i, hiA, hiJ⟩ := hAJ
      have hxlt : x i < 1 := lt_of_le_of_ne (subset_unitCube_of_normAB hK hxK i).2
        fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      refine ⟨S \ {i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_sdiff.mp (h hiA)).2 (Finset.mem_singleton_self i),
        fun h => hBS (h.trans Finset.sdiff_subset)⟩, ?_⟩
      exact abSignServes_of_present_sdiff hK hxK (Finset.singleton_subset_iff.mpr (hAS hiA))
        (fun j hj => Finset.mem_singleton.mp hj ▸ hxlt) (singleton_mem_presentCorners hK i)
  · by_cases hBS : B ⊆ S
    · have hBJ : ∃ j ∈ B, j ∉ J := by
        by_contra hall; push Not at hall
        exact hBnotC (presentCorners_downward hK hJC hall)
      obtain ⟨j, hjB, hjJ⟩ := hBJ
      have hxlt : x j < 1 := lt_of_le_of_ne (subset_unitCube_of_normAB hK hxK j).2
        fun h1 => hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
      refine ⟨S \ {j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hAS (h.trans Finset.sdiff_subset),
        fun h => (Finset.mem_sdiff.mp (h hjB)).2 (Finset.mem_singleton_self j)⟩, ?_⟩
      exact abSignServes_of_present_sdiff hK hxK (Finset.singleton_subset_iff.mpr (hBS hjB))
        (fun t ht => Finset.mem_singleton.mp ht ▸ hxlt) (singleton_mem_presentCorners hK j)
    · refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS, hBS⟩, ?_⟩
      simpa using abSignServes_of_present_sdiff hK hxK (Finset.empty_subset _) (by simp)
        (empty_mem_presentCorners hK)

private lemma two_pairs_bound {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsNormalizedAntiBlocking K)
    (hpairs : 2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card) :
    8 * illuminationNumber K ≤ 5 * 2 ^ d := by
  let Pset := (minMissingCorners K).filter fun A => A.card = 2
  have hPset : 1 < Pset.card := lt_of_lt_of_le (by norm_num) hpairs
  obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp hPset
  have hP₁H : P₁ ∈ minMissingCorners K := (Finset.mem_filter.mp hP₁).1
  have hP₂H : P₂ ∈ minMissingCorners K := (Finset.mem_filter.mp hP₂).1
  have hP₁c : P₁.card = 2 := (Finset.mem_filter.mp hP₁).2
  have hP₂c : P₂.card = 2 := (Finset.mem_filter.mp hP₂).2
  have hadj_case : ∀ (a b c : Fin d), a ≠ b → b ≠ c → c ≠ a →
      ({a, b} : Finset (Fin d)) ∈ minMissingCorners K →
      ({a, c} : Finset (Fin d)) ∈ minMissingCorners K →
      8 * illuminationNumber K ≤ 5 * 2 ^ d := by
    intro a b c hab hbc hca hAB hAC
    have hd3 : 3 ≤ d := by
      have hcard : ({a, b, c} : Finset (Fin d)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hca.symm]
      calc 3 = ({a, b, c} : Finset (Fin d)).card := hcard.symm
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
        _ = d := by simp
    by_cases hBC : ({b, c} : Finset (Fin d)) ∈ presentCorners K
    · have hcross : ∀ i ∈ ({a, b} : Finset (Fin d)) \ {a, c},
          ∀ j ∈ ({a, c} : Finset (Fin d)) \ {a, b}, ({i, j} : Finset (Fin d)) ∈ presentCorners K := by
        intro i hi j hj
        have hi' : i = b := by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact absurd (Finset.mem_insert_self _ _) h2
          · exact Finset.mem_singleton.mp h1'
        have hj' : j = c := by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact absurd (Finset.mem_insert_self _ _) h2
          · exact Finset.mem_singleton.mp h1'
        subst hi'; subst hj'; exact hBC
      have hle := two_set_omission hd hK hAB hAC hcross
      let S1 := Finset.univ.filter fun T : Finset (Fin d) => ({a, b} : Finset (Fin d)) ⊆ T
      let S2 := Finset.univ.filter fun T : Finset (Fin d) => ({a, c} : Finset (Fin d)) ⊆ T
      let S3 := Finset.univ.filter fun T : Finset (Fin d) => ({a, b, c} : Finset (Fin d)) ⊆ T
      have hS12 : S1 ∩ S2 = S3 := by
        ext T; simp only [S1, S2, S3, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1 (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp hx' with rfl | hx''
            · exact h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · exact h2 (Finset.mem_insert_of_mem hx'')
        · intro h3
          refine ⟨fun x hx => h3 ?_, fun x hx => h3 ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hcomp : (Finset.univ.filter fun T : Finset (Fin d) =>
          ¬ ({a, b} : Finset (Fin d)) ⊆ T ∧ ¬ ({a, c} : Finset (Fin d)) ⊆ T) =
          Finset.univ \ (S1 ∪ S2) := by
        ext T; simp [S1, S2]
      have hcard_un : (S1 ∪ S2).card = 3 * 2 ^ (d - 3) := by
        have h := Finset.card_union_add_card_inter S1 S2
        rw [hS12] at h
        have hc1 : S1.card = 2 ^ (d - 2) := by simpa [S1, Finset.card_pair hab] using card_supersets ({a, b} : Finset (Fin d))
        have hc2 : S2.card = 2 ^ (d - 2) := by simpa [S2, Finset.card_pair hca.symm] using card_supersets ({a, c} : Finset (Fin d))
        have h3card : ({a, b, c} : Finset (Fin d)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hca.symm]
        have hc3 : S3.card = 2 ^ (d - 3) := by simpa [S3, h3card] using card_supersets ({a, b, c} : Finset (Fin d))
        have hpow : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
          rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]; ring
        omega
      have hFcard : (Finset.univ \ (S1 ∪ S2)).card = 5 * 2 ^ (d - 3) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin, hcard_un]
        have hpow : 2 ^ d = 8 * 2 ^ (d - 3) := by
          conv_lhs => rw [show d = (d - 3) + 3 by omega, pow_add]
          ring
        omega
      rw [hcomp, hFcard] at hle
      have hpow : 2 ^ d = 8 * 2 ^ (d - 3) := by
        conv_lhs => rw [show d = (d - 3) + 3 by omega, pow_add]
        ring
      omega
    · -- Missing triangle `{a, b}, {a, c}, {b, c}` all missing
      rw [illuminationNumber_eq_minABSignCover hd hK]
      let tri : Finset (Fin d) := {a, b, c}
      let F : Finset (Finset (Fin d)) := Finset.univ.filter fun T => (T ∩ tri).card ≠ 2
      have hFserv : ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x := by
        intro x hxK
        let S := posSupport x
        let J := Finset.univ.filter fun i : Fin d => x i = 1
        have hJC : J ∈ presentCorners K := onesSet_mem_presentCorners hK hxK
        by_cases h2 : (S ∩ tri).card = 2
        · have hnotC : S ∩ tri ∉ presentCorners K := by
            obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp h2
            have hu : u ∈ tri := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self u _)).2
            have hv : v ∈ tri := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
            rw [heq]
            have hABnot : ({a, b} : Finset (Fin d)) ∉ presentCorners K := (Finset.mem_filter.mp hAB).2.1
            have hACnot : ({a, c} : Finset (Fin d)) ∉ presentCorners K := (Finset.mem_filter.mp hAC).2.1
            simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact hABnot
            · exact hACnot
            · simpa [Finset.pair_comm] using hABnot
            · exact absurd rfl huv
            · exact hBC
            · simpa [Finset.pair_comm] using hACnot
            · simpa [Finset.pair_comm] using hBC
            · exact absurd rfl huv
          have hex : ∃ i ∈ S ∩ tri, i ∉ J := by
            by_contra hall; push Not at hall
            exact hnotC (presentCorners_downward hK hJC hall)
          obtain ⟨i, hi, hiJ⟩ := hex
          have hiS : i ∈ S := (Finset.mem_inter.mp hi).1
          have hitri : i ∈ tri := (Finset.mem_inter.mp hi).2
          have hxlt : x i < 1 := lt_of_le_of_ne (subset_unitCube_of_normAB hK hxK i).2
            fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have hcard1 : ((S \ {i}) ∩ tri).card = 1 := by
            have heq : (S \ {i}) ∩ tri = (S ∩ tri).erase i := by
              ext j; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
              tauto
            rw [heq, Finset.card_erase_of_mem hi, h2]
          refine ⟨S \ {i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          exact abSignServes_of_present_sdiff hK hxK (Finset.singleton_subset_iff.mpr hiS)
            (fun j hj => Finset.mem_singleton.mp hj ▸ hxlt) (singleton_mem_presentCorners hK i)
        · refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
          simpa using abSignServes_of_present_sdiff hK hxK (Finset.empty_subset _) (by simp)
            (empty_mem_presentCorners hK)
      have hle := minABSignCover_le_of_serves hFserv
      have hcard_eq2 : (Finset.univ.filter fun T : Finset (Fin d) => (T ∩ tri).card = 2).card =
          3 * 2 ^ (d - 3) := by
        let G1 := Finset.univ.filter fun T : Finset (Fin d) => T ∩ tri = {a, b}
        let G2 := Finset.univ.filter fun T : Finset (Fin d) => T ∩ tri = {a, c}
        let G3 := Finset.univ.filter fun T : Finset (Fin d) => T ∩ tri = {b, c}
        have hpart : (Finset.univ.filter fun T : Finset (Fin d) => (T ∩ tri).card = 2) =
            G1 ∪ G2 ∪ G3 := by
          ext T
          simp only [G1, G2, G3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hc2
            obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hc2
            have hu : u ∈ tri := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self u _)).2
            have hv : v ∈ tri := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
            rw [heq]
            simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · left; left; rfl
            · left; right; rfl
            · left; left; exact Finset.pair_comm _ _
            · exact absurd rfl huv
            · right; rfl
            · left; right; exact Finset.pair_comm _ _
            · right; exact Finset.pair_comm _ _
            · exact absurd rfl huv
          · rintro ((h | h) | h) <;> rw [h]
            · exact Finset.card_pair hab
            · exact Finset.card_pair hca.symm
            · exact Finset.card_pair hbc
        have hd12 : Disjoint G1 G2 := by
          rw [Finset.disjoint_left]; intro T h1 h2
          have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
          have : b ∈ ({a, c} : Finset (Fin d)) := h2' ▸ h1' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simp [hab.symm, hbc] at this
        have hd123 : Disjoint (G1 ∪ G2) G3 := by
          rw [Finset.disjoint_left]; intro T h12 h3
          have h3' := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have h1' := (Finset.mem_filter.mp h1).2
            have : a ∈ ({b, c} : Finset (Fin d)) := h3' ▸ h1' ▸ Finset.mem_insert_self a _
            simp [hab, hca.symm] at this
          · have h2' := (Finset.mem_filter.mp h2).2
            have : a ∈ ({b, c} : Finset (Fin d)) := h3' ▸ h2' ▸ Finset.mem_insert_self a _
            simp [hab, hca.symm] at this
        have hGcard : ∀ P : Finset (Fin d), P ⊆ tri →
            (Finset.univ.filter fun T : Finset (Fin d) => T ∩ tri = P).card = 2 ^ (d - 3) := by
          intro P hP
          let e : {T : Finset (Fin d) // T ∩ tri = P} ≃ Finset {i : Fin d // i ∉ tri} :=
            { toFun := fun T => (T.1 \ tri).subtype fun i => i ∉ tri
              invFun := fun U => ⟨P ∪ U.map ⟨Subtype.val, Subtype.val_injective⟩, by
                ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨hiP | ⟨⟨j, hj⟩, _, rfl⟩, hit⟩
                  · exact hiP
                  · exact absurd hit hj
                · intro hiP; exact ⟨Or.inl hiP, hP hiP⟩⟩
              left_inv := fun T => by
                ext i; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
                  Finset.mem_subtype, Finset.mem_sdiff]
                constructor
                · rintro (hiP | ⟨⟨j, _⟩, ⟨hjT, _⟩, rfl⟩)
                  · exact (Finset.mem_inter.mp (T.2.symm ▸ hiP)).1
                  · exact hjT
                · intro hiT
                  by_cases hit : i ∈ tri
                  · exact Or.inl (T.2 ▸ Finset.mem_inter.mpr ⟨hiT, hit⟩)
                  · exact Or.inr ⟨⟨i, hit⟩, ⟨hiT, hit⟩, rfl⟩
              right_inv := fun U => by
                ext ⟨i, hit⟩
                simp only [Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨hiP | ⟨⟨j, hj⟩, hjU, heq⟩, _⟩
                  · exact absurd (hP hiP) hit
                  · have : (⟨j, hj⟩ : {x : Fin d // x ∉ tri}) = ⟨i, hit⟩ := Subtype.ext heq
                    exact this ▸ hjU
                · intro hiU; exact ⟨Or.inr ⟨⟨i, hit⟩, hiU, rfl⟩, hit⟩ }
          have h1 : (Finset.univ.filter fun T : Finset (Fin d) => T ∩ tri = P).card =
              Fintype.card {T : Finset (Fin d) // T ∩ tri = P} := by rw [Fintype.card_subtype]
          have htricard : tri.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hca.symm]
          have h2 : Fintype.card {i : Fin d // i ∉ tri} = d - 3 := by
            rw [Fintype.card_subtype]
            have heq : (Finset.univ.filter fun i : Fin d => i ∉ tri) = Finset.univ \ tri := by ext i; simp
            rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htricard]
          rw [h1, Fintype.card_congr e, Fintype.card_finset, h2]
        rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
          hGcard {a, b} (by intro x hx; simp [tri] at hx ⊢; tauto),
          hGcard {a, c} (by intro x hx; simp [tri] at hx ⊢; tauto),
          hGcard {b, c} (by intro x hx; simp [tri] at hx ⊢; tauto)]
        ring
      have hFcard : F.card = 5 * 2 ^ (d - 3) := by
        let Fcomp := Finset.univ.filter fun T : Finset (Fin d) => (T ∩ tri).card = 2
        have hdisj : Disjoint F Fcomp := by
          rw [Finset.disjoint_left]; intro T h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : F ∪ Fcomp = Finset.univ := by
          ext T; simp only [F, Fcomp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          tauto
        have hadd : F.card + Fcomp.card = 2 ^ d := by
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin]
        have hpow : 2 ^ d = 8 * 2 ^ (d - 3) := by
          conv_lhs => rw [show d = (d - 3) + 3 by omega, pow_add]
          ring
        change Fcomp.card = 3 * 2 ^ (d - 3) at hcard_eq2
        omega
      have hpow : 2 ^ d = 8 * 2 ^ (d - 3) := by
        conv_lhs => rw [show d = (d - 3) + 3 by omega, pow_add]
        ring
      omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP₁c
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP₂c
  by_cases hau : a = u
  · subst hau
    have hbv : b ≠ v := fun h => hne (by rw [h])
    exact hadj_case a b v hab hbv huv.symm hP₁H hP₂H
  · by_cases hav : a = v
    · subst hav
      have hbu : b ≠ u := fun h => hne (by rw [h, Finset.pair_comm])
      exact hadj_case a b u hab hbu huv (hP₁H) (by simpa [Finset.pair_comm] using hP₂H)
    · by_cases hbu : b = u
      · subst hbu
        exact hadj_case b a v hab.symm hav huv.symm (by simpa [Finset.pair_comm] using hP₁H) hP₂H
      · by_cases hbv : b = v
        · subst hbv
          exact hadj_case b a u hab.symm hau huv (by simpa [Finset.pair_comm] using hP₁H)
            (by simpa [Finset.pair_comm] using hP₂H)
        · -- Disjoint pairs `{a, b}` and `{u, v}`
          by_cases hcross : ∀ i ∈ ({a, b} : Finset (Fin d)) \ {u, v},
              ∀ j ∈ ({u, v} : Finset (Fin d)) \ {a, b},
                ({i, j} : Finset (Fin d)) ∈ presentCorners K
          · have hle := two_set_omission hd hK hP₁H hP₂H hcross
            have hd4 : 4 ≤ d := by
              have h4 : ({a, b, u, v} : Finset (Fin d)).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huv]
                · simp [hbu, hbv]
                · simp [hab, hau, hav]
              calc 4 = ({a, b, u, v} : Finset (Fin d)).card := h4.symm
                _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
                _ = d := by simp
            let S1 := Finset.univ.filter fun T : Finset (Fin d) => ({a, b} : Finset (Fin d)) ⊆ T
            let S2 := Finset.univ.filter fun T : Finset (Fin d) => ({u, v} : Finset (Fin d)) ⊆ T
            let S4 := Finset.univ.filter fun T : Finset (Fin d) => ({a, b, u, v} : Finset (Fin d)) ⊆ T
            have hS12 : S1 ∩ S2 = S4 := by
              ext T; simp only [S1, S2, S4, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩ x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl
                · exact h1 (Finset.mem_insert_self _ _)
                · exact h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                · exact h2 (Finset.mem_insert_self _ _)
                · exact h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · intro h4
                exact ⟨fun x hx => h4 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto),
                  fun x hx => h4 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)⟩
            have hcomp : (Finset.univ.filter fun T : Finset (Fin d) =>
                ¬ ({a, b} : Finset (Fin d)) ⊆ T ∧ ¬ ({u, v} : Finset (Fin d)) ⊆ T) =
                Finset.univ \ (S1 ∪ S2) := by ext T; simp [S1, S2]
            have hcard_un : (S1 ∪ S2).card = 7 * 2 ^ (d - 4) := by
              have h := Finset.card_union_add_card_inter S1 S2
              rw [hS12] at h
              have hc1 : S1.card = 2 ^ (d - 2) := by simpa [S1, Finset.card_pair hab] using card_supersets ({a, b} : Finset (Fin d))
              have hc2 : S2.card = 2 ^ (d - 2) := by simpa [S2, Finset.card_pair huv] using card_supersets ({u, v} : Finset (Fin d))
              have h4c : ({a, b, u, v} : Finset (Fin d)).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huv]
                · simp [hbu, hbv]
                · simp [hab, hau, hav]
              have hc4 : S4.card = 2 ^ (d - 4) := by simpa [S4, h4c] using card_supersets ({a, b, u, v} : Finset (Fin d))
              have hpow : 2 ^ (d - 2) = 4 * 2 ^ (d - 4) := by
                conv_lhs => rw [show d - 2 = (d - 4) + 2 by omega, pow_add]
                ring
              omega
            have hFcard : (Finset.univ \ (S1 ∪ S2)).card = 9 * 2 ^ (d - 4) := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_finset,
                Fintype.card_fin, hcard_un]
              have hpow : 2 ^ d = 16 * 2 ^ (d - 4) := by
                conv_lhs => rw [show d = (d - 4) + 4 by omega, pow_add]
                ring
              omega
            rw [hcomp, hFcard] at hle
            have hpow : 2 ^ d = 16 * 2 ^ (d - 4) := by
              conv_lhs => rw [show d = (d - 4) + 4 by omega, pow_add]
              ring
            omega
          · push Not at hcross
            obtain ⟨i, hi, j, hj, hijnot⟩ := hcross
            have hij_min : ({i, j} : Finset (Fin d)) ∈ minMissingCorners K := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hijnot, fun B hB => ?_⟩
              have hcard : B.card < ({i, j} : Finset (Fin d)).card := Finset.card_lt_card hB
              have hle2 : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : B.card ≤ 1) with h0 | h1
              · rw [Finset.card_eq_zero.mp h0]; exact empty_mem_presentCorners hK
              · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1; exact singleton_mem_presentCorners hK t
            have hi1 : i ∈ ({a, b} : Finset (Fin d)) := (Finset.mem_sdiff.mp hi).1
            have hj1 : j ∈ ({u, v} : Finset (Fin d)) := (Finset.mem_sdiff.mp hj).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1
            rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
            · exact hadj_case i b j hab hbu (Ne.symm hau) hP₁H hij_min
            · exact hadj_case i b j hab hbv (Ne.symm hav) hP₁H hij_min
            · exact hadj_case i a j hab.symm hau (Ne.symm hbu) (by simpa [Finset.pair_comm] using hP₁H) hij_min
            · exact hadj_case i a j hab.symm hav (Ne.symm hbv) (by simpa [Finset.pair_comm] using hP₁H) hij_min

private lemma isConvexBody_abSlice {d : ℕ} (hd : 1 ≤ d)
    (P : Set (Fin d → ℝ)) (hPconv : Convex ℝ P) (hPcl : IsClosed P) (hPsub : P ⊆ unitCube d)
    (hdown : ∀ x ∈ P, ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ P)
    (hsing : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ P) :
    IsNormalizedAntiBlocking P := by
  have hcomp : IsCompact P := (unitCube_isConvexBody d).2.1.of_isClosed_subset hPcl hPsub
  have hint : (interior P).Nonempty := by
    let p₀ : Fin d → ℝ := fun _ => 1 / (2 * (d : ℝ))
    have hdp : (0 : ℝ) < d := by positivity
    have hball : Metric.ball p₀ (1 / (4 * (d : ℝ))) ⊆ P := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxb : ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 / (d : ℝ) := fun i => by
        have hni : |x i - 1 / (2 * (d : ℝ))| < 1 / (4 * (d : ℝ)) :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs, p₀] using norm_le_pi_norm (x - p₀) i) hx
        rw [abs_lt] at hni
        have hq : 1 / (2 * (d : ℝ)) + 1 / (4 * (d : ℝ)) ≤ 1 / (d : ℝ) := by
          have : 1 / (2 * (d : ℝ)) + 1 / (4 * (d : ℝ)) = 3 / (4 * (d : ℝ)) := by ring
          rw [this]; rw [div_le_div_iff₀ (by positivity) hdp]; linarith
        have hq0 : 0 ≤ 1 / (2 * (d : ℝ)) - 1 / (4 * (d : ℝ)) := by
          have : 1 / (2 * (d : ℝ)) - 1 / (4 * (d : ℝ)) = 1 / (4 * (d : ℝ)) := by ring
          rw [this]; positivity
        exact ⟨by linarith, by linarith⟩
      have hdom : (fun _ : Fin d => (1 / (d : ℝ))) ∈ P := by
        have heq : (fun _ : Fin d => (1 / (d : ℝ))) =
            ∑ i : Fin d, (1 / (d : ℝ)) • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [heq]
        exact hPconv.sum_mem (fun _ _ => by positivity) (by simp [hdp.ne']) (fun i _ => hsing i)
      exact hdown _ hdom x hxb
    exact ⟨p₀, mem_interior.mpr ⟨Metric.ball p₀ (1 / (4 * (d : ℝ))), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩⟩
  refine ⟨⟨⟨hPconv, hcomp, hint⟩, fun x hx i => (hPsub hx i).1, hdown⟩, fun i => ?_⟩
  refine ⟨⟨Pi.single i (1 : ℝ), hsing i, by simp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hPsub hx i).2

end Sec3ABAux

@[expose] public section

/-- Lemma 3.1 (Exact sign criterion for normalized anti-blocking bodies):
for `d ≥ 1` and a normalized anti-blocking convex body `K ⊆ [0, 1]^d`:
1. For `y ∈ ℝ_{≥ 0}^d`, `y ∈ K ↔ polarGauge K y ≤ 1`.
2. `y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1`.
3. `illuminationNumber K = minABSignCover K`.
4. `(presentCorners K).card ≤ illuminationNumber K`. -/
theorem lemma_3_1_ab_criterion {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsNormalizedAntiBlocking K) :
    (∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i) → (y ∈ K ↔ polarGauge K y ≤ 1)) ∧
    (∀ y : Fin d → ℝ, y ∈ interior K ↔ (∀ i, 0 < y i) ∧ polarGauge K y < 1) ∧
    illuminationNumber K = minABSignCover K ∧
    (presentCorners K).card ≤ illuminationNumber K := by
  have h3 := Sec3ABAux.illuminationNumber_eq_minABSignCover hd hK
  exact ⟨fun y hy => Sec3ABAux.mem_iff_polarGauge_le_one hK hy,
    fun y => Sec3ABAux.mem_interior_iff_polarGauge_lt_one hK y,
    h3, h3 ▸ Sec3ABAux.card_presentCorners_le_minABSignCover hK⟩

/-- Theorem 1.2(1):
- If `minMissingCorners K = ∅`, then `K = unitCube d` and `I(K) = 2^d`.
- Otherwise, letting `k = min_{A ∈ H} |A|`, we have `2 ≤ k`,
  `|C| ≤ I(K) ≤ 2^d - 2^(d - k)`, with equality `I(K) = 2^d - 2^(d - k) ↔ |H| = 1`,
  and `I(K) ≤ (2^d + |C|) / 2`.
- Every `2 ≤ k ≤ d` is realized with equality `I(K) = 2^d - 2^(d - k)`. -/
theorem theorem_1_2_part1 {d : ℕ} (hd : 1 ≤ d) :
    (∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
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
          illuminationNumber K = 2 ^ d - 2 ^ (d - k)) := by
  constructor
  · intro K hK
    constructor
    · intro hHempty
      have huniv : Finset.univ ∈ presentCorners K := by
        by_contra hnot
        obtain ⟨A, hA, _⟩ := Sec3ABAux.exists_minMissing_subset hnot
        rw [hHempty] at hA; exact Finset.notMem_empty A hA
      have h1K : indicatorVec (Finset.univ : Finset (Fin d)) ∈ K := (Finset.mem_filter.mp huniv).2
      have hKeq : K = unitCube d := by
        apply Set.Subset.antisymm (Sec3ABAux.subset_unitCube_of_normAB hK)
        intro x hx
        refine hK.1.2.2 _ h1K x fun i => ?_
        simpa [indicatorVec] using hx i
      exact ⟨hKeq, hKeq ▸ unitCube_illuminationNumber hd⟩
    · intro hne
      dsimp only
      let k := (minMissingCorners K).inf' hne Finset.card
      obtain ⟨A₀, hA₀H, hA₀card⟩ := Finset.exists_mem_eq_inf' hne Finset.card
      change k = A₀.card at hA₀card
      have hk2 : 2 ≤ k := by
        have hnotC : A₀ ∉ presentCorners K := (Finset.mem_filter.mp hA₀H).2.1
        rw [hA₀card]
        by_contra hlt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : A₀.card ≤ 1) with h0 | h1
        · rw [Finset.card_eq_zero.mp h0] at hnotC
          exact hnotC (Sec3ABAux.empty_mem_presentCorners hK)
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          rw [hi] at hnotC
          exact hnotC (Sec3ABAux.singleton_mem_presentCorners hK i)
      have hlow : (presentCorners K).card ≤ illuminationNumber K :=
        (lemma_3_1_ab_criterion hd hK).2.2.2
      have hup : illuminationNumber K ≤ 2 ^ d - 2 ^ (d - k) := by
        rw [(lemma_3_1_ab_criterion hd hK).2.2.1]
        let F := Finset.univ.filter fun T : Finset (Fin d) => ¬ A₀ ⊆ T
        have hFserv : ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x := by
          intro x hxK
          let S := posSupport x
          let J := Finset.univ.filter fun i : Fin d => x i = 1
          have hJC := Sec3ABAux.onesSet_mem_presentCorners hK hxK
          by_cases hAS : A₀ ⊆ S
          · have hex : ∃ i ∈ A₀, i ∉ J := by
              by_contra hall; push Not at hall
              exact (Finset.mem_filter.mp hA₀H).2.1 (Sec3ABAux.presentCorners_downward hK hJC hall)
            obtain ⟨i, hiA, hiJ⟩ := hex
            have hxlt : x i < 1 := lt_of_le_of_ne (Sec3ABAux.subset_unitCube_of_normAB hK hxK i).2
              fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
            refine ⟨S \ {i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => (Finset.mem_sdiff.mp (h hiA)).2 (Finset.mem_singleton_self i)⟩, ?_⟩
            exact Sec3ABAux.abSignServes_of_present_sdiff hK hxK
              (Finset.singleton_subset_iff.mpr (hAS hiA))
              (fun j hj => Finset.mem_singleton.mp hj ▸ hxlt)
              (Sec3ABAux.singleton_mem_presentCorners hK i)
          · refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS⟩, ?_⟩
            simpa using Sec3ABAux.abSignServes_of_present_sdiff hK hxK (Finset.empty_subset _)
              (by simp) (Sec3ABAux.empty_mem_presentCorners hK)
        calc minABSignCover K ≤ F.card := Sec3ABAux.minABSignCover_le_of_serves hFserv
          _ = 2 ^ d - 2 ^ (d - k) := by rw [hA₀card]; exact Sec3ABAux.card_not_supersets A₀
      have hpar : illuminationNumber K ≤ (2 ^ d + (presentCorners K).card) / 2 := by
        rw [(lemma_3_1_ab_criterion hd hK).2.2.1]
        let M := Finset.univ \ presentCorners K
        let Me := M.filter fun T => Even T.card
        let Mo := M.filter fun T => ¬ Even T.card
        have hdisj : Disjoint Me Mo := by
          rw [Finset.disjoint_left]; intro T h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hun : Me ∪ Mo = M := by
          ext T; simp only [Me, Mo, Finset.mem_union, Finset.mem_filter]; tauto
        have hMadd : Me.card + Mo.card = M.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hMcard : M.card = 2 ^ d - (presentCorners K).card := by
          change (Finset.univ \ presentCorners K).card = 2 ^ d - (presentCorners K).card
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin]
        let Omit : Finset (Finset (Fin d)) := if Me.card ≥ Mo.card then Me else Mo
        have hOmit_sub : Omit ⊆ M := by
          dsimp [Omit]; split_ifs <;> exact Finset.filter_subset _ _
        have hOmit_card : (M.card + 1) / 2 ≤ Omit.card := by
          dsimp [Omit]; split_ifs <;> omega
        let F := Finset.univ \ Omit
        have hFserv : ∀ x ∈ K, ∃ T ∈ F, abSignServes K T x := by
          intro x hxK
          let S := posSupport x
          let J := Finset.univ.filter fun i : Fin d => x i = 1
          have hJC := Sec3ABAux.onesSet_mem_presentCorners hK hxK
          by_cases hSO : S ∈ Omit
          · have hSnotC : S ∉ presentCorners K := (Finset.mem_sdiff.mp (hOmit_sub hSO)).2
            have hex : ∃ i ∈ S, i ∉ J := by
              by_contra hall; push Not at hall
              exact hSnotC (Sec3ABAux.presentCorners_downward hK hJC hall)
            obtain ⟨i, hiS, hiJ⟩ := hex
            have hxlt : x i < 1 := lt_of_le_of_ne (Sec3ABAux.subset_unitCube_of_normAB hK hxK i).2
              fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
            have hTnotO : S \ {i} ∉ Omit := by
              have hcard_s : (S \ {i}).card + 1 = S.card := by
                rw [Finset.card_sdiff, Finset.inter_comm, Finset.inter_singleton_of_mem hiS,
                  Finset.card_singleton]
                have := Finset.card_pos.mpr ⟨i, hiS⟩; omega
              dsimp [Omit] at hSO ⊢
              split_ifs at hSO ⊢ with hge
              · intro hmem
                have h1 : Even S.card := (Finset.mem_filter.mp hSO).2
                have h2 : Even (S \ {i}).card := (Finset.mem_filter.mp hmem).2
                rcases h1 with ⟨m, hm⟩; rcases h2 with ⟨n, hn⟩; omega
              · intro hmem
                have h1 : ¬ Even S.card := (Finset.mem_filter.mp hSO).2
                have h2 : ¬ Even (S \ {i}).card := (Finset.mem_filter.mp hmem).2
                rw [Nat.not_even_iff_odd] at h1 h2
                rcases h1 with ⟨m, hm⟩; rcases h2 with ⟨n, hn⟩; omega
            refine ⟨S \ {i}, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hTnotO⟩, ?_⟩
            exact Sec3ABAux.abSignServes_of_present_sdiff hK hxK
              (Finset.singleton_subset_iff.mpr hiS)
              (fun j hj => Finset.mem_singleton.mp hj ▸ hxlt)
              (Sec3ABAux.singleton_mem_presentCorners hK i)
          · refine ⟨S, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hSO⟩, ?_⟩
            simpa using Sec3ABAux.abSignServes_of_present_sdiff hK hxK (Finset.empty_subset _)
              (by simp) (Sec3ABAux.empty_mem_presentCorners hK)
        have hFle := Sec3ABAux.minABSignCover_le_of_serves hFserv
        have hFcard : F.card = 2 ^ d - Omit.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin]
        have hCle : (presentCorners K).card ≤ 2 ^ d := by
          calc (presentCorners K).card ≤ (Finset.univ : Finset (Finset (Fin d))).card := Finset.card_le_univ _
            _ = 2 ^ d := by simp
        omega
      have heq_iff : illuminationNumber K = 2 ^ d - 2 ^ (d - k) ↔ (minMissingCorners K).card = 1 := by
        constructor
        · intro heq
          by_contra hne1
          have hge2 : 2 ≤ (minMissingCorners K).card := by
            have hpos := Finset.card_pos.mpr hne; omega
          obtain ⟨B, hBH, hBA₀⟩ : ∃ B ∈ minMissingCorners K, B ≠ A₀ := by
            obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < (minMissingCorners K).card)
            by_cases hXA : X = A₀
            · exact ⟨Y, hY, hXA ▸ hXY.symm⟩
            · exact ⟨X, hX, hXA⟩
          have hlt : illuminationNumber K < 2 ^ d - 2 ^ (d - k) := by
            by_cases htwo : 2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card
            · have h8 := Sec3ABAux.two_pairs_bound hd hK htwo
              have hk_eq2 : k = 2 := by
                obtain ⟨P, hP⟩ := Finset.card_pos.mp (by omega : 0 < ((minMissingCorners K).filter fun A => A.card = 2).card)
                have hle2 : k ≤ 2 := (Finset.inf'_le Finset.card (Finset.mem_filter.mp hP).1).trans
                  (le_of_eq (Finset.mem_filter.mp hP).2)
                omega
              have hd2 : 2 ≤ d := by
                have := Finset.card_le_univ A₀; simp at this; omega
              have hpow : 2 ^ d = 4 * 2 ^ (d - 2) := by
                conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
                ring
              have hpos2 : 0 < 2 ^ (d - 2) := by positivity
              rw [hk_eq2]; omega
            · have hcross : ∀ i ∈ A₀ \ B, ∀ j ∈ B \ A₀, ({i, j} : Finset (Fin d)) ∈ presentCorners K := by
                intro i hi j hj
                by_contra hnot
                have hij_ne : i ≠ j := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ (Finset.mem_sdiff.mp hj).1)
                have hij_min : ({i, j} : Finset (Fin d)) ∈ minMissingCorners K := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, fun T hT => ?_⟩
                  have hc : T.card < ({i, j} : Finset (Fin d)).card := Finset.card_lt_card hT
                  rw [Finset.card_pair hij_ne] at hc
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : T.card ≤ 1) with h0 | h1
                  · rw [Finset.card_eq_zero.mp h0]; exact Sec3ABAux.empty_mem_presentCorners hK
                  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
                    exact Sec3ABAux.singleton_mem_presentCorners hK t
                have hA₀_card2 : A₀.card = 2 := by
                  have hk_le : k ≤ ({i, j} : Finset (Fin d)).card := Finset.inf'_le Finset.card hij_min
                  rw [Finset.card_pair hij_ne] at hk_le; omega
                have hne_pair : ({i, j} : Finset (Fin d)) ≠ A₀ := fun heq' => by
                  have : j ∈ A₀ := heq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
                  exact (Finset.mem_sdiff.mp hj).2 this
                have hge2p : 2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card := by
                  have hsub : ({A₀, ({i, j} : Finset (Fin d))} : Finset (Finset (Fin d))) ⊆
                      (minMissingCorners K).filter fun A => A.card = 2 := by
                    intro T hT
                    rcases Finset.mem_insert.mp hT with rfl | hT'
                    · exact Finset.mem_filter.mpr ⟨hA₀H, hA₀_card2⟩
                    · rw [Finset.mem_singleton.mp hT']
                      exact Finset.mem_filter.mpr ⟨hij_min, Finset.card_pair hij_ne⟩
                  calc 2 = ({A₀, ({i, j} : Finset (Fin d))} : Finset (Finset (Fin d))).card :=
                        (Finset.card_pair hne_pair.symm).symm
                    _ ≤ ((minMissingCorners K).filter fun A => A.card = 2).card := Finset.card_le_card hsub
                exact htwo hge2p
              have hle := Sec3ABAux.two_set_omission hd hK hA₀H hBH hcross
              have hss : (Finset.univ.filter fun T : Finset (Fin d) => ¬ A₀ ⊆ T ∧ ¬ B ⊆ T) ⊂
                  (Finset.univ.filter fun T : Finset (Fin d) => ¬ A₀ ⊆ T) := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩, ?_⟩
                intro heq'
                have hAnotB : ¬ A₀ ⊆ B := fun hsub => by
                  have hss' : A₀ ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hBA₀.symm⟩
                  exact (Finset.mem_filter.mp hA₀H).2.1 ((Finset.mem_filter.mp hBH).2.2 A₀ hss')
                have hBin : B ∈ Finset.univ.filter fun T : Finset (Fin d) => ¬ A₀ ⊆ T :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnotB⟩
                rw [← heq'] at hBin
                exact (Finset.mem_filter.mp hBin).2.2 subset_rfl
              have hltc := Finset.card_lt_card hss
              have hnotA := Sec3ABAux.card_not_supersets A₀
              rw [← hA₀card] at hnotA
              omega
          omega
        · intro hcard1
          obtain ⟨A, hHA⟩ := Finset.card_eq_one.mp hcard1
          have hAeq : A = A₀ := by
            have : A₀ ∈ ({A} : Finset (Finset (Fin d))) := hHA ▸ hA₀H
            exact (Finset.mem_singleton.mp this).symm
          rw [hAeq] at hHA
          have hCeq : presentCorners K = Finset.univ.filter fun T : Finset (Fin d) => ¬ A₀ ⊆ T := by
            ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hTC hsub
              exact (Finset.mem_filter.mp hA₀H).2.1 (Sec3ABAux.presentCorners_downward hK hTC hsub)
            · intro hnot
              by_contra hTnotC
              obtain ⟨B, hBH, hBT⟩ := Sec3ABAux.exists_minMissing_subset hTnotC
              have hBA : B = A₀ := Finset.mem_singleton.mp (hHA ▸ hBH)
              exact hnot (hBA ▸ hBT)
          have hCcard : (presentCorners K).card = 2 ^ d - 2 ^ (d - k) := by
            rw [hCeq, Sec3ABAux.card_not_supersets A₀, ← hA₀card]
          omega
      exact ⟨hk2, hlow, hup, heq_iff, hpar⟩
  · intro k hk2 hkd
    let A : Finset (Fin d) := Finset.univ.filter fun i : Fin d => i.1 < k
    have hAcard : A.card = k := by
      let e : {i : Fin d // i.1 < k} ≃ Fin k :=
        { toFun := fun i => ⟨i.1.1, i.2⟩
          invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hkd⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [show A.card = Fintype.card {i : Fin d // i.1 < k} by rw [Fintype.card_subtype],
        Fintype.card_congr e, Fintype.card_fin]
    let K : Set (Fin d → ℝ) := {x | x ∈ unitCube d ∧ ∑ i ∈ A, x i ≤ (k : ℝ) - 1 / 2}
    have hKconv : Convex ℝ K := by
      rintro x hx y hy a b ha hb hab
      refine ⟨(unitCube_isConvexBody d).1 hx.1 hy.1 ha hb hab, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [hx.2, hy.2]
    have hKcl : IsClosed K :=
      (unitCube_isConvexBody d).isClosed.inter
        (isClosed_le (by fun_prop : Continuous fun x : Fin d → ℝ => ∑ i ∈ A, x i) continuous_const)
    have hKdown : ∀ x ∈ K, ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ K := by
      intro x hx y hy
      refine ⟨fun i => ⟨(hy i).1, (hy i).2.trans (hx.1 i).2⟩, ?_⟩
      exact (Finset.sum_le_sum fun i _ => (hy i).2).trans hx.2
    have hKsing : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ K := fun i => by
      refine ⟨fun j => by by_cases hj : j = i <;> simp [hj], ?_⟩
      have hle1 : ∑ j ∈ A, (Pi.single i (1 : ℝ) : Fin d → ℝ) j ≤ 1 := by
        by_cases hi : i ∈ A
        · rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji])
            (fun h => absurd hi h)]; simp
        · rw [Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun h => hi (h ▸ hj)]]
          norm_num
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hK : IsNormalizedAntiBlocking K :=
      Sec3ABAux.isConvexBody_abSlice hd K hKconv hKcl (fun _ h => h.1) hKdown hKsing
    have hpres : ∀ S : Finset (Fin d), S ∈ presentCorners K ↔ ¬ A ⊆ S := by
      intro S
      simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and, K, Set.mem_ofPred_eq]
      have hmemU : indicatorVec S ∈ unitCube d := fun i => by dsimp [indicatorVec]; split_ifs <;> simp
      have hsum : ∑ i ∈ A, indicatorVec S i = ((A ∩ S).card : ℝ) := by
        simp only [indicatorVec, Finset.sum_boole, Finset.filter_mem_eq_inter]
      rw [hsum]
      constructor
      · intro h hAS
        rw [Finset.inter_eq_left.mpr hAS, hAcard] at h
        linarith [h.2]
      · intro hnot
        refine ⟨hmemU, ?_⟩
        have hss : A ∩ S ⊂ A := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq => hnot (heq ▸ Finset.inter_subset_right)⟩
        have hlt : (A ∩ S).card < k := hAcard ▸ Finset.card_lt_card hss
        have hle : ((A ∩ S).card : ℝ) ≤ (k : ℝ) - 1 := by
          have : (A ∩ S).card + 1 ≤ k := hlt
          have hcast : ((A ∩ S).card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        linarith
    have hHeq : minMissingCorners K = {A} := by
      ext B; simp only [minMissingCorners, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, hpres, not_not]
      constructor
      · rintro ⟨hAB, hall⟩
        by_contra hne
        exact hall A (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, Ne.symm hne⟩) subset_rfl
      · rintro rfl
        exact ⟨subset_rfl, fun B hB hAB => absurd (Finset.card_lt_card hB) (not_lt.mpr (Finset.card_le_card hAB))⟩
    have hne : (minMissingCorners K).Nonempty := ⟨A, hHeq ▸ Finset.mem_singleton_self A⟩
    have hinf : (minMissingCorners K).inf' hne Finset.card = k := by
      simp [hHeq, hAcard]
    have hCcard : (presentCorners K).card = 2 ^ d - 2 ^ (d - k) := by
      have hCeq : presentCorners K = Finset.univ.filter fun T : Finset (Fin d) => ¬ A ⊆ T := by
        ext T; simp [hpres]
      rw [hCeq, Sec3ABAux.card_not_supersets A, hAcard]
    have hIlow := (lemma_3_1_ab_criterion hd hK).2.2.2
    have hIup : illuminationNumber K ≤ 2 ^ d - 2 ^ (d - k) := by
      rw [(lemma_3_1_ab_criterion hd hK).2.2.1]
      refine (Sec3ABAux.minABSignCover_le_of_serves (F := presentCorners K) fun x hxK => ?_).trans
        (le_of_eq hCcard)
      let S := posSupport x
      let J := Finset.univ.filter fun i : Fin d => x i = 1
      have hJC := Sec3ABAux.onesSet_mem_presentCorners hK hxK
      by_cases hAS : A ⊆ S
      · have hex : ∃ i ∈ A, i ∉ J := by
          by_contra hall; push Not at hall
          exact (hpres A).mp (Sec3ABAux.presentCorners_downward hK hJC hall) subset_rfl
        obtain ⟨i, hiA, hiJ⟩ := hex
        have hxlt : x i < 1 := lt_of_le_of_ne (hxK.1 i).2
          fun h1 => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        refine ⟨S \ {i}, (hpres _).mpr fun h => (Finset.mem_sdiff.mp (h hiA)).2 (Finset.mem_singleton_self i), ?_⟩
        exact Sec3ABAux.abSignServes_of_present_sdiff hK hxK
          (Finset.singleton_subset_iff.mpr (hAS hiA))
          (fun j hj => Finset.mem_singleton.mp hj ▸ hxlt)
          (Sec3ABAux.singleton_mem_presentCorners hK i)
      · refine ⟨S, (hpres _).mpr hAS, ?_⟩
        simpa using Sec3ABAux.abSignServes_of_present_sdiff hK hxK (Finset.empty_subset _) (by simp)
          (Sec3ABAux.empty_mem_presentCorners hK)
    exact ⟨K, hK, hne, hinf, le_antisymm hIup (hCcard ▸ hIlow)⟩

/-- Theorem 1.2(2): If `minMissingCorners K` contains at least two pairs (size-2 sets),
then `8 * I(K) ≤ 5 * 2^d` (equivalently `I(K) ≤ 5 * 2^(d - 3)` for `d ≥ 3`), and this bound
is sharp for every `d ≥ 3`. -/
theorem theorem_1_2_part2 {d : ℕ} (hd : 1 ≤ d) :
    (∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
      2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card →
      8 * illuminationNumber K ≤ 5 * 2 ^ d) ∧
    (3 ≤ d →
      ∃ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K ∧
        2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card ∧
        illuminationNumber K = 5 * 2 ^ (d - 3)) := by
  refine ⟨fun K hK hp => Sec3ABAux.two_pairs_bound hd hK hp, fun hd3 => ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h20 : i2 ≠ i0 := by simp [i2, i0, Fin.ext_iff]
  let K : Set (Fin d → ℝ) :=
    {x | x ∈ unitCube d ∧ x i0 + x i1 ≤ 1 ∧ x i1 + x i2 ≤ 1 ∧ x i2 + x i0 ≤ 1}
  have hKconv : Convex ℝ K := by
    rintro x hx y hy a b ha hb hab
    refine ⟨(unitCube_isConvexBody d).1 hx.1 hy.1 ha hb hab, ?_, ?_, ?_⟩ <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hx.2.2.1, hx.2.2.2,
        hy.2.1, hy.2.2.1, hy.2.2.2]
  have hKcl : IsClosed K :=
    (unitCube_isConvexBody d).isClosed.inter <|
      (isClosed_le ((continuous_apply i0).add (continuous_apply i1)) continuous_const).inter <|
        (isClosed_le ((continuous_apply i1).add (continuous_apply i2)) continuous_const).inter
          (isClosed_le ((continuous_apply i2).add (continuous_apply i0)) continuous_const)
  have hKdown : ∀ x ∈ K, ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ K := fun x hx y hy =>
    ⟨fun i => ⟨(hy i).1, (hy i).2.trans (hx.1 i).2⟩,
      by linarith [(hy i0).2, (hy i1).2, hx.2.1],
      by linarith [(hy i1).2, (hy i2).2, hx.2.2.1],
      by linarith [(hy i2).2, (hy i0).2, hx.2.2.2]⟩
  have hKsing : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ K := fun i => by
    refine ⟨fun j => by by_cases hj : j = i <;> simp [hj], ?_, ?_, ?_⟩
    · by_cases h0 : i0 = i <;> by_cases h1 : i1 = i <;> simp [h0, h1]
      exact absurd (h0.trans h1.symm) h01
    · by_cases h1 : i1 = i <;> by_cases h2 : i2 = i <;> simp [h1, h2]
      exact absurd (h1.trans h2.symm) h12
    · by_cases h2 : i2 = i <;> by_cases h0 : i0 = i <;> simp [h2, h0]
      exact absurd (h2.trans h0.symm) h20
  have hK : IsNormalizedAntiBlocking K :=
    Sec3ABAux.isConvexBody_abSlice hd K hKconv hKcl (fun _ h => h.1) hKdown hKsing
  have hpair_min : ∀ {a b : Fin d}, a ≠ b → ({a, b} : Finset (Fin d)) ∉ presentCorners K →
      ({a, b} : Finset (Fin d)) ∈ minMissingCorners K := by
    intro a b hab hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, fun B hB => ?_⟩
    have hc : B.card < 2 := Finset.card_pair hab ▸ Finset.card_lt_card hB
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : B.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact Sec3ABAux.empty_mem_presentCorners hK
    · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1; exact Sec3ABAux.singleton_mem_presentCorners hK t
  have hp01 : ({i0, i1} : Finset (Fin d)) ∈ minMissingCorners K :=
    hpair_min h01 (by simp [presentCorners, K, indicatorVec])
  have hp12 : ({i1, i2} : Finset (Fin d)) ∈ minMissingCorners K :=
    hpair_min h12 (by simp [presentCorners, K, indicatorVec])
  have hpne : ({i0, i1} : Finset (Fin d)) ≠ {i1, i2} := fun h => by
    have : i0 ∈ ({i1, i2} : Finset (Fin d)) := h ▸ Finset.mem_insert_self _ _
    simp [h01, h20.symm] at this
  have hpairs : 2 ≤ ((minMissingCorners K).filter fun A => A.card = 2).card := by
    have hsub : ({({i0, i1} : Finset (Fin d)), {i1, i2}} : Finset (Finset (Fin d))) ⊆
        (minMissingCorners K).filter fun A => A.card = 2 := by
      intro T hT; rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact Finset.mem_filter.mpr ⟨hp01, Finset.card_pair h01⟩
      · rw [Finset.mem_singleton.mp hT']; exact Finset.mem_filter.mpr ⟨hp12, Finset.card_pair h12⟩
    calc 2 = ({({i0, i1} : Finset (Fin d)), {i1, i2}} : Finset (Finset (Fin d))).card :=
          (Finset.card_pair hpne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hup : illuminationNumber K ≤ 5 * 2 ^ (d - 3) := by
    have h8 := Sec3ABAux.two_pairs_bound hd hK hpairs
    have hpow : 2 ^ d = 8 * 2 ^ (d - 3) := by
      conv_lhs => rw [show d = (d - 3) + 3 by omega, pow_add]
      ring
    omega
  have hlow : 5 * 2 ^ (d - 3) ≤ illuminationNumber K := by
    rw [(lemma_3_1_ab_criterion hd hK).2.2.1]
    obtain ⟨F, hFcard, hFserv⟩ := Sec3ABAux.minABSignCover_attained hK
    rw [← hFcard]
    let tri : Finset (Fin d) := {i0, i1, i2}
    let rest : Finset (Fin d) := Finset.univ \ tri
    let FU : Finset (Fin d) → Finset (Finset (Fin d)) := fun U =>
      F.filter fun T => T \ tri = U
    have hdisj : Set.PairwiseDisjoint (rest.powerset : Set (Finset (Fin d))) FU := by
      intro U₁ _ U₂ _ hneU
      change Disjoint (FU U₁) (FU U₂)
      rw [Finset.disjoint_left]; intro T h1 h2
      exact hneU ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_le : ∑ U ∈ rest.powerset, (FU U).card ≤ F.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card fun T hT => by
        obtain ⟨U, _, hTU⟩ := Finset.mem_biUnion.mp hT
        exact (Finset.mem_filter.mp hTU).1
    have hcard_rest : rest.powerset.card = 2 ^ (d - 3) := by
      have htri : tri.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h20.symm]
      rw [Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, htri]
    have hfive : ∀ U ∈ rest.powerset, 5 ≤ (FU U).card := by
      intro U hU
      have hUrest : U ⊆ rest := Finset.mem_powerset.mp hU
      have hUdisj : ∀ j ∈ U, j ∉ tri := fun j hj => (Finset.mem_sdiff.mp (hUrest hj)).2
      have hUmem : ∀ P : Finset (Fin d), P ⊆ tri → P.card ≤ 1 → U ∪ P ∈ FU U := by
        intro P hP hPc
        have hUP_K : indicatorVec (U ∪ P) ∈ K := by
          refine ⟨fun j => by dsimp [indicatorVec]; split_ifs <;> simp, ?_, ?_, ?_⟩
          · have h0 : indicatorVec (U ∪ P) i0 = if i0 ∈ P then 1 else 0 := by
              simp [indicatorVec, show i0 ∉ U from fun h => hUdisj i0 h (by simp [tri])]
            have h1 : indicatorVec (U ∪ P) i1 = if i1 ∈ P then 1 else 0 := by
              simp [indicatorVec, show i1 ∉ U from fun h => hUdisj i1 h (by simp [tri])]
            rw [h0, h1]; split_ifs with a0 a1
            · exfalso; have h2 : ({i0, i1} : Finset (Fin d)) ⊆ P := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact a0
                · exact Finset.mem_singleton.mp hx' ▸ a1
              have := Finset.card_le_card h2; rw [Finset.card_pair h01] at this; omega
            · norm_num
            · norm_num
            · norm_num
          · have h1 : indicatorVec (U ∪ P) i1 = if i1 ∈ P then 1 else 0 := by
              simp [indicatorVec, show i1 ∉ U from fun h => hUdisj i1 h (by simp [tri])]
            have h2 : indicatorVec (U ∪ P) i2 = if i2 ∈ P then 1 else 0 := by
              simp [indicatorVec, show i2 ∉ U from fun h => hUdisj i2 h (by simp [tri])]
            rw [h1, h2]; split_ifs with a1 a2
            · exfalso; have hsub : ({i1, i2} : Finset (Fin d)) ⊆ P := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact a1
                · exact Finset.mem_singleton.mp hx' ▸ a2
              have := Finset.card_le_card hsub; rw [Finset.card_pair h12] at this; omega
            · norm_num
            · norm_num
            · norm_num
          · have h2 : indicatorVec (U ∪ P) i2 = if i2 ∈ P then 1 else 0 := by
              simp [indicatorVec, show i2 ∉ U from fun h => hUdisj i2 h (by simp [tri])]
            have h0 : indicatorVec (U ∪ P) i0 = if i0 ∈ P then 1 else 0 := by
              simp [indicatorVec, show i0 ∉ U from fun h => hUdisj i0 h (by simp [tri])]
            rw [h2, h0]; split_ifs with a2 a0
            · exfalso; have hsub : ({i2, i0} : Finset (Fin d)) ⊆ P := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact a2
                · exact Finset.mem_singleton.mp hx' ▸ a0
              have := Finset.card_le_card hsub; rw [Finset.card_pair h20] at this; omega
            · norm_num
            · norm_num
            · norm_num
        obtain ⟨T, hTF, hTsub, hTlt⟩ := hFserv (indicatorVec (U ∪ P)) hUP_K
        rw [Sec3ABAux.posSupport_indicatorVec] at hTsub
        have hTeq : T = U ∪ P := by
          apply Finset.Subset.antisymm hTsub
          intro j hj; by_contra hjT
          have h1 : dotProduct (Pi.single j (1 : ℝ)) (zeroOut (indicatorVec (U ∪ P)) T) = 1 := by
            rw [Sec3ABAux.dotProduct_single_one]; simp [zeroOut, indicatorVec, hj, hjT]
          linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut (indicatorVec (U ∪ P)) T)).2 _
            (Sec3ABAux.single_mem_polarSet hK j)]
        refine Finset.mem_filter.mpr ⟨hTeq ▸ hTF, ?_⟩
        ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hjU | hjP, hjtri⟩
          · exact hjU
          · exact absurd (hP hjP) hjtri
        · intro hjU; exact ⟨Or.inl hjU, hUdisj j hjU⟩
      let xU : Fin d → ℝ := fun j => if j ∈ U then 1 else if j ∈ tri then 1 / 2 else 0
      have hxUK : xU ∈ K := by
        refine ⟨fun j => by dsimp [xU]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
        · simp [xU, show i0 ∉ U from fun h => hUdisj i0 h (by simp [tri]),
            show i1 ∉ U from fun h => hUdisj i1 h (by simp [tri]), tri]; norm_num
        · simp [xU, show i1 ∉ U from fun h => hUdisj i1 h (by simp [tri]),
            show i2 ∉ U from fun h => hUdisj i2 h (by simp [tri]), tri]; norm_num
        · simp [xU, show i2 ∉ U from fun h => hUdisj i2 h (by simp [tri]),
            show i0 ∉ U from fun h => hUdisj i0 h (by simp [tri]), tri]; norm_num
      obtain ⟨T5, hT5F, hT5sub, hT5lt⟩ := hFserv xU hxUK
      have hT5_sdiff : T5 \ tri = U := by
        ext j; simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hjT5, hjtri⟩
          have hjpos : 0 < xU j := (Finset.mem_filter.mp (hT5sub hjT5)).2
          by_contra hjU; simp [xU, hjU, hjtri] at hjpos
        · intro hjU
          refine ⟨?_, hUdisj j hjU⟩
          by_contra hjT5
          have h1 : dotProduct (Pi.single j (1 : ℝ)) (zeroOut xU T5) = 1 := by
            rw [Sec3ABAux.dotProduct_single_one]; simp [zeroOut, xU, hjU, hjT5]
          linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut xU T5)).2 _ (Sec3ABAux.single_mem_polarSet hK j)]
      have hT5_FU : T5 ∈ FU U := Finset.mem_filter.mpr ⟨hT5F, hT5_sdiff⟩
      have hpair_pol : ∀ (a b : Fin d), (∀ z ∈ K, z a + z b ≤ 1) →
          (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) : Fin d → ℝ) ∈ polarSet K := by
        intro a b hsum
        refine ⟨fun j => by
          simp only [Pi.add_apply]
          have h1 : (0 : ℝ) ≤ (Pi.single a (1 : ℝ) : Fin d → ℝ) j := by by_cases ha : j = a <;> simp [ha]
          have h2 : (0 : ℝ) ≤ (Pi.single b (1 : ℝ) : Fin d → ℝ) j := by by_cases hb : j = b <;> simp [hb]
          linarith,
          fun z hz => ?_⟩
        rw [add_dotProduct, Sec3ABAux.dotProduct_single_one, Sec3ABAux.dotProduct_single_one]
        exact hsum z hz
      have hT5_card2 : 2 ≤ (T5 ∩ tri).card := by
        have hm01 : i0 ∈ T5 ∨ i1 ∈ T5 := by
          by_contra h; push Not at h
          have ha := hpair_pol i0 i1 (fun z hz => hz.2.1)
          have hdot : dotProduct (Pi.single i0 (1 : ℝ) + Pi.single i1 (1 : ℝ)) (zeroOut xU T5) = 1 := by
            rw [add_dotProduct, Sec3ABAux.dotProduct_single_one, Sec3ABAux.dotProduct_single_one]
            simp [zeroOut, h.1, h.2, xU, show i0 ∉ U from fun hu => hUdisj i0 hu (by simp [tri]),
              show i1 ∉ U from fun hu => hUdisj i1 hu (by simp [tri]), tri]; norm_num
          linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut xU T5)).2 _ ha]
        have hm12 : i1 ∈ T5 ∨ i2 ∈ T5 := by
          by_contra h; push Not at h
          have ha := hpair_pol i1 i2 (fun z hz => hz.2.2.1)
          have hdot : dotProduct (Pi.single i1 (1 : ℝ) + Pi.single i2 (1 : ℝ)) (zeroOut xU T5) = 1 := by
            rw [add_dotProduct, Sec3ABAux.dotProduct_single_one, Sec3ABAux.dotProduct_single_one]
            simp [zeroOut, h.1, h.2, xU, show i1 ∉ U from fun hu => hUdisj i1 hu (by simp [tri]),
              show i2 ∉ U from fun hu => hUdisj i2 hu (by simp [tri]), tri]; norm_num
          linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut xU T5)).2 _ ha]
        have hm20 : i2 ∈ T5 ∨ i0 ∈ T5 := by
          by_contra h; push Not at h
          have ha := hpair_pol i2 i0 (fun z hz => hz.2.2.2)
          have hdot : dotProduct (Pi.single i2 (1 : ℝ) + Pi.single i0 (1 : ℝ)) (zeroOut xU T5) = 1 := by
            rw [add_dotProduct, Sec3ABAux.dotProduct_single_one, Sec3ABAux.dotProduct_single_one]
            simp [zeroOut, h.1, h.2, xU, show i2 ∉ U from fun hu => hUdisj i2 hu (by simp [tri]),
              show i0 ∉ U from fun hu => hUdisj i0 hu (by simp [tri]), tri]; norm_num
          linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut xU T5)).2 _ ha]
        rcases hm01 with h0 | h1
        · rcases hm12 with h1 | h2
          · have hsub : ({i0, i1} : Finset (Fin d)) ⊆ T5 ∩ tri := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨h0, by simp [tri]⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨h1, by simp [tri]⟩
            exact (Finset.card_pair h01).symm.le.trans (Finset.card_le_card hsub)
          · have hsub : ({i0, i2} : Finset (Fin d)) ⊆ T5 ∩ tri := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨h0, by simp [tri]⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨h2, by simp [tri]⟩
            exact (Finset.card_pair h20.symm).symm.le.trans (Finset.card_le_card hsub)
        · rcases hm20 with h2 | h0
          · have hsub : ({i1, i2} : Finset (Fin d)) ⊆ T5 ∩ tri := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨h1, by simp [tri]⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨h2, by simp [tri]⟩
            exact (Finset.card_pair h12).symm.le.trans (Finset.card_le_card hsub)
          · have hsub : ({i0, i1} : Finset (Fin d)) ⊆ T5 ∩ tri := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨h0, by simp [tri]⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨h1, by simp [tri]⟩
            exact (Finset.card_pair h01).symm.le.trans (Finset.card_le_card hsub)
      let S5 : Finset (Finset (Fin d)) := {U ∪ ∅, U ∪ {i0}, U ∪ {i1}, U ∪ {i2}, T5}
      have hS5_sub : S5 ⊆ FU U := by
        intro T hT
        simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact hUmem ∅ (Finset.empty_subset _) (by simp)
        · exact hUmem {i0} (by simp [tri]) (by simp)
        · exact hUmem {i1} (by simp [tri]) (by simp)
        · exact hUmem {i2} (by simp [tri]) (by simp)
        · exact hT5_FU
      have hS5_card : S5.card = 5 := by
        have hinter_eq : ∀ P : Finset (Fin d), P ⊆ tri → (U ∪ P) ∩ tri = P := fun P hP => by
          ext j; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hjU | hjP, hjtri⟩
            · exact absurd hjtri (hUdisj j hjU)
            · exact hjP
          · intro hjP; exact ⟨Or.inr hjP, hP hjP⟩
        have hne_inter : ∀ A B : Finset (Fin d), A ∩ tri ≠ B ∩ tri → A ≠ B := fun _ _ h heq => h (heq ▸ rfl)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; rw [Finset.mem_singleton] at h
          have hc := congr_arg (fun X => (X ∩ tri).card) h
          rw [hinter_eq {i2} (by simp [tri]), Finset.card_singleton] at hc; omega
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · have hi := congr_arg (fun X => X ∩ tri) h
            rw [hinter_eq {i1} (by simp [tri]), hinter_eq {i2} (by simp [tri])] at hi
            exact h12 (Finset.singleton_injective hi)
          · have hc := congr_arg (fun X => (X ∩ tri).card) h
            rw [hinter_eq {i1} (by simp [tri]), Finset.card_singleton] at hc; omega
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · have hi := congr_arg (fun X => X ∩ tri) h
            rw [hinter_eq {i0} (by simp [tri]), hinter_eq {i1} (by simp [tri])] at hi
            exact h01 (Finset.singleton_injective hi)
          · have hi := congr_arg (fun X => X ∩ tri) h
            rw [hinter_eq {i0} (by simp [tri]), hinter_eq {i2} (by simp [tri])] at hi
            exact h20.symm (Finset.singleton_injective hi)
          · have hc := congr_arg (fun X => (X ∩ tri).card) h
            rw [hinter_eq {i0} (by simp [tri]), Finset.card_singleton] at hc; omega
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · have hc := congr_arg (fun X => (X ∩ tri).card) h
            rw [hinter_eq ∅ (by simp), hinter_eq {i0} (by simp [tri])] at hc; simp at hc
          · have hc := congr_arg (fun X => (X ∩ tri).card) h
            rw [hinter_eq ∅ (by simp), hinter_eq {i1} (by simp [tri])] at hc; simp at hc
          · have hc := congr_arg (fun X => (X ∩ tri).card) h
            rw [hinter_eq ∅ (by simp), hinter_eq {i2} (by simp [tri])] at hc; simp at hc
          · have hc := congr_arg (fun X => (X ∩ tri).card) h
            rw [hinter_eq ∅ (by simp)] at hc; simp at hc; omega
      exact hS5_card ▸ Finset.card_le_card hS5_sub
    calc 5 * 2 ^ (d - 3) = ∑ _U ∈ rest.powerset, 5 := by rw [Finset.sum_const, hcard_rest, smul_eq_mul, mul_comm]
      _ ≤ ∑ U ∈ rest.powerset, (FU U).card := Finset.sum_le_sum hfive
      _ ≤ F.card := hsum_le
  exact ⟨K, hK, hpairs, le_antisymm hup hlow⟩

/-- Theorem 1.2(3): If every `A ∈ H` has an element `i ∈ A` such that no `B ∈ H` satisfies
`B ∩ A = {i}` (in particular whenever `H` is nonempty and `|H| ≤ min_{A ∈ H} |A|`), then
`I(K) = |C|`. -/
theorem theorem_1_2_part3 {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsNormalizedAntiBlocking K) :
    ((∀ A ∈ minMissingCorners K, ∃ i ∈ A, ∀ B ∈ minMissingCorners K, B ∩ A ≠ {i}) →
      illuminationNumber K = (presentCorners K).card) ∧
    (∀ hne : (minMissingCorners K).Nonempty,
      (minMissingCorners K).card ≤ (minMissingCorners K).inf' hne Finset.card →
      illuminationNumber K = (presentCorners K).card) := by
  have hmain : (∀ A ∈ minMissingCorners K, ∃ i ∈ A, ∀ B ∈ minMissingCorners K, B ∩ A ≠ {i}) →
      illuminationNumber K = (presentCorners K).card := by
    intro hcond
    apply le_antisymm _ (lemma_3_1_ab_criterion hd hK).2.2.2
    rw [(lemma_3_1_ab_criterion hd hK).2.2.1]
    refine Sec3ABAux.minABSignCover_le_of_serves (F := presentCorners K) fun x hxK => ?_
    let S := posSupport x
    let J := Finset.univ.filter fun i : Fin d => x i = 1
    have hJC := Sec3ABAux.onesSet_mem_presentCorners hK hxK
    let Hits : Finset (Finset (Fin d)) :=
      (S \ J).powerset.filter fun R => ∀ B ∈ minMissingCorners K, B ⊆ S → (B ∩ R).Nonempty
    have hHits_ne : Hits.Nonempty := by
      refine ⟨S \ J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, fun B hBH hBS => ?_⟩⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hBJ : B ⊆ J := fun i hiB => by
        by_contra hiJ
        have : i ∈ B ∩ (S \ J) := Finset.mem_inter.mpr ⟨hiB, Finset.mem_sdiff.mpr ⟨hBS hiB, hiJ⟩⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      exact (Finset.mem_filter.mp hBH).2.1 (Sec3ABAux.presentCorners_downward hK hJC hBJ)
    obtain ⟨R, hRHits, hRmin⟩ := Hits.exists_min_image Finset.card hHits_ne
    have hRsub : R ⊆ S \ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hRHits).1
    have hRhits : ∀ B ∈ minMissingCorners K, B ⊆ S → (B ∩ R).Nonempty := (Finset.mem_filter.mp hRHits).2
    have hTC : S \ R ∈ presentCorners K := by
      by_contra hnot
      obtain ⟨B, hBH, hBsub⟩ := Sec3ABAux.exists_minMissing_subset hnot
      obtain ⟨i, hi⟩ := hRhits B hBH (hBsub.trans Finset.sdiff_subset)
      exact (Finset.mem_sdiff.mp (hBsub (Finset.mem_inter.mp hi).1)).2 (Finset.mem_inter.mp hi).2
    have hRC : R ∈ presentCorners K := by
      by_contra hnot
      obtain ⟨A, hAH, hAR⟩ := Sec3ABAux.exists_minMissing_subset hnot
      obtain ⟨i, hiA, hiNo⟩ := hcond A hAH
      have hiR : i ∈ R := hAR hiA
      have hR'not : R.erase i ∉ Hits := fun hmem => by
        have hle := hRmin (R.erase i) hmem
        have hlt := Finset.card_erase_lt_of_mem hiR
        omega
      have hR'sub : R.erase i ⊆ S \ J := (Finset.erase_subset i R).trans hRsub
      have hbad : ∃ B ∈ minMissingCorners K, B ⊆ S ∧ ¬ (B ∩ R.erase i).Nonempty := by
        by_contra hall; push Not at hall
        exact hR'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR'sub, hall⟩)
      obtain ⟨B, hBH, hBS, hBemp⟩ := hbad
      rw [Finset.not_nonempty_iff_eq_empty] at hBemp
      obtain ⟨j, hj⟩ := hRhits B hBH hBS
      have hji : j = i := by
        by_contra hne
        have : j ∈ B ∩ R.erase i := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hj).1, Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hj).2⟩⟩
        rw [hBemp] at this; exact Finset.notMem_empty j this
      have hiB : i ∈ B := hji ▸ (Finset.mem_inter.mp hj).1
      have hBA_eq : B ∩ A = {i} := by
        ext t; simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨htB, htA⟩
          by_contra hne
          have : t ∈ B ∩ R.erase i := Finset.mem_inter.mpr ⟨htB, Finset.mem_erase.mpr ⟨hne, hAR htA⟩⟩
          rw [hBemp] at this; exact Finset.notMem_empty t this
        · rintro rfl; exact ⟨hiB, hiA⟩
      exact hiNo B hBH hBA_eq
    refine ⟨S \ R, hTC, Sec3ABAux.abSignServes_of_present_sdiff hK hxK (hRsub.trans Finset.sdiff_subset)
      (fun i hi => lt_of_le_of_ne (Sec3ABAux.subset_unitCube_of_normAB hK hxK i).2
        fun h1 => (Finset.mem_sdiff.mp (hRsub hi)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)) hRC⟩
  refine ⟨hmain, fun hne hle => hmain fun A hAH => ?_⟩
  by_contra hfail; push Not at hfail
  choose f hfH hfint using hfail
  have hfinj : ∀ (i₁ : Fin d) (hi₁ : i₁ ∈ A) (i₂ : Fin d) (hi₂ : i₂ ∈ A),
      f i₁ hi₁ = f i₂ hi₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := hfint i₁ hi₁; have h2 := hfint i₂ hi₂
    rw [heq] at h1
    exact Finset.singleton_injective (h1.symm.trans h2)
  have hfneA : ∀ (i : Fin d) (hi : i ∈ A), f i hi ≠ A := fun i hi heq => by
    have h1 := hfint i hi
    rw [heq, Finset.inter_self] at h1
    have hAc : A.card = 1 := by rw [h1, Finset.card_singleton]
    have h2 : 2 ≤ A.card := by
      obtain ⟨hk2, _, _, _, _⟩ := (theorem_1_2_part1 hd).1 K hK |>.2 hne
      have hk := Finset.inf'_le Finset.card hAH
      omega
    omega
  let img : Finset (Finset (Fin d)) := A.attach.image fun i => f i.1 i.2
  have himg_sub : insert A img ⊆ minMissingCorners K := by
    intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hAH
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB'; exact hfH i.1 i.2
  have hAnot : A ∉ img := fun h => by
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h; exact hfneA i.1 i.2 heq
  have himg_card : img.card = A.card := by
    rw [Finset.card_image_of_injective _ fun i₁ i₂ h => Subtype.ext (hfinj i₁.1 i₁.2 i₂.1 i₂.2 h),
      Finset.card_attach]
  have hge : A.card + 1 ≤ (minMissingCorners K).card := by
    calc A.card + 1 = (insert A img).card := by rw [Finset.card_insert_of_notMem hAnot, himg_card]
      _ ≤ (minMissingCorners K).card := Finset.card_le_card himg_sub
  have hk_le : (minMissingCorners K).inf' hne Finset.card ≤ A.card := Finset.inf'_le Finset.card hAH
  omega

/-- Theorem 1.2(4): For any downward-closed family `C ⊆ 2^[d]` containing `∅` and all singletons:
1. Among all normalized anti-blocking bodies with present corner family `C`, the minimum value
   of `I(K)` is `|C|` (and is attained).
2. Every such body satisfies `I(K) = |C|` if and only if the complement `Aᶜ` of every
   inclusion-maximal member `A ∈ C` belongs to `C`. -/
theorem theorem_1_2_part4 {d : ℕ} (hd : 1 ≤ d)
    (C : Finset (Finset (Fin d)))
    (hdown : ∀ S ∈ C, ∀ T, T ⊆ S → T ∈ C)
    (hempty : (∅ : Finset (Fin d)) ∈ C)
    (hsing : ∀ i : Fin d, ({i} : Finset (Fin d)) ∈ C) :
    (∃ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K ∧
      presentCorners K = C ∧ illuminationNumber K = C.card) ∧
    (∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
      presentCorners K = C → C.card ≤ illuminationNumber K) ∧
    ((∀ K : Set (Fin d → ℝ), IsNormalizedAntiBlocking K →
        presentCorners K = C → illuminationNumber K = C.card) ↔
      (∀ A ∈ maxMembers C, Aᶜ ∈ C)) := by
  let K₀ : Set (Fin d → ℝ) := convexHull ℝ ((C.image indicatorVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
  have hK₀_poly : IsPolytope K₀ := ⟨C.image indicatorVec, rfl⟩
  have hK₀_sub : K₀ ⊆ unitCube d := convexHull_min (by
    intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨S, _, rfl⟩ := hz
    intro i; dsimp [indicatorVec]; split_ifs <;> simp) (unitCube_isConvexBody d).1
  have hK₀_down : ∀ x ∈ K₀, ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ K₀ := by
    intro x hx y hy
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hbox_sub : ∀ S ∈ C, {u : Fin d → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ indicatorVec S i} ⊆ K₀ := by
      intro S hSC u hu
      -- Express `u` as a convex combination of `indicatorVec T` for `T ⊆ S`!
      let wt : Finset (Fin d) → ℝ := fun T =>
        ∏ i ∈ S, if i ∈ T then u i else 1 - u i
      have hwt_nn : ∀ T ∈ S.powerset, 0 ≤ wt T := fun T _ =>
        Finset.prod_nonneg fun i hi => by
          have hui := hu i; simp only [indicatorVec, hi, ↓reduceIte] at hui
          split_ifs <;> linarith
      have hwt_sum : ∑ T ∈ S.powerset, wt T = 1 := by
        have h := Finset.prod_add (s := S) (f := fun i => u i) (g := fun i => 1 - u i)
        have h1 : ∏ i ∈ S, (u i + (1 - u i)) = 1 := by simp
        rw [h1] at h
        rw [h]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTS : T ⊆ S := Finset.mem_powerset.mp hT
        dsimp [wt]
        rw [← Finset.prod_sdiff hTS]
        rw [mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun i hi => by simp [hi]
        · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      have hwt_pt : ∑ T ∈ S.powerset, wt T • indicatorVec T = u := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hjS : j ∈ S
        · have h := Finset.prod_add (s := S)
            (f := fun i => u i * (if i = j then (1 : ℝ) else 1))
            (g := fun i => (1 - u i) * (if i = j then (0 : ℝ) else 1))
          have hL : (∏ i ∈ S, (u i * (if i = j then (1 : ℝ) else 1) +
              (1 - u i) * (if i = j then (0 : ℝ) else 1))) = u j := by
            rw [Finset.prod_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact absurd hjS h
          rw [hL] at h; rw [h]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          dsimp [wt, indicatorVec]
          rw [← Finset.prod_sdiff hTS]
          have hprod1 : (∏ i ∈ T, u i * if i = j then (1 : ℝ) else 1) = ∏ i ∈ T, u i :=
            Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
          have hprod2 : (∏ i ∈ S \ T, (1 - u i) * if i = j then (0 : ℝ) else 1) =
              (if j ∈ T then 1 else 0) * ∏ i ∈ S \ T, (1 - u i) := by
            by_cases hjT : j ∈ T
            · simp only [hjT, ↓reduceIte, one_mul]
              exact Finset.prod_congr rfl fun i hi => by
                have hij : i ≠ j := fun heq => (Finset.mem_sdiff.mp hi).2 (heq ▸ hjT)
                simp [hij]
            · simp only [hjT, ↓reduceIte, zero_mul]
              exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hjS, hjT⟩) (by simp)
          rw [hprod1, hprod2, mul_comm (∏ i ∈ S \ T, _)]
          have hA : (∏ i ∈ T, if i ∈ T then u i else 1 - u i) = ∏ i ∈ T, u i :=
            Finset.prod_congr rfl fun i hi => by simp [hi]
          have hB : (∏ i ∈ S \ T, if i ∈ T then u i else 1 - u i) = ∏ i ∈ S \ T, (1 - u i) :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
          rw [hA, hB]; ring
        · have huj : u j = 0 := by
            have := hu j; simp [indicatorVec, hjS] at this; linarith
          rw [huj]
          exact Finset.sum_eq_zero fun T hT => by
            have hjT : j ∉ T := fun h => hjS (Finset.mem_powerset.mp hT h)
            simp [indicatorVec, hjT]
      rw [← hwt_pt]
      exact (convex_convexHull ℝ _).sum_mem hwt_nn hwt_sum fun T hT =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hdown S hSC T (Finset.mem_powerset.mp hT))))
    -- Now scale each `z k` coordinatewise by `α i = y i / x i` (or `0` when `x i = 0`)
    let α : Fin d → ℝ := fun i => if x i = 0 then 0 else y i / x i
    have hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1 := fun i => by
      dsimp [α]; split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hxp : 0 < x i := lt_of_le_of_ne ((hy i).1.trans (hy i).2) (Ne.symm h0)
        exact ⟨div_nonneg (hy i).1 hxp.le, (div_le_one hxp).mpr (hy i).2⟩
    have hy_eq : y = ∑ k, w k • (fun i => α i * z k i) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hxi : x i = ∑ k, w k * z k i := by
        have := congr_fun hsum i; simpa [Finset.sum_apply] using this.symm
      calc y i = α i * x i := by
            dsimp [α]; split_ifs with h0
            · have := hy i; rw [h0] at this; linarith
            · exact (div_mul_cancel₀ _ h0).symm
        _ = α i * ∑ k, w k * z k i := by rw [hxi]
        _ = ∑ k, w k * (α i * z k i) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hy_eq]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hw1 fun k _ => ?_
    obtain ⟨S, hSC, hzk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hz k))
    rw [← hzk]
    refine hbox_sub S hSC (show (fun i => α i * indicatorVec S i) ∈
      {u : Fin d → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ indicatorVec S i} from fun i => ?_)
    have hi0 : 0 ≤ indicatorVec S i := by dsimp [indicatorVec]; split_ifs <;> norm_num
    exact ⟨mul_nonneg (hα i).1 hi0, mul_le_of_le_one_left hi0 (hα i).2⟩
  have hK₀_sing : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ K₀ := fun i => by
    rw [← Sec3ABAux.indicatorVec_singleton]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hsing i)))
  have hK₀ : IsNormalizedAntiBlocking K₀ :=
    Sec3ABAux.isConvexBody_abSlice hd K₀ hK₀_poly.convex hK₀_poly.isCompact.isClosed hK₀_sub
      hK₀_down hK₀_sing
  have hK₀_pres : presentCorners K₀ = C := by
    ext S; simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hSK
      obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hSK
      have hpos : ∃ k, 0 < w k := by
        by_contra hall; push Not at hall
        have h0 : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hw0 k)
        linarith
      obtain ⟨k₀, hk₀⟩ := hpos
      have hext : indicatorVec S ∈ (unitCube d).extremePoints ℝ := by
        rw [unitCube_extremePoints_eq]
        exact ⟨fun i => decide (i ∈ S), by ext i; dsimp [indicatorVec]; by_cases hi : i ∈ S <;> simp [hi]⟩
      have hzk₀ : z k₀ = indicatorVec S := by
        by_cases hw1' : w k₀ = 1
        · have hrest : ∀ k, k ≠ k₀ → w k = 0 := fun k hk => by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {k₀, k}) (t := Finset.univ)
              (Finset.subset_univ _) (fun j _ _ => hw0 j)
            rw [Finset.sum_pair hk.symm] at hle; linarith [hw0 k]
          rw [← hsum]
          calc z k₀ = w k₀ • z k₀ := by rw [hw1', one_smul]
            _ = ∑ k, w k • z k := (Finset.sum_eq_single (f := fun k => w k • z k) k₀
                (fun k _ hk => by rw [hrest k hk, zero_smul])
                (fun h => absurd (Finset.mem_univ k₀) h)).symm
        · have hwlt : w k₀ < 1 := lt_of_le_of_ne
            (by calc w k₀ ≤ ∑ k, w k := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ k₀)
                  _ = 1 := hw1) hw1'
          have h1m : 0 < 1 - w k₀ := sub_pos.mpr hwlt
          let y : Fin d → ℝ := (1 - w k₀)⁻¹ • ∑ k ∈ Finset.univ.erase k₀, w k • z k
          have hyU : y ∈ unitCube d := by
            have hsum_er : ∑ k ∈ Finset.univ.erase k₀, (1 - w k₀)⁻¹ * w k = 1 := by
              rw [← Finset.mul_sum]
              have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k₀)
              have hsub : ∑ k ∈ Finset.univ.erase k₀, w k = 1 - w k₀ := by linarith
              rw [hsub, inv_mul_cancel₀ h1m.ne']
            have hy_eq : y = ∑ k ∈ Finset.univ.erase k₀, ((1 - w k₀)⁻¹ * w k) • z k := by
              dsimp [y]; rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]
            rw [hy_eq]
            exact (unitCube_isConvexBody d).1.sum_mem
              (fun k _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hw0 k)) hsum_er
              (fun k _ => hK₀_sub (subset_convexHull ℝ _ (hz k)))
          have hseg : indicatorVec S ∈ openSegment ℝ (z k₀) y := by
            refine ⟨w k₀, 1 - w k₀, hk₀, h1m, by ring, ?_⟩
            have hsum' := Finset.add_sum_erase Finset.univ (fun k => w k • z k) (Finset.mem_univ k₀)
            dsimp [y]
            rw [← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, hsum', hsum]
          exact hext.2 (hK₀_sub (subset_convexHull ℝ _ (hz k₀))) hyU hseg
      obtain ⟨T, hTC, hTeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hz k₀))
      rw [hzk₀] at hTeq
      have hTS : T = S := by
        ext i; have hi := congr_fun hTeq i
        by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ S <;> simp [indicatorVec, h1, h2] at hi ⊢
      exact hTS ▸ hTC
    · intro hSC
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hSC))
  have hK₀_ill : illuminationNumber K₀ = C.card := by
    have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simp; omega
    have hlow : C.card ≤ illuminationNumber K₀ := hK₀_pres ▸ (lemma_3_1_ab_criterion hd hK₀).2.2.2
    have hup : illuminationNumber K₀ ≤ C.card := by
      rw [← minLights_extremePoints_eq_illuminationNumber hdim hK₀.1.1 hK₀_poly]
      have hext_sub : K₀.extremePoints ℝ ⊆ ((C.image indicatorVec : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
        extremePoints_convexHull_subset
      obtain ⟨p₀, hp₀⟩ := hK₀.1.1.2.2
      let D : Finset (Fin d → ℝ) := (C.image indicatorVec).image fun v => p₀ - v
      have hDcard : D.card ≤ C.card := Finset.card_image_le.trans Finset.card_image_le
      refine (minLights_le_of_illuminatesSet (U := D) fun x hx => ?_).trans hDcard
      have hxmem := hext_sub hx
      refine ⟨p₀ - x, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hxmem), ?_⟩
      have : Nontrivial (Fin d → ℝ) := ⟨⟨0, Pi.single ⟨0, hd⟩ 1, fun h => by
        have := congr_fun h ⟨0, hd⟩; simp at this⟩⟩
      have hxfr := hK₀.1.1.extremePoints_subset_frontier hx
      exact illuminates_sub_of_mem_interior (fun h => hxfr.2 (h ▸ hp₀)) hp₀
    exact le_antisymm hup hlow
  refine ⟨⟨K₀, hK₀, hK₀_pres, hK₀_ill⟩, fun K hK hC => hC ▸ (lemma_3_1_ab_criterion hd hK).2.2.2, ?_⟩
  constructor
  · intro hall A hAmax
    by_contra hAcnot
    have hAC : A ∈ C := (Finset.mem_filter.mp hAmax).1
    have hA_max : ∀ B ∈ C, A ⊆ B → B = A := (Finset.mem_filter.mp hAmax).2
    let R : Finset (Fin d) := Aᶜ
    have hRne : R.Nonempty := by
      by_contra hRempty
      have hReq : Aᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRempty
      rw [hReq] at hAcnot
      exact hAcnot hempty
    have hRcard_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hRne
    let lam : ℝ := 1 - 1 / (2 * (d : ℝ))
    have hlam_pos : 0 < lam := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [lam]; have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlam_lt1 : lam < 1 := by
      have hpos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
      dsimp [lam]; linarith
    let xstar : Fin d → ℝ := fun i => if i ∈ A then 1 else lam
    let boxX : Set (Fin d → ℝ) := {u | ∀ i, 0 ≤ u i ∧ u i ≤ xstar i}
    let K : Set (Fin d → ℝ) := convexHull ℝ (K₀ ∪ boxX)
    have hbox_eq_hull : boxX = convexHull ℝ (((Finset.univ : Finset (Fin d → Bool)).image
        fun b i => if b i then xstar i else 0 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      apply Set.Subset.antisymm
      · intro u hu
        have hxs_pos : ∀ i, 0 < xstar i := fun i => by dsimp [xstar]; split_ifs <;> linarith
        let v : Fin d → ℝ := fun i => u i / xstar i
        have hv : v ∈ unitCube d := fun i =>
          ⟨div_nonneg (hu i).1 (hxs_pos i).le, (div_le_one (hxs_pos i)).mpr (hu i).2⟩
        let sc : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
          { toFun := fun z i => xstar i * z i
            map_add' := fun a b => by ext i; simp [mul_add]
            map_smul' := fun r a => by ext i; simp; ring }
        have hsc_v : sc v = u := by ext i; exact mul_div_cancel₀ _ (hxs_pos i).ne'
        have hv_hull : v ∈ convexHull ℝ (((Finset.univ : Finset (Fin d → Bool)).image
            fun b i => if b i then (1 : ℝ) else 0 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
          have := unitCube_isPolytope d
          obtain ⟨S, hS⟩ := this
          -- directly use `unitCube_extremePoints_eq` + `convexHull_extremePoints`
          have hce := (unitCube_isPolytope d).convexHull_extremePoints
          rw [unitCube_extremePoints_eq] at hce
          have hset : Set.range (fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else 0) =
              (((Finset.univ : Finset (Fin d → Bool)).image fun b i => if b i then (1 : ℝ) else 0 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
            ext z; simp
          rw [← hset, hce]; exact hv
        have himg := sc.toAffineMap.image_convexHull
          (((Finset.univ : Finset (Fin d → Bool)).image fun b i => if b i then (1 : ℝ) else 0 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
        have hu_in : u ∈ sc.toAffineMap '' convexHull ℝ _ := ⟨v, hv_hull, hsc_v⟩
        rw [himg] at hu_in
        have hEqS : sc.toAffineMap '' (((Finset.univ : Finset (Fin d → Bool)).image fun b i => if b i then (1 : ℝ) else 0 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
            (((Finset.univ : Finset (Fin d → Bool)).image fun b i => if b i then xstar i else 0 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
          ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
            exact ⟨b, by ext i; dsimp [sc]; split_ifs <;> ring⟩
          · rintro ⟨b, rfl⟩
            exact ⟨fun i => if b i then 1 else 0, ⟨b, rfl⟩, by ext i; dsimp [sc]; split_ifs <;> ring⟩
        rwa [hEqS] at hu_in
      · refine convexHull_min (fun z hz => ?_) ?_
        · rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨b, _, rfl⟩ := hz
          intro i; dsimp [xstar]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        · rintro x hx y hy a b ha hb hab i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
          calc a * x i + b * y i ≤ a * xstar i + b * xstar i :=
                add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
                  (mul_le_mul_of_nonneg_left (hy i).2 hb)
            _ = xstar i := by rw [← add_mul, hab, one_mul]
    have hKcomp : IsCompact K := by
      let Sfin : Finset (Fin d → ℝ) := (C.image indicatorVec) ∪
        ((Finset.univ : Finset (Fin d → Bool)).image fun b i => if b i then xstar i else 0)
      have hKeq : K = convexHull ℝ (Sfin : Set (Fin d → ℝ)) := by
        apply Set.Subset.antisymm
        · refine convexHull_min (Set.union_subset ?_ ?_) (convex_convexHull ℝ _)
          · exact convexHull_mono (by intro z hz; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hz)))
          · rw [hbox_eq_hull]
            exact convexHull_mono (by intro z hz; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hz)))
        · refine convexHull_min (fun z hz => ?_) (convex_convexHull ℝ _)
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h1 | h2
          · exact subset_convexHull ℝ _ (Or.inl (subset_convexHull ℝ _ (Finset.mem_coe.mpr h1)))
          · exact subset_convexHull ℝ _ (Or.inr (hbox_eq_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr h2)))
      rw [hKeq]; exact Sfin.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hKsub : K ⊆ unitCube d := convexHull_min (Set.union_subset hK₀_sub fun u hu i =>
      ⟨(hu i).1, (hu i).2.trans (by dsimp [xstar]; split_ifs <;> linarith)⟩) (unitCube_isConvexBody d).1
    have hKdown : ∀ x ∈ K, ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ K := by
      intro x hx y hy
      obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
      let α : Fin d → ℝ := fun i => if x i = 0 then 0 else y i / x i
      have hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1 := fun i => by
        dsimp [α]; split_ifs with h0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hxp : 0 < x i := lt_of_le_of_ne ((hy i).1.trans (hy i).2) (Ne.symm h0)
          exact ⟨div_nonneg (hy i).1 hxp.le, (div_le_one hxp).mpr (hy i).2⟩
      have hy_eq : y = ∑ k, w k • (fun i => α i * z k i) := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hxi : x i = ∑ k, w k * z k i := by
          have := congr_fun hsum i; simpa [Finset.sum_apply] using this.symm
        calc y i = α i * x i := by
              dsimp [α]; split_ifs with h0
              · have := hy i; rw [h0] at this; linarith
              · exact (div_mul_cancel₀ _ h0).symm
          _ = α i * ∑ k, w k * z k i := by rw [hxi]
          _ = ∑ k, w k * (α i * z k i) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hy_eq]
      refine (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hw1 fun k _ => ?_
      refine subset_convexHull ℝ _ ?_
      rcases hz k with hz0 | hzb
      · left
        exact hK₀_down (z k) hz0 (fun i => α i * z k i) fun i =>
          ⟨mul_nonneg (hα i).1 (hK₀.1.2.1 _ hz0 i), mul_le_of_le_one_left (hK₀.1.2.1 _ hz0 i) (hα i).2⟩
      · right
        intro i
        exact ⟨mul_nonneg (hα i).1 (hzb i).1, (mul_le_of_le_one_left (hzb i).1 (hα i).2).trans (hzb i).2⟩
    have hKsing : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ K := fun i =>
      subset_convexHull ℝ _ (Or.inl (hK₀_sing i))
    have hK : IsNormalizedAntiBlocking K :=
      Sec3ABAux.isConvexBody_abSlice hd K (convex_convexHull ℝ _) hKcomp.isClosed hKsub hKdown hKsing
    have hK_pres : presentCorners K = C := by
      ext S; simp only [presentCorners, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hSK
        obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hSK
        have hpos : ∃ k, 0 < w k := by
          by_contra hall; push Not at hall
          have h0 : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hw0 k)
          linarith
        obtain ⟨k₀, hk₀⟩ := hpos
        have hext : indicatorVec S ∈ (unitCube d).extremePoints ℝ := by
          rw [unitCube_extremePoints_eq]
          exact ⟨fun i => decide (i ∈ S), by ext i; dsimp [indicatorVec]; by_cases hi : i ∈ S <;> simp [hi]⟩
        have hzk₀ : z k₀ = indicatorVec S := by
          by_cases hw1' : w k₀ = 1
          · have hrest : ∀ k, k ≠ k₀ → w k = 0 := fun k hk => by
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {k₀, k}) (t := Finset.univ)
                (Finset.subset_univ _) (fun j _ _ => hw0 j)
              rw [Finset.sum_pair hk.symm] at hle; linarith [hw0 k]
            rw [← hsum]
            calc z k₀ = w k₀ • z k₀ := by rw [hw1', one_smul]
              _ = ∑ k, w k • z k := (Finset.sum_eq_single (f := fun k => w k • z k) k₀
                  (fun k _ hk => by rw [hrest k hk, zero_smul])
                  (fun h => absurd (Finset.mem_univ k₀) h)).symm
          · have hwlt : w k₀ < 1 := lt_of_le_of_ne
              (by calc w k₀ ≤ ∑ k, w k := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ k₀)
                    _ = 1 := hw1) hw1'
            have h1m : 0 < 1 - w k₀ := sub_pos.mpr hwlt
            let y : Fin d → ℝ := (1 - w k₀)⁻¹ • ∑ k ∈ Finset.univ.erase k₀, w k • z k
            have hyU : y ∈ unitCube d := by
              have hsum_er : ∑ k ∈ Finset.univ.erase k₀, (1 - w k₀)⁻¹ * w k = 1 := by
                rw [← Finset.mul_sum]
                have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k₀)
                have hsub : ∑ k ∈ Finset.univ.erase k₀, w k = 1 - w k₀ := by linarith
                rw [hsub, inv_mul_cancel₀ h1m.ne']
              have hy_eq : y = ∑ k ∈ Finset.univ.erase k₀, ((1 - w k₀)⁻¹ * w k) • z k := by
                dsimp [y]; rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]
              rw [hy_eq]
              exact (unitCube_isConvexBody d).1.sum_mem
                (fun k _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hw0 k)) hsum_er
                (fun k _ => hKsub (subset_convexHull ℝ _ (hz k)))
            have hseg : indicatorVec S ∈ openSegment ℝ (z k₀) y := by
              refine ⟨w k₀, 1 - w k₀, hk₀, h1m, by ring, ?_⟩
              have hsum' := Finset.add_sum_erase Finset.univ (fun k => w k • z k) (Finset.mem_univ k₀)
              dsimp [y]
              rw [← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, hsum', hsum]
            exact hext.2 (hKsub (subset_convexHull ℝ _ (hz k₀))) hyU hseg
        rcases hz k₀ with hz0 | hzb
        · rw [hzk₀] at hz0
          have : S ∈ presentCorners K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩
          rwa [hK₀_pres] at this
        · rw [hzk₀] at hzb
          have hSA : S ⊆ A := fun i hiS => by
            by_contra hiA
            have := (hzb i).2
            simp [indicatorVec, hiS, xstar, hiA] at this
            linarith
          exact hdown A hAC S hSA
      · intro hSC
        refine subset_convexHull ℝ _ (Or.inl ?_)
        have : S ∈ presentCorners K₀ := hK₀_pres.symm ▸ hSC
        exact (Finset.mem_filter.mp this).2
    have hIeq := hall K hK hK_pres
    rw [(lemma_3_1_ab_criterion hd hK).2.2.1] at hIeq
    obtain ⟨F, hFcard, hFserv⟩ := Sec3ABAux.minABSignCover_attained hK
    have hCsubF : C ⊆ F := by
      intro S hSC
      have hSpres : S ∈ presentCorners K := hK_pres.symm ▸ hSC
      have hSK : indicatorVec S ∈ K := (Finset.mem_filter.mp hSpres).2
      obtain ⟨T, hTF, hTsub, hTlt⟩ := hFserv (indicatorVec S) hSK
      rw [Sec3ABAux.posSupport_indicatorVec] at hTsub
      have hTS : T = S := by
        apply Finset.Subset.antisymm hTsub
        intro i hiS; by_contra hiT
        have h1 : dotProduct (Pi.single i (1 : ℝ)) (zeroOut (indicatorVec S) T) = 1 := by
          rw [Sec3ABAux.dotProduct_single_one]; simp [zeroOut, indicatorVec, hiS, hiT]
        linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut (indicatorVec S) T)).2 _
          (Sec3ABAux.single_mem_polarSet hK i)]
      exact hTS ▸ hTF
    have hFeqC : F = C := (Finset.eq_of_subset_of_card_le hCsubF (by omega)).symm
    have hxstarK : xstar ∈ K := subset_convexHull ℝ _ (Or.inr fun i => by
      dsimp [xstar]; split_ifs <;> exact ⟨by linarith, le_rfl⟩)
    obtain ⟨T, hTF, hTsub, hTlt⟩ := hFserv xstar hxstarK
    have hTC : T ∈ C := hFeqC ▸ hTF
    have hAsubT : A ⊆ T := by
      intro i hiA; by_contra hiT
      have h1 : dotProduct (Pi.single i (1 : ℝ)) (zeroOut xstar T) = 1 := by
        rw [Sec3ABAux.dotProduct_single_one]; simp [zeroOut, xstar, hiA, hiT]
      linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut xstar T)).2 _
        (Sec3ABAux.single_mem_polarSet hK i)]
    have hTA : T = A := hA_max T hTC hAsubT
    rw [hTA] at hTlt
    let aR : Fin d → ℝ := (lam * (R.card : ℝ))⁻¹ • indicatorVec R
    have haR_mem : aR ∈ polarSet K := by
      have hden_pos : 0 < lam * (R.card : ℝ) := mul_pos hlam_pos hRcard_pos
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hden_pos.le) (by dsimp [indicatorVec]; split_ifs <;> norm_num), ?_⟩
      intro z hzK
      rw [smul_dotProduct, smul_eq_mul, inv_mul_le_one₀ hden_pos]
      have hconv_le : K ⊆ {w : Fin d → ℝ | dotProduct (indicatorVec R) w ≤ lam * (R.card : ℝ)} := by
        refine convexHull_min ?_ ?_
        · rintro w (hw0 | hwb)
          · have hK0_le : K₀ ⊆ {w : Fin d → ℝ | dotProduct (indicatorVec R) w ≤ lam * (R.card : ℝ)} := by
              refine convexHull_min ?_ ?_
              · intro z hz
                rw [Finset.mem_coe, Finset.mem_image] at hz
                obtain ⟨U, hUC, rfl⟩ := hz
                have hRnotU : ¬ R ⊆ U := fun hsub => hAcnot (hdown U hUC R hsub)
                have hss : R ∩ U ⊂ R := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.inter_subset_left, fun heq => hRnotU (heq ▸ Finset.inter_subset_right)⟩
                have hlt : (R ∩ U).card + 1 ≤ R.card := Finset.card_lt_card hss
                have hdot : dotProduct (indicatorVec R) (indicatorVec U) = ((R ∩ U).card : ℝ) := by
                  simp only [dotProduct, indicatorVec, ite_mul, one_mul, zero_mul,
                    Finset.sum_ite_mem, Finset.univ_inter]
                  simp
                rw [Set.mem_ofPred_eq, hdot]
                have hcast : ((R ∩ U).card : ℝ) + 1 ≤ (R.card : ℝ) := by exact_mod_cast hlt
                have hRd : (R.card : ℝ) ≤ (d : ℝ) := by
                  exact_mod_cast (show R.card ≤ d by simpa using Finset.card_le_univ R)
                have hfrac : (R.card : ℝ) / (2 * (d : ℝ)) ≤ 1 / 2 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                have hcalc : lam * (R.card : ℝ) = (R.card : ℝ) - (R.card : ℝ) / (2 * (d : ℝ)) := by
                  dsimp [lam]; ring
                linarith
              · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
                simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
                rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
                nlinarith
            exact hK0_le hw0
          · simp only [Set.mem_ofPred_eq, dotProduct, indicatorVec]
            calc ∑ i : Fin d, (if i ∈ R then (1 : ℝ) else 0) * w i
                ≤ ∑ i : Fin d, (if i ∈ R then (1 : ℝ) else 0) * xstar i :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwb i).2 (by split_ifs <;> norm_num)
              _ = ∑ i ∈ R, lam := by
                  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
                  exact Finset.sum_congr rfl fun i hi => by
                    simp [xstar, show i ∉ A from Finset.mem_compl.mp hi]
              _ = lam * (R.card : ℝ) := by simp [mul_comm]
        · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
          simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          nlinarith
      exact hconv_le hzK
    have hdot1 : dotProduct aR (zeroOut xstar A) = 1 := by
      rw [smul_dotProduct, smul_eq_mul]
      have hnum : dotProduct (indicatorVec R) (zeroOut xstar A) = lam * (R.card : ℝ) := by
        simp only [dotProduct, indicatorVec, zeroOut, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter]
        calc ∑ i ∈ R, (if i ∈ A then (0 : ℝ) else xstar i)
            = ∑ _i ∈ R, lam := Finset.sum_congr rfl fun i hi => by
                have hiA : i ∉ A := Finset.mem_compl.mp hi
                simp [xstar, hiA]
          _ = lam * (R.card : ℝ) := by simp [mul_comm]
      rw [hnum, inv_mul_cancel₀ (mul_pos hlam_pos hRcard_pos).ne']
    linarith [(Sec3ABAux.polarGauge_attained hK (zeroOut xstar A)).2 aR haR_mem]
  · intro hcompl K hK hC
    apply le_antisymm _ (hC ▸ (lemma_3_1_ab_criterion hd hK).2.2.2)
    rw [(lemma_3_1_ab_criterion hd hK).2.2.1, ← hC]
    refine Sec3ABAux.minABSignCover_le_of_serves (F := presentCorners K) fun x hxK => ?_
    let S := posSupport x
    let J := Finset.univ.filter fun i : Fin d => x i = 1
    have hJC : J ∈ C := hC ▸ Sec3ABAux.onesSet_mem_presentCorners hK hxK
    let SupJ := C.filter fun A => J ⊆ A
    obtain ⟨A, hASup, hAmax⟩ := SupJ.exists_max_image Finset.card
      ⟨J, Finset.mem_filter.mpr ⟨hJC, subset_rfl⟩⟩
    have hAC : A ∈ C := (Finset.mem_filter.mp hASup).1
    have hJA : J ⊆ A := (Finset.mem_filter.mp hASup).2
    have hA_mem_max : A ∈ maxMembers C := by
      refine Finset.mem_filter.mpr ⟨hAC, fun B hBC hAB => ?_⟩
      have hBSup : B ∈ SupJ := Finset.mem_filter.mpr ⟨hBC, hJA.trans hAB⟩
      have hle := hAmax B hBSup
      exact (Finset.eq_of_subset_of_card_le hAB hle).symm
    have hAcC : Aᶜ ∈ C := hcompl A hA_mem_max
    let R := S \ A
    have hRC : R ∈ presentCorners K := by
      rw [hC]
      exact hdown Aᶜ hAcC R fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    have hTC : S \ R ∈ presentCorners K := by
      rw [hC]
      exact hdown A hAC (S \ R) fun i hi => by
        by_contra hiA
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hiA⟩)
    refine ⟨S \ R, hTC, Sec3ABAux.abSignServes_of_present_sdiff hK hxK Finset.sdiff_subset ?_ hRC⟩
    intro i hi
    have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
    exact lt_of_le_of_ne (Sec3ABAux.subset_unitCube_of_normAB hK hxK i).2
      fun h1 => hiA (hJA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))

end

end CubeIllumination
