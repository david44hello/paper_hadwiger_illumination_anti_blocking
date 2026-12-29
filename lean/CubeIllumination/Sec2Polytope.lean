-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Sec2Digraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Section 2 (Geometry): Combinatorial Cubes, Dichotomy, and Theorem 1.1

Proves:
- Lemma 2.1 (`lemma_2_1_dichotomy`): for a combinatorial `d`-cube `P` (`d ≥ 2`), either
  `I(P) ≤ 2^(d - 1)` or `P` admits an affine normal form `(1)` with opposite facet pairs.
- Lemma 2.2(1) (`lemma_2_2_cube_cover`): for a combinatorial `d`-cube `P` in normal form `(1)`,
  `I(P) = minDirSubsetCover (arrowOf c)`.
- Characterization of `I(P) = 3 * 2^(d - 2)` as affine products of a non-parallelogram
  quadrilateral with `[0, 1]^(d - 2)`.
- Complete Theorem 1.1 (`theorem_1_1_combinatorial_cubes`).
-/

open Set Finset
open scoped BigOperators Classical

@[expose] public section

namespace CubeIllumination

/-! ### Private Algebraic, Affine, and Convexity Helpers -/

private def stdVec {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun k => if k = i then 1 else 0

private lemma stdVec_self {d : ℕ} (i : Fin d) : stdVec i i = 1 := by
  simp [stdVec]

private lemma stdVec_ne {d : ℕ} {i k : Fin d} (h : k ≠ i) : stdVec i k = 0 := by
  simp [stdVec, h]

private lemma vec_eq_sum_stdVec {d : ℕ} (x : Fin d → ℝ) :
    x = ∑ i : Fin d, x i • stdVec i := by
  ext k
  simp [stdVec, Finset.sum_apply]

private lemma linearMap_eq_sum_stdVec {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) :
    L x = ∑ i : Fin d, x i * L (stdVec i) := by
  conv_lhs => rw [vec_eq_sum_stdVec x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma norm_stdVec_le_one {d : ℕ} (i : Fin d) : ‖stdVec i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  by_cases hj : j = i
  · subst hj; simp [stdVec]
  · simp [stdVec, hj]

private lemma norm_smul_stdVec_lt {d : ℕ} (i : Fin d) {r : ℝ} (hr : 0 < r) :
    ‖(r / 2) • stdVec i‖ < r := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h1 := norm_stdVec_le_one i
  nlinarith

private lemma vec2_zero {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
private lemma vec2_one {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl
private lemma vec2_mk0 {α : Type*} (a b : α) (h : 0 < 2) : (![a, b] : Fin 2 → α) ⟨0, h⟩ = a := rfl
private lemma vec2_mk1 {α : Type*} (a b : α) (h : 1 < 2) : (![a, b] : Fin 2 → α) ⟨1, h⟩ = b := rfl

private lemma fin2_eq_zero_or_one (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

private lemma mem_interior_ball_iff {E : Type*} [PseudoMetricSpace E] {s : Set E} {x : E} :
    x ∈ interior s ↔ ∃ r > 0, Metric.ball x r ⊆ s := by
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    exact ⟨r, hr, hball.trans interior_subset⟩
  · rintro ⟨r, hr, hball⟩
    exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr)

private lemma finrank_fin_fun_real (d : ℕ) : Module.finrank ℝ (Fin d → ℝ) = d := by
  rw [Module.finrank_pi, Fintype.card_fin]

private def flipBit {d : ℕ} (i : Fin d) (s : Fin d → Bool) : Fin d → Bool :=
  fun k => if k = i then !s i else s k

private lemma flipBit_self {d : ℕ} (i : Fin d) (s : Fin d → Bool) :
    flipBit i s i = !s i := by
  simp [flipBit]

private lemma flipBit_ne {d : ℕ} {i k : Fin d} (h : k ≠ i) (s : Fin d → Bool) :
    flipBit i s k = s k := by
  simp [flipBit, h]

private lemma flipBit_involutive {d : ℕ} (i : Fin d) (s : Fin d → Bool) :
    flipBit i (flipBit i s) = s := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [flipBit]
  · simp [flipBit, hk]

private lemma flipBit_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (s : Fin d → Bool) :
    flipBit i (flipBit j s) = flipBit j (flipBit i s) := by
  ext k
  by_cases h1 : k = i
  · subst h1; simp [flipBit, hij]
  · by_cases h2 : k = j
    · subst h2; simp [flipBit, h1]
    · simp [flipBit, h1, h2]

private def mkAffine {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (c : F) : E →ᵃ[ℝ] F where
  toFun x := L x + c
  linear := L
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

private def mkAffineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) (c : F) : E ≃ᵃ[ℝ] F where
  toFun x := L x + c
  invFun y := L.symm (y - c)
  left_inv x := by simp
  right_inv y := by simp
  linear := L
  map_vadd' p v := by
    change L (v + p) + c = L v + (L p + c)
    rw [map_add, add_assoc]

private lemma affineMap_apply_add {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E →ᵃ[ℝ] F) (x v : E) :
    φ (x + v) = φ x + φ.linear v := by
  have h := φ.map_vadd x v
  simp only [vadd_eq_add] at h
  rw [add_comm x v, h, add_comm]

private lemma affineMap_apply_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E →ᵃ[ℝ] F) (x : E) :
    φ x = φ.linear x + φ 0 := by
  have h := φ.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private lemma affineMap_apply_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) (x y : E) :
    φ x - φ y = φ.linear (x - y) := by
  have h := affineMap_apply_add φ y (x - y)
  rw [add_sub_cancel] at h
  linarith

private lemma affineMap_comb {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) {x y : E} {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  rw [affineMap_apply_eq, affineMap_apply_eq f x, affineMap_apply_eq f y]
  rw [map_add, map_smul, map_smul, smul_add, smul_add]
  have h0 : a • f 0 + b • f 0 = f 0 := by
    rw [← add_smul, hab, one_smul]
  calc
    a • f.linear x + b • f.linear y + f 0
        = a • f.linear x + b • f.linear y + (a • f 0 + b • f 0) := by rw [h0]
    _ = (a • f.linear x + a • f 0) + (b • f.linear y + b • f 0) := by abel

private lemma affineEquiv_apply_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (Φ : E ≃ᵃ[ℝ] F) (x : E) :
    Φ x = Φ.linear x + Φ 0 :=
  affineMap_apply_eq Φ.toAffineMap x

private lemma affineEquiv_comb {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (Φ : E ≃ᵃ[ℝ] F) {x y : E} {a b : ℝ} (hab : a + b = 1) :
    Φ (a • x + b • y) = a • Φ x + b • Φ y :=
  affineMap_comb Φ.toAffineMap hab

private lemma affineMap_avg {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) (s : Finset ι) (hs : s.Nonempty) (f : ι → E) :
    φ (((s.card : ℝ)⁻¹) • ∑ i ∈ s, f i) = (s.card : ℝ)⁻¹ * ∑ i ∈ s, φ (f i) := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  rw [affineMap_apply_eq, map_smul, map_sum, smul_eq_mul]
  have hsum : ∑ i ∈ s, φ (f i) = (∑ i ∈ s, φ.linear (f i)) + (s.card : ℝ) * φ 0 := by
    calc ∑ i ∈ s, φ (f i)
        = ∑ i ∈ s, (φ.linear (f i) + φ 0) :=
            Finset.sum_congr rfl fun i _ => affineMap_apply_eq φ (f i)
      _ = (∑ i ∈ s, φ.linear (f i)) + ∑ _i ∈ s, φ 0 := Finset.sum_add_distrib
      _ = (∑ i ∈ s, φ.linear (f i)) + (s.card : ℝ) * φ 0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_add, inv_mul_cancel_left₀ hcard]

private lemma affineMap_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →ᵃ[ℝ] F) : Continuous φ := by
  have h : (φ : E → F) = fun x => φ.linear x + φ 0 := by
    ext x; exact affineMap_apply_eq φ x
  rw [h]
  exact φ.linear.continuous_of_finiteDimensional.add continuous_const

private lemma convex_affineMap_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | φ x ≤ c} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_setOf_eq] at hx hy ⊢
  rw [affineMap_comb φ hab]
  simp only [smul_eq_mul]
  calc a * φ x + b * φ y ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * c := (add_mul a b c).symm
    _ = c := by rw [hab, one_mul]

private lemma convex_affineMap_ge {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | c ≤ φ x} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_setOf_eq] at hx hy ⊢
  rw [affineMap_comb φ hab]
  simp only [smul_eq_mul]
  calc c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := add_mul a b c
    _ ≤ a * φ x + b * φ y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_affineMap_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ᵃ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | φ x = c} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_setOf_eq] at hx hy ⊢
  rw [affineMap_comb φ hab]
  simp only [smul_eq_mul]
  rw [hx, hy, ← add_mul, hab, one_mul]

private lemma affineMap_image_convexHull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (s : Set E) :
    f '' convexHull ℝ s = convexHull ℝ (f '' s) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hpre : Convex ℝ (f ⁻¹' convexHull ℝ (f '' s)) := by
      intro u hu v hv a b ha hb hab
      change f (a • u + b • v) ∈ convexHull ℝ (f '' s)
      rw [affineMap_comb f hab]
      exact convex_convexHull ℝ (f '' s) hu hv ha hb hab
    have hsub : s ⊆ f ⁻¹' convexHull ℝ (f '' s) := fun y hy =>
      subset_convexHull ℝ (f '' s) ⟨y, hy, rfl⟩
    exact convexHull_min hsub hpre hx
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, subset_convexHull ℝ s hy, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
      refine ⟨a • u + b • v, convex_convexHull ℝ s hu hv ha hb hab, ?_⟩
      exact affineMap_comb f hab

private lemma isPolytope_affineEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsPolytope K) (Φ : E ≃ᵃ[ℝ] F) :
    IsPolytope (Φ '' K) := by
  obtain ⟨S, rfl⟩ := hK
  refine ⟨S.image Φ, ?_⟩
  rw [Finset.coe_image]
  exact affineMap_image_convexHull Φ.toAffineMap (S : Set E)

private lemma extremePoint_of_strict_max {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {v : E} (hv : v ∈ K) (φ : E →ᵃ[ℝ] ℝ)
    (hmax : ∀ x ∈ K, x ≠ v → φ x < φ v) :
    v ∈ K.extremePoints ℝ := by
  refine ⟨hv, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have h1 : φ x₁ ≤ φ v := by
    by_cases h : x₁ = v
    · rw [h]
    · exact le_of_lt (hmax x₁ hx₁ h)
  have h2 : φ x₂ ≤ φ v := by
    by_cases h : x₂ = v
    · rw [h]
    · exact le_of_lt (hmax x₂ hx₂ h)
  have heq : a * φ x₁ + b * φ x₂ = φ v := by
    have := congrArg φ hcomb
    rw [affineMap_comb φ hab] at this
    simpa [smul_eq_mul] using this
  by_contra hne
  have hlt := hmax x₁ hx₁ hne
  have hstrict : a * φ x₁ + b * φ x₂ < a * φ v + b * φ v :=
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha) (mul_le_mul_of_nonneg_left h2 (le_of_lt hb))
  have hsum : a * φ v + b * φ v = φ v := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convex_diff_extremePoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hconv : Convex ℝ P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    Convex ℝ (P \ {v}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
  intro heq
  rw [Set.mem_singleton_iff] at heq
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_smul, one_smul, zero_add] at heq
    exact hy.2 heq
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [ha1, hb0, zero_smul, one_smul, add_zero] at heq
      exact hx.2 heq
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hseg : v ∈ openSegment ℝ x y := ⟨a, b, ha_pos, hb_pos, hab, heq⟩
      exact hx.2 (hv.2 hx.1 hy.1 hseg)

private lemma extremePoints_affineEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (Φ : E ≃ᵃ[ℝ] F) (K : Set E) :
    (Φ '' K).extremePoints ℝ = Φ '' (K.extremePoints ℝ) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hyext⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg : Φ x ∈ openSegment ℝ (Φ x₁) (Φ x₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← affineEquiv_comb Φ hab, hcomb]
    have h1 := hyext ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hseg
    exact Φ.injective h1
  · rintro ⟨x, ⟨hx, hxext⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb' : a • x₁ + b • x₂ = x := by
      apply Φ.injective
      rw [affineEquiv_comb Φ hab]
      exact hcomb
    have h1 := hxext hx₁ hx₂ ⟨a, b, ha, hb, hab, hcomb'⟩
    exact congrArg Φ h1

/-! ### Exposed Faces, Affine Dimension, and Combinatorial Cube Face Lattice -/

private lemma isExposedFace_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) : IsExposedFace K ∅ := by
  refine ⟨Set.empty_subset K, mkAffine 0 1, ?_, ?_⟩
  · intro x _; simp [mkAffine]
  · ext x; simp [mkAffine]

private lemma isExposedFace_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) : IsExposedFace K K := by
  refine ⟨Set.Subset.rfl, mkAffine 0 0, ?_, ?_⟩
  · intro x _; simp [mkAffine]
  · ext x; simp [mkAffine]

private lemma isExposedFace_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K F G : Set E} (hF : IsExposedFace K F) (hG : IsExposedFace K G) :
    IsExposedFace K (F ∩ G) := by
  rcases hF with ⟨hFK, φ, hφ_nn, hF_eq⟩
  rcases hG with ⟨hGK, ψ, hψ_nn, hG_eq⟩
  refine ⟨Set.inter_subset_left.trans hFK, mkAffine (φ.linear + ψ.linear) (φ 0 + ψ 0), ?_, ?_⟩
  · intro x hx
    have h1 := hφ_nn x hx
    have h2 := hψ_nn x hx
    change (φ.linear x + ψ.linear x) + (φ 0 + ψ 0) ≥ 0
    have e1 := affineMap_apply_eq φ x
    have e2 := affineMap_apply_eq ψ x
    linarith
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    have e1 := affineMap_apply_eq φ x
    have e2 := affineMap_apply_eq ψ x
    constructor
    · rintro ⟨hxF, hxG⟩
      rw [hF_eq] at hxF; rw [hG_eq] at hxG
      refine ⟨hxF.1, ?_⟩
      change (φ.linear x + ψ.linear x) + (φ 0 + ψ 0) = 0
      linarith [hxF.2, hxG.2]
    · rintro ⟨hxK, hsum⟩
      change (φ.linear x + ψ.linear x) + (φ 0 + ψ 0) = 0 at hsum
      have h1 := hφ_nn x hxK
      have h2 := hψ_nn x hxK
      rw [hF_eq, hG_eq]
      exact ⟨⟨hxK, by linarith⟩, ⟨hxK, by linarith⟩⟩

private lemma isExposedFace_iInter {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Nonempty ι] {K : Set E} {F : ι → Set E}
    (hF : ∀ i, IsExposedFace K (F i)) :
    IsExposedFace K (⋂ i, F i) := by
  choose hFK φ hφ_nn hF_eq using hF
  have hsub : (⋂ i, F i) ⊆ K :=
    (Set.iInter_subset F (Classical.arbitrary ι)).trans (hFK _)
  let ψ : E →ᵃ[ℝ] ℝ := mkAffine (∑ i : ι, (φ i).linear) (∑ i : ι, φ i 0)
  have hψ_val : ∀ x, ψ x = ∑ i : ι, φ i x := fun x => by
    change (∑ i : ι, (φ i).linear) x + ∑ i : ι, φ i 0 = ∑ i : ι, φ i x
    rw [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (affineMap_apply_eq (φ i) x).symm
  refine ⟨hsub, ψ, ?_, ?_⟩
  · intro x hx
    rw [hψ_val]
    exact Finset.sum_nonneg fun i _ => hφ_nn i x hx
  · ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rw [hψ_val]
    constructor
    · intro hx
      have hxK : x ∈ K := hFK (Classical.arbitrary ι) (hx _)
      refine ⟨hxK, Finset.sum_eq_zero fun i _ => ?_⟩
      have hi := hx i
      rw [hF_eq i] at hi
      exact hi.2
    · rintro ⟨hxK, hsum⟩ i
      rw [hF_eq i]
      refine ⟨hxK, ?_⟩
      have hle : φ i x ≤ ∑ j : ι, φ j x :=
        Finset.single_le_sum (fun j _ => hφ_nn j x hxK) (Finset.mem_univ i)
      linarith [hφ_nn i x hxK]

private lemma isExposedFace_affineEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K S : Set E} (Φ : E ≃ᵃ[ℝ] F)
    (hS : IsExposedFace K S) : IsExposedFace (Φ '' K) (Φ '' S) := by
  rcases hS with ⟨hSK, φ, hφ_nn, hS_eq⟩
  let ψ : F →ᵃ[ℝ] ℝ := mkAffine (φ.linear.comp Φ.symm.linear.toLinearMap) (φ (Φ.symm 0))
  have hψ_val : ∀ y, ψ y = φ (Φ.symm y) := fun y => by
    change φ.linear (Φ.symm.linear y) + φ (Φ.symm 0) = φ (Φ.symm y)
    have h1 := affineEquiv_apply_eq Φ.symm y
    have h2 := affineMap_apply_add φ (Φ.symm 0) (Φ.symm.linear y)
    rw [add_comm (Φ.symm 0)] at h2
    rw [h1, h2]
    ring
  refine ⟨Set.image_mono hSK, ψ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hψ_val, Φ.symm_apply_apply]
    exact hφ_nn x hx
  · ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      rw [hS_eq] at hxS
      refine ⟨⟨x, hxS.1, rfl⟩, ?_⟩
      rw [hψ_val, Φ.symm_apply_apply]
      exact hxS.2
    · rintro ⟨⟨x, hxK, rfl⟩, h0⟩
      rw [hψ_val, Φ.symm_apply_apply] at h0
      refine ⟨x, ?_, rfl⟩
      rw [hS_eq]
      exact ⟨hxK, h0⟩

private def isExposedFace_affineEquiv_orderIso {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃ᵃ[ℝ] F) (K : Set E) :
    {S : Set E // IsExposedFace K S} ≃o {T : Set F // IsExposedFace (Φ '' K) T} where
  toFun S := ⟨Φ '' S.1, isExposedFace_affineEquiv Φ S.2⟩
  invFun T := ⟨Φ.symm '' T.1, by
    have h := isExposedFace_affineEquiv Φ.symm T.2
    have hK : Φ.symm '' (Φ '' K) = K := by
      ext x; simp
    rwa [hK] at h⟩
  left_inv S := by
    apply Subtype.ext
    ext x; simp
  right_inv T := by
    apply Subtype.ext
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [Φ.apply_symm_apply]
    · intro hy
      exact ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.apply_symm_apply y⟩
  map_rel_iff' {S₁ S₂} := by
    change Φ '' S₁.1 ⊆ Φ '' S₂.1 ↔ S₁.1 ⊆ S₂.1
    exact Set.image_subset_image_iff Φ.injective

private lemma isCombinatorialCube_affineEquiv {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : IsCombinatorialCube P) (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) :
    IsCombinatorialCube (Φ '' P) := by
  rcases hP with ⟨hPoly, hBody, ⟨e⟩⟩
  refine ⟨isPolytope_affineEquiv hPoly Φ, hBody.affineEquiv Φ, ?_⟩
  exact ⟨(isExposedFace_affineEquiv_orderIso Φ P).symm.trans e⟩

private lemma affineDim_affineEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃ᵃ[ℝ] F) (S : Set E) :
    affineDim (Φ '' S) = affineDim S := by
  unfold affineDim
  have hmap : vectorSpan ℝ (Φ '' S) = (vectorSpan ℝ S).map Φ.linear.toLinearMap := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro u ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hsub : Φ x -ᵥ Φ y = Φ.linear (x -ᵥ y) := by
        simp only [vsub_eq_sub]
        have h1 := affineEquiv_apply_eq Φ x
        have h2 := affineEquiv_apply_eq Φ y
        rw [h1, h2, map_sub]
        abel
      dsimp only
      rw [hsub]
      exact ⟨x -ᵥ y, vsub_mem_vectorSpan ℝ hx hy, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro u ⟨x, hx, y, hy, rfl⟩
      change Φ.linear (x -ᵥ y) ∈ vectorSpan ℝ (Φ '' S)
      have hsub : Φ.linear (x -ᵥ y) = Φ x -ᵥ Φ y := by
        simp only [vsub_eq_sub]
        have h1 := affineEquiv_apply_eq Φ x
        have h2 := affineEquiv_apply_eq Φ y
        rw [h1, h2, map_sub]
        abel
      rw [hsub]
      exact vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [hmap]
  exact (Submodule.equivMapOfInjective Φ.linear.toLinearMap Φ.linear.injective
    (vectorSpan ℝ S)).finrank_eq.symm

private lemma isFacet_affineEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K S : Set E} (Φ : E ≃ᵃ[ℝ] F)
    (hS : IsFacet K S) : IsFacet (Φ '' K) (Φ '' S) := by
  rcases hS with ⟨hexp, hne, hneq, hdim⟩
  refine ⟨isExposedFace_affineEquiv Φ hexp, hne.image Φ, ?_, ?_⟩
  · intro heq
    exact hneq ((Set.image_eq_image Φ.injective).mp heq)
  · rw [affineDim_affineEquiv, affineDim_affineEquiv]
    exact hdim

private lemma affineDim_eq_of_isConvexBody {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) : affineDim P = d := by
  unfold affineDim
  obtain ⟨x₀, hx₀⟩ := hP.interior_nonempty
  rw [mem_interior_ball_iff] at hx₀
  obtain ⟨r, hr, hball⟩ := hx₀
  have hx₀P : x₀ ∈ P := hball (Metric.mem_ball_self hr)
  have htop : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [vec_eq_sum_stdVec w]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hmem : x₀ + (r / 2) • stdVec i ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact norm_smul_stdVec_lt i hr
    have hv : (r / 2) • stdVec i ∈ vectorSpan ℝ P := by
      have h1 := vsub_mem_vectorSpan ℝ hmem hx₀P
      simpa [vsub_eq_sub] using h1
    have hinv := Submodule.smul_mem (vectorSpan ℝ P) ((r / 2)⁻¹) hv
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at hinv
    exact hinv
  rw [htop, Submodule.topEquiv.finrank_eq, finrank_fin_fun_real]

private lemma affineDim_lt_of_ssubset_exposedFace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P F G : Set E} (hF : IsExposedFace P F) (hFne : F.Nonempty)
    (hG : IsExposedFace P G) (hFG : F ⊂ G) :
    affineDim F < affineDim G := by
  have hle : vectorSpan ℝ F ≤ vectorSpan ℝ G := vectorSpan_mono ℝ hFG.subset
  have hdim_le : affineDim F ≤ affineDim G := Submodule.finrank_mono hle
  by_contra hnot
  have hdim_eq : affineDim F = affineDim G := by omega
  have hvec_eq : vectorSpan ℝ F = vectorSpan ℝ G :=
    Submodule.eq_of_le_of_finrank_eq hle hdim_eq
  rcases hF with ⟨_, φ, _, hF_eq⟩
  have hker : vectorSpan ℝ F ≤ LinearMap.ker φ.linear := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro u ⟨a, ha, b, hb, rfl⟩
    change φ.linear (a -ᵥ b) = 0
    rw [vsub_eq_sub, ← affineMap_apply_sub]
    rw [hF_eq] at ha hb
    linarith [ha.2, hb.2]
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀_zero : φ x₀ = 0 := by rw [hF_eq] at hx₀; exact hx₀.2
  have hnot_sub : ¬ G ⊆ F := hFG.2
  rw [Set.not_subset] at hnot_sub
  obtain ⟨y, hyG, hyF⟩ := hnot_sub
  have hy_sub : y - x₀ ∈ vectorSpan ℝ F := by
    rw [hvec_eq]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyG (hFG.subset hx₀)
  have hlin0 : φ.linear (y - x₀) = 0 := hker hy_sub
  have hy0 : φ y = 0 := by
    have := affineMap_apply_sub φ y x₀
    linarith
  have hyP : y ∈ P := hG.1 hyG
  apply hyF
  rw [hF_eq]
  exact ⟨hyP, hy0⟩

private lemma exists_extremePoint_mem_exposedFace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P F : Set E} (hP : IsConvexBody P) (hF : IsExposedFace P F) (hFne : F.Nonempty) :
    ∃ v ∈ F, v ∈ P.extremePoints ℝ := by
  rcases hF with ⟨hFP, φ, hφ_nn, hF_eq⟩
  have hF_conv : Convex ℝ F := by
    rw [hF_eq]
    exact hP.convex.inter (convex_affineMap_eq φ 0)
  have hF_closed : IsClosed F := by
    rw [hF_eq]
    exact hP.isClosed.inter (isClosed_eq (affineMap_continuous φ) continuous_const)
  have hF_compact : IsCompact F := hP.isCompact.of_isClosed_subset hF_closed hFP
  have hkm := closure_convexHull_extremePoints hF_compact hF_conv
  have hext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, convexHull_empty, closure_empty] at hkm
    exact hFne.ne_empty hkm.symm
  obtain ⟨v, hv⟩ := hext_ne
  refine ⟨v, hv.1, hFP hv.1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have hv0 : φ v = 0 := by
    have := hv.1; rw [hF_eq] at this; exact this.2
  have hcomb_φ : a * φ x₁ + b * φ x₂ = 0 := by
    have := congrArg φ hcomb
    rw [affineMap_comb φ hab, hv0] at this
    simpa [smul_eq_mul] using this
  have h1_nn := hφ_nn x₁ hx₁
  have h2_nn := hφ_nn x₂ hx₂
  have hx₁F : x₁ ∈ F := by rw [hF_eq]; exact ⟨hx₁, by nlinarith⟩
  have hx₂F : x₂ ∈ F := by rw [hF_eq]; exact ⟨hx₂, by nlinarith⟩
  exact hv.2 hx₁F hx₂F ⟨a, b, ha, hb, hab, hcomb⟩

private lemma isExposedFace_singleton_iff_extremePoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsConvexBody P) (hPoly : IsPolytope P) {v : E} :
    IsExposedFace P {v} ↔ v ∈ P.extremePoints ℝ := by
  constructor
  · rintro ⟨hvsub, φ, hφ_nn, hseq⟩
    have hvP : v ∈ P := hvsub rfl
    have hv0 : φ v = 0 := by
      have : v ∈ ({v} : Set E) := rfl
      rw [hseq] at this; exact this.2
    refine ⟨hvP, ?_⟩
    intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb_φ : a * φ x₁ + b * φ x₂ = 0 := by
      have := congrArg φ hcomb
      rw [affineMap_comb φ hab, hv0] at this
      simpa [smul_eq_mul] using this
    have h1 : φ x₁ = 0 := by nlinarith [hφ_nn x₁ hx₁, hφ_nn x₂ hx₂]
    have h2 : φ x₂ = 0 := by nlinarith [hφ_nn x₁ hx₁, hφ_nn x₂ hx₂]
    have hx₁v : x₁ ∈ ({v} : Set E) := by rw [hseq]; exact ⟨hx₁, h1⟩
    exact Set.mem_singleton_iff.mp hx₁v
  · intro hv
    have hvP : v ∈ P := hv.1
    let S := P.extremePoints ℝ \ {v}
    let T := convexHull ℝ S
    by_cases hT : T.Nonempty
    · have hS_fin : S.Finite := hPoly.extremePoints_finite.diff
      have hT_poly : IsPolytope T := ⟨hS_fin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
      have hT_compact : IsCompact T := hT_poly.isCompact
      have hT_closed : IsClosed T := hT_compact.isClosed
      have hT_conv : Convex ℝ T := convex_convexHull ℝ S
      have hv_not_T : v ∉ T := by
        have hsub : T ⊆ P \ {v} :=
          convexHull_min (fun x hx => ⟨hx.1.1, hx.2⟩) (convex_diff_extremePoint hP.convex hv)
        intro hmem
        exact (hsub hmem).2 rfl
      obtain ⟨f, u, hfv, hfu⟩ := geometric_hahn_banach_point_closed hT_conv hT_closed hv_not_T
      let φ : E →ᵃ[ℝ] ℝ := mkAffine f.toLinearMap (-f v)
      have hφ_val : ∀ x, φ x = f x - f v := fun x => by
        change f x + (-f v) = f x - f v; ring
      let C : Set E := {z | ∃ y ∈ T, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - t) • v + t • y}
      have hC_conv : Convex ℝ C := by
        rintro _ ⟨y₁, hy₁, t₁, ht₁, rfl⟩ _ ⟨y₂, hy₂, t₂, ht₂, rfl⟩ a b ha hb hab
        let t := a * t₁ + b * t₂
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
        by_cases ht0 : t = 0
        · obtain ⟨y₀, hy₀⟩ := hT
          refine ⟨y₀, hy₀, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩
          have hat1 : a * t₁ = 0 := by nlinarith [ht₁.1, ht₂.1]
          have hbt2 : b * t₂ = 0 := by nlinarith [ht₁.1, ht₂.1]
          have h1 : a • ((1 - t₁) • v + t₁ • y₁) + b • ((1 - t₂) • v + t₂ • y₂) = v := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
              hat1, hbt2, zero_smul, zero_smul, add_zero, add_zero, ← add_smul]
            have : a * (1 - t₁) + b * (1 - t₂) = 1 := by linarith
            rw [this, one_smul]
          simpa using h1
        · have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 (Ne.symm ht0)
          let y := (a * t₁ / t) • y₁ + (b * t₂ / t) • y₂
          have hyT : y ∈ T := by
            refine hT_conv hy₁ hy₂ ?_ ?_ ?_
            · exact div_nonneg (mul_nonneg ha ht₁.1) ht_mem.1
            · exact div_nonneg (mul_nonneg hb ht₂.1) ht_mem.1
            · rw [← add_div]; exact div_self ht0
          refine ⟨y, hyT, t, ht_mem, ?_⟩
          have hty : t • y = (a * t₁) • y₁ + (b * t₂) • y₂ := by
            simp only [y, smul_add, smul_smul]
            rw [mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0]
          rw [hty]
          have hcoeff : a * (1 - t₁) + b * (1 - t₂) = 1 - t := by linarith
          calc a • ((1 - t₁) • v + t₁ • y₁) + b • ((1 - t₂) • v + t₂ • y₂)
              = (a * (1 - t₁) + b * (1 - t₂)) • v + ((a * t₁) • y₁ + (b * t₂) • y₂) := by
                  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul]
                  abel
            _ = (1 - t) • v + ((a * t₁) • y₁ + (b * t₂) • y₂) := by rw [hcoeff]
      have hP_sub_C : P ⊆ C := by
        rw [← hPoly.convexHull_extremePoints]
        refine convexHull_min ?_ hC_conv
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          obtain ⟨y₀, hy₀⟩ := hT
          exact ⟨y₀, hy₀, 0, ⟨le_refl _, zero_le_one⟩, by simp⟩
        · exact ⟨w, subset_convexHull ℝ S ⟨hw, hwv⟩, 1, ⟨zero_le_one, le_refl _⟩, by simp⟩
      refine ⟨Set.singleton_subset_iff.mpr hvP, φ, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hyT, t, ht, rfl⟩ := hP_sub_C hx
        rw [hφ_val, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hyu := hfu y hyT
        nlinarith [ht.1, ht.2]
      · ext x
        simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
        constructor
        · rintro rfl; exact ⟨hvP, by rw [hφ_val]; ring⟩
        · rintro ⟨hxP, h0⟩
          obtain ⟨y, hyT, t, ht, rfl⟩ := hP_sub_C hxP
          rw [hφ_val, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
          have hyu := hfu y hyT
          have ht0 : t = 0 := by nlinarith [ht.1, ht.2]
          simp [ht0]
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      have hS_empty : S = ∅ := by
        ext x; constructor
        · intro hx; have hmem : x ∈ T := subset_convexHull ℝ S hx; rw [hT] at hmem; exact hmem
        · intro hx; exact False.elim hx
      have hP_eq : P = {v} := by
        rw [← hPoly.convexHull_extremePoints]
        have hext : P.extremePoints ℝ = {v} := by
          ext x; constructor
          · intro hx
            by_contra hne
            have : x ∈ S := ⟨hx, hne⟩
            rw [hS_empty] at this; exact this
          · rintro rfl; exact hv
        rw [hext, convexHull_singleton]
      rw [← hP_eq]
      exact isExposedFace_self P

/-! ### Face Lattice of `unitCube d` -/

private def unitSubcube {d : ℕ} (m : Fin d → Option Bool) : Set (Fin d → ℝ) :=
  {x ∈ unitCube d | ∀ i, (m i = some false → x i = 0) ∧ (m i = some true → x i = 1)}

private def unitSubcubeSample {d : ℕ} (m : Fin d → Option Bool) : Fin d → ℝ :=
  fun i => match m i with
    | some true => 1
    | _ => 0

private lemma unitSubcubeSample_mem {d : ℕ} (m : Fin d → Option Bool) :
    unitSubcubeSample m ∈ unitSubcube m := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · cases h : m i with
    | none => simp [unitSubcubeSample, h]
    | some b => cases b <;> simp [unitSubcubeSample, h]
  · constructor <;> intro hm <;> simp [unitSubcubeSample, hm]

private lemma unitSubcube_nonempty {d : ℕ} (m : Fin d → Option Bool) :
    (unitSubcube m).Nonempty :=
  ⟨unitSubcubeSample m, unitSubcubeSample_mem m⟩

private lemma isExposedFace_unitSubcube {d : ℕ} (m : Fin d → Option Bool) :
    IsExposedFace (unitCube d) (unitSubcube m) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i : Fin d, match m i with
        | none => 0
        | some false => x i
        | some true => -x i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases m i with
        | none => simp
        | some b => cases b <;> simp <;> ring
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases m i with
        | none => simp
        | some b => cases b <;> simp <;> ring }
  let c : ℝ := ∑ i : Fin d, match m i with
    | some true => 1
    | _ => 0
  let φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := mkAffine L c
  have hφ_val : ∀ x, φ x = ∑ i : Fin d, match m i with
      | none => 0
      | some false => x i
      | some true => 1 - x i := fun x => by
    change L x + c = _
    simp only [L, c, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases m i with
    | none => simp
    | some b => cases b <;> simp <;> ring
  refine ⟨fun x hx => hx.1, φ, ?_, ?_⟩
  · intro x hx
    rw [hφ_val]
    refine Finset.sum_nonneg fun i _ => ?_
    have hxi := hx i
    cases m i with
    | none => exact le_refl _
    | some b =>
      cases b
      · exact hxi.1
      · linarith [hxi.2]
  · ext x
    simp only [unitSubcube, Set.mem_setOf_eq]
    rw [hφ_val]
    constructor
    · rintro ⟨hx, hm⟩
      refine ⟨hx, Finset.sum_eq_zero fun i _ => ?_⟩
      cases h : m i with
      | none => rfl
      | some b =>
        cases b
        · exact (hm i).1 h
        · linarith [(hm i).2 h]
    · rintro ⟨hx, hsum⟩
      refine ⟨hx, fun i => ?_⟩
      let term : Fin d → ℝ := fun j => match m j with
        | none => 0
        | some false => x j
        | some true => 1 - x j
      have hterm_nn : ∀ j : Fin d, 0 ≤ term j := fun j => by
        have hxj := hx j
        dsimp only [term]
        cases m j with
        | none => exact le_refl _
        | some b => cases b <;> linarith [hxj.1, hxj.2]
      have hle : term i ≤ 0 := by
        calc term i ≤ ∑ j : Fin d, term j :=
            Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
          _ = 0 := hsum
      have hge := hterm_nn i
      constructor <;> intro hm
      · dsimp only [term] at hle hge; rw [hm] at hle hge; linarith
      · dsimp only [term] at hle hge; rw [hm] at hle hge; linarith

private lemma isExposedFace_unitCube_exists_mask {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : IsExposedFace (unitCube d) F) (hFne : F.Nonempty) :
    ∃ m : Fin d → Option Bool, F = unitSubcube m := by
  rcases hF with ⟨_, φ, hφ_nn, hF_eq⟩
  let a : Fin d → ℝ := fun i => φ.linear (stdVec i)
  let m : Fin d → Option Bool := fun i =>
    if 0 < a i then some false else if a i < 0 then some true else none
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀' : x₀ ∈ unitCube d ∧ φ x₀ = 0 := by rwa [hF_eq] at hx₀
  have hF_sub : F ⊆ unitSubcube m := by
    intro x hx
    rw [hF_eq] at hx
    refine ⟨hx.1, fun i => ⟨?_, ?_⟩⟩
    · intro hmi
      have hai : 0 < a i := by
        by_contra hle
        simp only [m, hle, ↓reduceIte] at hmi
        split_ifs at hmi <;> simp at hmi
      by_contra hx0
      have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i).1 (Ne.symm hx0)
      let y : Fin d → ℝ := fun k => if k = i then 0 else x k
      have hy_cube : y ∈ unitCube d := fun k => by
        by_cases hk : k = i
        · subst hk; simp [y]
        · simp [y, hk]; exact hx.1 k
      have hy_eq : y = x + (-x i) • stdVec i := by
        ext k; by_cases hk : k = i <;> simp [y, stdVec, hk]
      have hφy : φ y = φ x + (-x i) * a i := by
        rw [hy_eq, affineMap_apply_add, map_smul, smul_eq_mul]
      have := hφ_nn y hy_cube
      nlinarith [hx.2]
    · intro hmi
      have hai : a i < 0 := by
        by_contra hge
        simp only [m] at hmi
        by_cases hpos : 0 < a i
        · simp [hpos] at hmi
        · simp [hpos, hge] at hmi
      by_contra hx1
      have hxi_lt : x i < 1 := lt_of_le_of_ne (hx.1 i).2 hx1
      let y : Fin d → ℝ := fun k => if k = i then 1 else x k
      have hy_cube : y ∈ unitCube d := fun k => by
        by_cases hk : k = i
        · subst hk; simp [y]
        · simp [y, hk]; exact hx.1 k
      have hy_eq : y = x + (1 - x i) • stdVec i := by
        ext k; by_cases hk : k = i <;> simp [y, stdVec, hk]
      have hφy : φ y = φ x + (1 - x i) * a i := by
        rw [hy_eq, affineMap_apply_add, map_smul, smul_eq_mul]
      have := hφ_nn y hy_cube
      nlinarith [hx.2]
  refine ⟨m, Set.Subset.antisymm hF_sub ?_⟩
  intro x hx
  have hx₀m := hF_sub hx₀
  rw [hF_eq]
  refine ⟨hx.1, ?_⟩
  have hdiff : φ x - φ x₀ = ∑ i : Fin d, (x i - x₀ i) * a i := by
    rw [affineMap_apply_sub, linearMap_eq_sum_stdVec]
    rfl
  have hsum0 : ∑ i : Fin d, (x i - x₀ i) * a i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hpos : 0 < a i
    · have hmi : m i = some false := by simp [m, hpos]
      rw [(hx.2 i).1 hmi, (hx₀m.2 i).1 hmi]; ring
    · by_cases hneg : a i < 0
      · have hmi : m i = some true := by simp [m, hpos, hneg]
        rw [(hx.2 i).2 hmi, (hx₀m.2 i).2 hmi]; ring
      · have ha0 : a i = 0 := by linarith
        rw [ha0]; ring
  linarith [hx₀'.2]

private lemma unitSubcube_subset_iff {d : ℕ} {m₁ m₂ : Fin d → Option Bool} :
    unitSubcube m₁ ⊆ unitSubcube m₂ ↔ ∀ i b, m₂ i = some b → m₁ i = some b := by
  constructor
  · intro hsub i b hm2
    by_contra hne
    let y : Fin d → ℝ := fun k =>
      if k = i then (if b then 0 else 1) else unitSubcubeSample m₁ k
    have hy1 : y ∈ unitSubcube m₁ := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · by_cases hk : k = i
        · subst hk; cases b <;> simp [y]
        · simp [y, hk]; exact (unitSubcubeSample_mem m₁).1 k
      · by_cases hk : k = i
        · subst hk
          constructor <;> intro hm1
          · cases b
            · exact False.elim (hne hm1)
            · simp [y]
          · cases b
            · simp [y]
            · exact False.elim (hne hm1)
        · simp only [y, hk, ↓reduceIte]
          exact (unitSubcubeSample_mem m₁).2 k
    have hy2 := hsub hy1
    cases b
    · have := (hy2.2 i).1 hm2; simp [y] at this
    · have := (hy2.2 i).2 hm2; simp [y] at this
  · intro h x hx
    refine ⟨hx.1, fun i => ⟨fun h2 => (hx.2 i).1 (h i false h2),
      fun h2 => (hx.2 i).2 (h i true h2)⟩⟩

private lemma unitSubcube_eq_iff {d : ℕ} {m₁ m₂ : Fin d → Option Bool} :
    unitSubcube m₁ = unitSubcube m₂ ↔ m₁ = m₂ := by
  constructor
  · intro heq
    funext i
    have h1 := unitSubcube_subset_iff.mp heq.subset i
    have h2 := unitSubcube_subset_iff.mp heq.symm.subset i
    cases hm1 : m₁ i with
    | none =>
      cases hm2 : m₂ i with
      | none => rfl
      | some b => have := h1 b hm2; rw [hm1] at this; exact False.elim (by cases this)
    | some b =>
      exact (h2 b hm1).symm
  · rintro rfl; rfl

private lemma unitSubcube_helly {d : ℕ} {ι : Type*} (m : ι → Fin d → Option Bool)
    (hpw : ∀ a b : ι, (unitSubcube (m a) ∩ unitSubcube (m b)).Nonempty) :
    ∃ s : Fin d → Bool, ∀ a : ι,
      (fun i => if s i then (1 : ℝ) else 0) ∈ unitSubcube (m a) := by
  let s : Fin d → Bool := fun i => decide (∃ a : ι, m a i = some true)
  refine ⟨s, fun a => ⟨fun i => by dsimp only; split_ifs <;> norm_num, fun i => ⟨?_, ?_⟩⟩⟩
  · intro hfalse
    have hno : ¬ ∃ b : ι, m b i = some true := by
      rintro ⟨b, htrue⟩
      obtain ⟨x, hxa, hxb⟩ := hpw a b
      have h0 := (hxa.2 i).1 hfalse
      have h1 := (hxb.2 i).2 htrue
      linarith
    simp [s, hno]
  · intro htrue
    have hex : ∃ b : ι, m b i = some true := ⟨a, htrue⟩
    simp [s, hex]

private def unitFacet (d : ℕ) (i : Fin d) (b : Bool) : Set (Fin d → ℝ) :=
  unitSubcube (fun k => if k = i then some b else none)

private lemma mem_unitFacet_iff {d : ℕ} (i : Fin d) (b : Bool) (x : Fin d → ℝ) :
    x ∈ unitFacet d i b ↔ x ∈ unitCube d ∧ x i = if b then 1 else 0 := by
  simp only [unitFacet, unitSubcube, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, ?_⟩
    cases b
    · exact (hm i).1 (by simp)
    · exact (hm i).2 (by simp)
  · rintro ⟨hx, hxi⟩
    refine ⟨hx, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; cases b <;> simp [hxi]
    · simp [hk]

private lemma isExposedFace_unitFacet {d : ℕ} (i : Fin d) (b : Bool) :
    IsExposedFace (unitCube d) (unitFacet d i b) :=
  isExposedFace_unitSubcube _

private lemma unitFacet_ne_unitCube {d : ℕ} (i : Fin d) (b : Bool) :
    unitFacet d i b ≠ unitCube d := by
  intro heq
  have htop : unitSubcube (fun _ : Fin d => (none : Option Bool)) = unitCube d := by
    ext x; simp [unitSubcube]
  have h1 : unitSubcube (fun k => if k = i then some b else none) = unitSubcube (fun _ => none) := by
    rw [htop]; exact heq
  have h2 := congrFun (unitSubcube_eq_iff.mp h1) i
  simp at h2

private lemma unitFacet_disjoint_iff {d : ℕ} (i j : Fin d) (bi bj : Bool) :
    Disjoint (unitFacet d i bi) (unitFacet d j bj) ↔ i = j ∧ bi ≠ bj := by
  constructor
  · intro hdisj
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      intro hbeq; subst hbeq
      obtain ⟨x, hx⟩ := unitSubcube_nonempty (fun k => if k = i then some bi else none)
      exact Set.disjoint_left.mp hdisj hx hx
    · exfalso
      let x : Fin d → ℝ := fun k =>
        if k = i then (if bi then 1 else 0)
        else if k = j then (if bj then 1 else 0) else 0
      have hxcube : x ∈ unitCube d := fun k => by
        by_cases h1 : k = i
        · subst h1; cases bi <;> simp [x]
        · by_cases h2 : k = j
          · subst h2; cases bj <;> simp [x, h1]
          · simp [x, h1, h2]
      have hxi : x ∈ unitFacet d i bi := (mem_unitFacet_iff i bi x).mpr ⟨hxcube, by simp [x]⟩
      have hxj : x ∈ unitFacet d j bj :=
        (mem_unitFacet_iff j bj x).mpr ⟨hxcube, by simp [x, Ne.symm hij]⟩
      exact Set.disjoint_left.mp hdisj hxi hxj
  · rintro ⟨rfl, hne⟩
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [mem_unitFacet_iff] at h1 h2
    cases bi <;> cases bj <;> simp_all

private def unitVertex {d : ℕ} (s : Fin d → Bool) : Fin d → ℝ :=
  fun i => if s i then 1 else 0

private lemma unitVertex_mem_unitCube {d : ℕ} (s : Fin d → Bool) :
    unitVertex s ∈ unitCube d := fun i => by
  dsimp only [unitVertex]; split_ifs <;> norm_num

private lemma unitSubcube_vertex {d : ℕ} (s : Fin d → Bool) :
    unitSubcube (fun i => some (s i)) = {unitVertex s} := by
  ext x
  simp only [unitSubcube, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hm⟩
    ext i
    cases hs : s i
    · simpa [unitVertex, hs] using (hm i).1 (by simp [hs])
    · simpa [unitVertex, hs] using (hm i).2 (by simp [hs])
  · rintro rfl
    refine ⟨unitVertex_mem_unitCube s, fun i => ?_⟩
    cases hs : s i <;> simp [unitVertex, hs]

private lemma unitVertex_mem_unitSubcube_iff {d : ℕ} (s : Fin d → Bool) (m : Fin d → Option Bool) :
    unitVertex s ∈ unitSubcube m ↔ ∀ i b, m i = some b → s i = b := by
  have h : unitVertex s ∈ unitSubcube m ↔ unitSubcube (fun i => some (s i)) ⊆ unitSubcube m := by
    rw [unitSubcube_vertex, Set.singleton_subset_iff]
  rw [h, unitSubcube_subset_iff]
  simp

private lemma unitCube_coatom_iff {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : IsExposedFace (unitCube d) F) :
    (F.Nonempty ∧ F ≠ unitCube d ∧
      ∀ G, IsExposedFace (unitCube d) G → F ⊆ G → G = F ∨ G = unitCube d) ↔
    ∃ i b, F = unitFacet d i b := by
  constructor
  · rintro ⟨hFne, hFneq, hmax⟩
    obtain ⟨m, rfl⟩ := isExposedFace_unitCube_exists_mask hF hFne
    have hex : ∃ i b, m i = some b := by
      by_contra hnone
      push_neg at hnone
      apply hFneq
      ext x
      simp only [unitSubcube, Set.mem_setOf_eq, and_iff_left_iff_imp]
      intro _ i
      exact ⟨fun h => False.elim (hnone i false h), fun h => False.elim (hnone i true h)⟩
    obtain ⟨i, b, hmi⟩ := hex
    have hsub : unitSubcube m ⊆ unitFacet d i b := by
      rw [unitFacet, unitSubcube_subset_iff]
      intro k b' hk
      by_cases hki : k = i
      · subst hki; simp at hk; subst hk; exact hmi
      · simp [hki] at hk
    rcases hmax (unitFacet d i b) (isExposedFace_unitFacet i b) hsub with heq | heq
    · exact ⟨i, b, heq.symm⟩
    · exact False.elim (unitFacet_ne_unitCube i b heq)
  · rintro ⟨i, b, rfl⟩
    refine ⟨unitSubcube_nonempty _, unitFacet_ne_unitCube i b, ?_⟩
    intro G hG hFG
    have hGne : G.Nonempty := (unitSubcube_nonempty _).mono hFG
    obtain ⟨m, rfl⟩ := isExposedFace_unitCube_exists_mask hG hGne
    by_cases hnone : ∀ k b', m k ≠ some b'
    · right
      ext x
      simp only [unitSubcube, Set.mem_setOf_eq, and_iff_left_iff_imp]
      intro _ k
      exact ⟨fun h => False.elim (hnone k false h), fun h => False.elim (hnone k true h)⟩
    · left
      push_neg at hnone
      obtain ⟨k₀, b₀, hm0⟩ := hnone
      have hsub := unitSubcube_subset_iff.mp hFG
      have hkeq : k₀ = i ∧ b₀ = b := by
        have := hsub k₀ b₀ hm0
        by_cases hki : k₀ = i
        · subst hki; simp at this; exact ⟨rfl, this.symm⟩
        · simp [hki] at this
      rcases hkeq with ⟨rfl, rfl⟩
      rw [unitFacet, unitSubcube_eq_iff]
      funext k
      by_cases hki : k = k₀
      · subst hki; simp [hm0]
      · simp only [hki, ↓reduceIte]
        cases hmk : m k with
        | none => rfl
        | some b' =>
          have := hsub k b' hmk
          simp [hki] at this

/-! ### Order-Isomorphism Preservation Properties on Combinatorial Cubes -/

private lemma orderIso_map_empty {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F}) :
    (e ⟨∅, isExposedFace_empty P⟩).1 = ∅ := by
  have hle : (⟨∅, isExposedFace_empty P⟩ : {F // IsExposedFace P F}) ≤
      e.symm ⟨∅, isExposedFace_empty (unitCube d)⟩ := Set.empty_subset _
  have hle' := e.map_rel_iff.mpr hle
  rw [e.apply_symm_apply] at hle'
  exact Set.subset_empty_iff.mp hle'

private lemma orderIso_symm_map_empty {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F}) :
    (e.symm ⟨∅, isExposedFace_empty (unitCube d)⟩).1 = ∅ := by
  have hle : (⟨∅, isExposedFace_empty (unitCube d)⟩ : {F // IsExposedFace (unitCube d) F}) ≤
      e ⟨∅, isExposedFace_empty P⟩ := Set.empty_subset _
  have hle' := e.symm.map_rel_iff.mpr hle
  rw [e.symm_apply_apply] at hle'
  exact Set.subset_empty_iff.mp hle'

private lemma orderIso_map_top {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F}) :
    (e ⟨P, isExposedFace_self P⟩).1 = unitCube d := by
  have hle : e.symm ⟨unitCube d, isExposedFace_self (unitCube d)⟩ ≤
      ⟨P, isExposedFace_self P⟩ := (e.symm ⟨unitCube d, isExposedFace_self (unitCube d)⟩).2.1
  have hle' := e.map_rel_iff.mpr hle
  rw [e.apply_symm_apply] at hle'
  exact Set.Subset.antisymm (e ⟨P, isExposedFace_self P⟩).2.1 hle'

private lemma orderIso_symm_map_top {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F}) :
    (e.symm ⟨unitCube d, isExposedFace_self (unitCube d)⟩).1 = P := by
  have h := orderIso_map_top e
  have h' : e ⟨P, isExposedFace_self P⟩ = ⟨unitCube d, isExposedFace_self (unitCube d)⟩ :=
    Subtype.ext h
  rw [← h', e.symm_apply_apply]

private lemma orderIso_nonempty_iff {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F})
    (F : {F : Set (Fin d → ℝ) // IsExposedFace P F}) :
    F.1.Nonempty ↔ (e F).1.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty]
  constructor
  · intro hne heq
    apply hne
    have h1 : e F = e ⟨∅, isExposedFace_empty P⟩ := Subtype.ext (heq.trans (orderIso_map_empty e).symm)
    exact congrArg Subtype.val (e.injective h1)
  · intro hne heq
    apply hne
    have h1 : F = ⟨∅, isExposedFace_empty P⟩ := Subtype.ext heq
    rw [h1]
    exact orderIso_map_empty e

private lemma orderIso_map_inter {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F})
    (A B : {F : Set (Fin d → ℝ) // IsExposedFace P F}) :
    (e ⟨A.1 ∩ B.1, isExposedFace_inter A.2 B.2⟩).1 = (e A).1 ∩ (e B).1 := by
  apply Set.Subset.antisymm
  · refine Set.subset_inter ?_ ?_
    · exact e.monotone (Set.inter_subset_left : A.1 ∩ B.1 ⊆ A.1)
    · exact e.monotone (Set.inter_subset_right : A.1 ∩ B.1 ⊆ B.1)
  · let D : {F // IsExposedFace (unitCube d) F} :=
      ⟨(e A).1 ∩ (e B).1, isExposedFace_inter (e A).2 (e B).2⟩
    have hDA : e.symm D ≤ A := by
      have : D ≤ e A := Set.inter_subset_left
      simpa using e.symm.monotone this
    have hDB : e.symm D ≤ B := by
      have : D ≤ e B := Set.inter_subset_right
      simpa using e.symm.monotone this
    have hDAB : e.symm D ≤ ⟨A.1 ∩ B.1, isExposedFace_inter A.2 B.2⟩ :=
      Set.subset_inter hDA hDB
    have h1 := e.monotone hDAB
    rw [e.apply_symm_apply] at h1
    exact h1

private lemma orderIso_disjoint_iff {d : ℕ} {P : Set (Fin d → ℝ)}
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F})
    (A B : {F : Set (Fin d → ℝ) // IsExposedFace P F}) :
    Disjoint A.1 B.1 ↔ Disjoint (e A).1 (e B).1 := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty]
  rw [← orderIso_map_inter e A B]
  have := orderIso_nonempty_iff e ⟨A.1 ∩ B.1, isExposedFace_inter A.2 B.2⟩
  simp only [Set.nonempty_iff_ne_empty] at this
  tauto

private lemma isFacet_of_coatom_combinatorialCube {d : ℕ} (hd : 1 ≤ d)
    {P : Set (Fin d → ℝ)} (hP : IsConvexBody P)
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F})
    (i : Fin d) (b : Bool) :
    IsFacet P (e.symm ⟨unitFacet d i b, isExposedFace_unitFacet i b⟩).1 := by
  let F := e.symm ⟨unitFacet d i b, isExposedFace_unitFacet i b⟩
  have hFne : F.1.Nonempty := by
    rw [orderIso_nonempty_iff e F, e.apply_symm_apply]
    exact unitSubcube_nonempty _
  have hFneq : F.1 ≠ P := by
    intro heq
    have h1 : F = ⟨P, isExposedFace_self P⟩ := Subtype.ext heq
    have h2 := congrArg (fun x => (e x).1) h1
    rw [e.apply_symm_apply, orderIso_map_top e] at h2
    exact unitFacet_ne_unitCube i b h2
  refine ⟨F.2, hFne, hFneq, ?_⟩
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  let σ : Fin d ≃ Fin d := Equiv.swap lastIdx i
  let chainMask : Fin d → Fin d → Option Bool := fun k j =>
    if (σ.symm j).val < k.val then none
    else if σ.symm j = lastIdx then some b else some false
  let G : Fin d → {S : Set (Fin d → ℝ) // IsExposedFace P S} := fun k =>
    e.symm ⟨unitSubcube (chainMask k), isExposedFace_unitSubcube (chainMask k)⟩
  have hGne : ∀ k : Fin d, (G k).1.Nonempty := fun k => by
    rw [orderIso_nonempty_iff e (G k), e.apply_symm_apply]
    exact unitSubcube_nonempty _
  have hG_strict : ∀ k₁ k₂ : Fin d, k₁.val < k₂.val → (G k₁).1 ⊂ (G k₂).1 := by
    intro k₁ k₂ hlt
    have hsub : unitSubcube (chainMask k₁) ⊆ unitSubcube (chainMask k₂) := by
      rw [unitSubcube_subset_iff]
      intro j b' hj
      have hge2 : ¬ (σ.symm j).val < k₂.val := by
        by_contra hlt2
        dsimp only [chainMask] at hj
        rw [if_pos hlt2] at hj
        cases hj
      have hge1 : ¬ (σ.symm j).val < k₁.val := by omega
      simp only [chainMask, hge2, ↓reduceIte] at hj
      simp only [chainMask, hge1, ↓reduceIte]
      exact hj
    have hne : unitSubcube (chainMask k₁) ≠ unitSubcube (chainMask k₂) := by
      intro heq
      have hmeq := congrFun (unitSubcube_eq_iff.mp heq) (σ k₁)
      have h1 : chainMask k₁ (σ k₁) ≠ none := by
        simp only [chainMask, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte]
        split_ifs <;> simp
      have h2 : chainMask k₂ (σ k₁) = none := by
        simp only [chainMask, Equiv.symm_apply_apply, hlt, ↓reduceIte]
      exact h1 (hmeq.trans h2)
    have hsubP : (G k₁).1 ⊆ (G k₂).1 := e.symm.monotone hsub
    have hneP : (G k₁).1 ≠ (G k₂).1 := by
      intro heq
      have h1 : G k₁ = G k₂ := Subtype.ext heq
      exact hne (congrArg Subtype.val (e.symm.injective h1))
    exact ssubset_iff_subset_ne.mpr ⟨hsubP, hneP⟩
  have hG_dim : ∀ (n : ℕ) (hn : n < d), n ≤ affineDim (G ⟨n, hn⟩).1 := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hlt := affineDim_lt_of_ssubset_exposedFace (G ⟨n, by omega⟩).2 (hGne _)
        (G ⟨n + 1, hn⟩).2 (hG_strict ⟨n, by omega⟩ ⟨n + 1, hn⟩ (Nat.lt_succ_self n))
      omega
  have hG_last : (G lastIdx).1 = F.1 := by
    have hmask : chainMask lastIdx = fun k => if k = i then some b else none := by
      funext j
      by_cases hji : j = i
      · rw [hji]
        have hsym : σ.symm i = lastIdx := by simp [σ]
        simp only [chainMask, hsym, lt_irrefl, ↓reduceIte]
      · have hsym_ne : σ.symm j ≠ lastIdx := by
          intro heq
          have : j = σ lastIdx := by rw [← heq, Equiv.apply_symm_apply]
          simp [σ] at this
          exact hji this
        have hlt : (σ.symm j).val < lastIdx.val := by
          have h1 : (σ.symm j).val < d := (σ.symm j).isLt
          have h2 : (σ.symm j).val ≠ d - 1 := fun h => hsym_ne (Fin.ext h)
          change (σ.symm j).val < d - 1
          omega
        simp only [chainMask, hji, hlt, ↓reduceIte]
    exact congrArg (fun x => (e.symm x).1) (Subtype.ext (by
      show unitSubcube (chainMask lastIdx) = unitFacet d i b
      rw [hmask]; rfl))
  have hge : d - 1 ≤ affineDim F.1 := by
    rw [← hG_last]
    exact hG_dim (d - 1) (by omega)
  have hltP : affineDim F.1 < affineDim P :=
    affineDim_lt_of_ssubset_exposedFace F.2 hFne (isExposedFace_self P)
      (ssubset_iff_subset_ne.mpr ⟨F.2.1, hFneq⟩)
  have hdimP : affineDim P = d := affineDim_eq_of_isConvexBody hP
  change affineDim F.1 + 1 = affineDim P
  omega

private lemma coatom_of_isFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P F : Set E} (hF : IsFacet P F) :
    F.Nonempty ∧ F ≠ P ∧ ∀ G, IsExposedFace P G → F ⊆ G → G = F ∨ G = P := by
  rcases hF with ⟨hexp, hne, hneq, hdim⟩
  refine ⟨hne, hneq, fun G hG hFG => ?_⟩
  by_cases hGF : G = F
  · exact Or.inl hGF
  · by_cases hGP : G = P
    · exact Or.inr hGP
    · exfalso
      have h1 : affineDim F < affineDim G :=
        affineDim_lt_of_ssubset_exposedFace hexp hne hG (ssubset_iff_subset_ne.mpr ⟨hFG, Ne.symm hGF⟩)
      have h2 : affineDim G < affineDim P :=
        affineDim_lt_of_ssubset_exposedFace hG (hne.mono hFG) (isExposedFace_self P)
          (ssubset_iff_subset_ne.mpr ⟨hG.1, hGP⟩)
      omega

private lemma combinatorialCube_vertices {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P)
    (e : {F : Set (Fin d → ℝ) // IsExposedFace P F} ≃o
      {F : Set (Fin d → ℝ) // IsExposedFace (unitCube d) F}) :
    ∃ v : (Fin d → Bool) → (Fin d → ℝ),
      (∀ s, (e.symm ⟨{unitVertex s}, by
        rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩).1 = {v s}) ∧
      Function.Injective v ∧
      P.extremePoints ℝ = Set.range v := by
  have hex : ∀ s : Fin d → Bool, ∃ x : Fin d → ℝ,
      (e.symm ⟨{unitVertex s}, by
        rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩).1 = {x} := by
    intro s
    let A := e.symm ⟨{unitVertex s}, by
      rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩
    have hAne : A.1.Nonempty := by
      rw [orderIso_nonempty_iff e A, e.apply_symm_apply]
      exact Set.singleton_nonempty _
    obtain ⟨x, hxA, hxext⟩ := exists_extremePoint_mem_exposedFace hP A.2 hAne
    have hxexp : IsExposedFace P {x} :=
      (isExposedFace_singleton_iff_extremePoint hP hPoly).mpr hxext
    have hxsub : (⟨{x}, hxexp⟩ : {F // IsExposedFace P F}) ≤ A :=
      Set.singleton_subset_iff.mpr hxA
    have he_sub : (e ⟨{x}, hxexp⟩).1 ⊆ {unitVertex s} := by
      have h1 := e.monotone hxsub
      dsimp only [A] at h1
      rw [e.apply_symm_apply] at h1
      exact h1
    have he_ne : (e ⟨{x}, hxexp⟩).1.Nonempty := by
      rw [← orderIso_nonempty_iff e ⟨{x}, hxexp⟩]
      exact Set.singleton_nonempty x
    have he_eq : (e ⟨{x}, hxexp⟩).1 = {unitVertex s} := by
      obtain ⟨y, hy⟩ := he_ne
      have hy_eq : y = unitVertex s := he_sub hy
      subst hy_eq
      exact Set.Subset.antisymm he_sub (Set.singleton_subset_iff.mpr hy)
    have hA_eq : A = ⟨{x}, hxexp⟩ := by
      apply e.injective
      apply Subtype.ext
      rw [e.apply_symm_apply]
      exact he_eq.symm
    exact ⟨x, congrArg Subtype.val hA_eq⟩
  choose v hv using hex
  refine ⟨v, hv, ?_, ?_⟩
  · intro s₁ s₂ heq
    have h1 : e.symm ⟨{unitVertex s₁}, by
        rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩ =
      e.symm ⟨{unitVertex s₂}, by
        rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩ :=
      Subtype.ext (by rw [hv s₁, hv s₂, heq])
    have h2 := congrArg Subtype.val (e.symm.injective h1)
    have h3 : unitVertex s₁ = unitVertex s₂ := Set.singleton_eq_singleton_iff.mp h2
    ext i
    have hi := congrFun h3 i
    cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp [unitVertex, hs1, hs2] at hi ⊢
  · ext x
    constructor
    · intro hx
      have hxexp : IsExposedFace P {x} :=
        (isExposedFace_singleton_iff_extremePoint hP hPoly).mpr hx
      have he_ne : (e ⟨{x}, hxexp⟩).1.Nonempty := by
        rw [← orderIso_nonempty_iff e ⟨{x}, hxexp⟩]
        exact Set.singleton_nonempty x
      obtain ⟨m, hm⟩ := isExposedFace_unitCube_exists_mask (e ⟨{x}, hxexp⟩).2 he_ne
      let s : Fin d → Bool := fun i => match m i with | some true => true | _ => false
      have hs_sub : unitSubcube (fun i => some (s i)) ⊆ unitSubcube m := by
        rw [unitSubcube_subset_iff]
        intro i b hmi
        cases b <;> simp [s, hmi]
      have hle : e.symm ⟨{unitVertex s}, by
          rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩ ≤ ⟨{x}, hxexp⟩ := by
        have h1 : (⟨{unitVertex s}, by
            rw [← unitSubcube_vertex]; exact isExposedFace_unitSubcube _⟩ :
            {F // IsExposedFace (unitCube d) F}) ≤ e ⟨{x}, hxexp⟩ := by
          change {unitVertex s} ⊆ (e ⟨{x}, hxexp⟩).1
          rw [← unitSubcube_vertex, hm]
          exact hs_sub
        simpa using e.symm.monotone h1
      change (e.symm _).1 ⊆ {x} at hle
      rw [hv s, Set.singleton_subset_iff, Set.mem_singleton_iff] at hle
      exact ⟨s, hle⟩
    · rintro ⟨s, rfl⟩
      have hexp : IsExposedFace P {v s} := by
        rw [← hv s]
        exact (e.symm _).2
      exact (isExposedFace_singleton_iff_extremePoint hP hPoly).mp hexp

/-! ### Lemma 2.1: Dichotomy for Combinatorial `d`-Cubes -/

private lemma exists_nonzero_normal_at_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {z : E} (hz : z ∈ frontier K) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ℓ ∈ normalCone K z := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  have hzp : z - p ≠ 0 := by
    intro h0
    have hzeq : z = p := sub_eq_zero.mp h0
    rw [hK.frontier_eq_sdiff] at hz
    exact hz.2 (hzeq ▸ hp)
  have hnot_illum : ¬ Illuminates K (z - p) z := by
    rintro ⟨_, ε, hε, hmem⟩
    have hzint : z ∈ interior K := by
      have hconv_int : Convex ℝ (interior K) := hK.convex.interior
      have hcomb : (ε / (1 + ε)) • p + (1 / (1 + ε)) • (z + ε • (z - p)) = z := by
        have h1 : (1 + ε : ℝ) ≠ 0 := by linarith
        rw [smul_add, smul_smul, smul_sub]
        have hc1 : ε / (1 + ε) - 1 / (1 + ε) * ε = 0 := by field_simp [h1] <;> ring
        have hc2 : 1 / (1 + ε) + 1 / (1 + ε) * ε = 1 := by field_simp [h1] <;> ring
        calc (ε / (1 + ε)) • p + ((1 / (1 + ε)) • z + ((1 / (1 + ε) * ε) • z - (1 / (1 + ε) * ε) • p))
            = (ε / (1 + ε) - 1 / (1 + ε) * ε) • p + (1 / (1 + ε) + 1 / (1 + ε) * ε) • z := by
                rw [sub_smul, add_smul]; abel
          _ = (0 : ℝ) • p + (1 : ℝ) • z := by rw [hc1, hc2]
          _ = z := by simp
      rw [← hcomb]
      have h1 : (1 + ε : ℝ) ≠ 0 := by linarith
      exact hconv_int hp hmem (by positivity) (by positivity) (by field_simp [h1] <;> ring)
    rw [hK.frontier_eq_sdiff] at hz
    exact hz.2 hzint
  rw [illuminates_iff_normalCone hK hz hzp] at hnot_illum
  push_neg at hnot_illum
  obtain ⟨ℓ, hℓN, hℓne, _⟩ := hnot_illum
  exact ⟨ℓ, hℓne, hℓN⟩

private lemma exists_boundary_on_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x₀ y : E} (hx₀ : x₀ ∈ interior K) (hy : y ∉ K) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • x₀ + t • y ∈ frontier K := by
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • x₀ + t • y ∈ K}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_refl _, zero_le_one⟩, by simpa using interior_subset hx₀⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let t := sSup S
  have hcont : Continuous (fun s : ℝ => (1 - s) • x₀ + s • y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hK.isClosed.preimage hcont)
  have htS : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht_lt1 : t < 1 := by
    apply lt_of_le_of_ne htS.1.2
    intro h1
    have := htS.2
    rw [h1] at this
    simp at this
    exact hy this
  have ht_pos : 0 < t := by
    rw [mem_interior_ball_iff] at hx₀
    obtain ⟨r, hr, hball⟩ := hx₀
    let ε := min (1 / 2) (r / (2 * (1 + ‖y - x₀‖)))
    have hε_pos : 0 < ε := by positivity
    have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hε_mem : (1 - ε) • x₀ + ε • y ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (1 - ε) • x₀ + ε • y - x₀ = ε • (y - x₀) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      have hε_le2 : ε ≤ r / (2 * (1 + ‖y - x₀‖)) := min_le_right _ _
      have hdenom : 0 < 1 + ‖y - x₀‖ := by positivity
      calc ε * ‖y - x₀‖ ≤ (r / (2 * (1 + ‖y - x₀‖))) * ‖y - x₀‖ := by gcongr
        _ < (r / (2 * (1 + ‖y - x₀‖))) * (1 + ‖y - x₀‖) := by
            have : 0 < r / (2 * (1 + ‖y - x₀‖)) := by positivity
            nlinarith
        _ = r / 2 := by field_simp [ne_of_gt hdenom] <;> ring
        _ < r := by linarith
    have hεS : ε ∈ S := ⟨⟨le_of_lt hε_pos, hε_le1⟩, hε_mem⟩
    exact lt_of_lt_of_le hε_pos (le_csSup hS_bdd hεS)
  refine ⟨t, ht_pos, ht_lt1, ?_⟩
  rw [hK.frontier_eq_sdiff]
  refine ⟨htS.2, ?_⟩
  intro hzint
  have hopen : IsOpen ((fun s : ℝ => (1 - s) • x₀ + s • y) ⁻¹' interior K) :=
    isOpen_interior.preimage hcont
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨δ, hδ, hδball⟩ := hopen t hzint
  let t' := min 1 (t + δ / 2)
  have ht'_gt : t < t' := lt_min ht_lt1 (by linarith)
  have ht'_ball : t' ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    have : t' ≤ t + δ / 2 := min_le_right _ _
    linarith
  have ht'_K : (1 - t') • x₀ + t' • y ∈ K := interior_subset (hδball ht'_ball)
  have ht'_S : t' ∈ S := ⟨⟨by linarith [htS.1.1], min_le_left _ _⟩, ht'_K⟩
  have hle := le_csSup hS_bdd ht'_S
  linarith

private lemma illuminates_of_facet_functionals {d : ℕ} (hd : 1 ≤ d)
    {P : Set (Fin d → ℝ)} {p : Fin d → Bool → (Fin d → ℝ) →ᵃ[ℝ] ℝ}
    (hint : interior P = {x | ∀ i b, 0 < p i b x})
    {x dir : Fin d → ℝ} (hx : x ∈ P) (hnn : ∀ i b, 0 ≤ p i b x)
    (hvan : ∃ i b, p i b x = 0)
    (hpos : ∀ i b, p i b x = 0 → 0 < (p i b).linear dir) :
    Illuminates P dir x := by
  have hdir_ne : dir ≠ 0 := by
    obtain ⟨i, b, hi⟩ := hvan
    intro h0
    have := hpos i b hi
    rw [h0, map_zero] at this
    linarith
  refine ⟨hdir_ne, ?_⟩
  let δ : Fin d × Bool → ℝ := fun q =>
    if p q.1 q.2 x = 0 then 1 else p q.1 q.2 x / (1 + |(p q.1 q.2).linear dir|)
  have hδ_pos : ∀ q : Fin d × Bool, 0 < δ q := fun q => by
    simp only [δ]
    split_ifs with h0
    · norm_num
    · have hp : 0 < p q.1 q.2 x := lt_of_le_of_ne (hnn q.1 q.2) (Ne.symm h0)
      positivity
  have hne : (Finset.univ : Finset (Fin d × Bool)).Nonempty :=
    ⟨(⟨0, by omega⟩, false), Finset.mem_univ _⟩
  let m := Finset.univ.inf' hne δ
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun q _ => hδ_pos q
  refine ⟨m / 2, by linarith, ?_⟩
  rw [hint]
  intro i b
  rw [affineMap_apply_add, map_smul, smul_eq_mul]
  by_cases h0 : p i b x = 0
  · rw [h0, zero_add]
    exact mul_pos (by linarith) (hpos i b h0)
  · have hle : m ≤ δ (i, b) := Finset.inf'_le δ (Finset.mem_univ (i, b))
    dsimp only [δ] at hle
    rw [if_neg h0] at hle
    have hdenom : 0 < 1 + |(p i b).linear dir| := by positivity
    have hmul : (m / 2) * |(p i b).linear dir| < p i b x := by
      have hm_lt : m / 2 < p i b x / (1 + |(p i b).linear dir|) := by linarith
      have h1 : (m / 2) * (1 + |(p i b).linear dir|) < p i b x :=
        (lt_div_iff₀ hdenom).mp hm_lt
      nlinarith [abs_nonneg ((p i b).linear dir)]
    have habs := neg_abs_le ((p i b).linear dir)
    nlinarith

/-- Lemma 2.1: Every combinatorial `d`-cube (`d ≥ 2`) either satisfies `I(P) ≤ 2^(d - 1)`
or admits an affine normal form `(1)` with opposite facet pairs. -/
theorem lemma_2_1_dichotomy {d : ℕ} (hd : 2 ≤ d)
    {P : Set (Fin d → ℝ)} (hP : IsCombinatorialCube P) :
    illuminationNumber P ≤ 2 ^ (d - 1) ∨ ∃ c : Fin d → Fin d → ℝ, HasCubeNormalForm P c := by
  rcases hP with ⟨hPoly, hBody, ⟨e⟩⟩
  have hd1 : 1 ≤ d := by omega
  obtain ⟨v, hv_eq, hv_inj, hvert_eq⟩ := combinatorialCube_vertices hBody hPoly e
  let F : Fin d → Bool → {S : Set (Fin d → ℝ) // IsExposedFace P S} := fun i b =>
    e.symm ⟨unitFacet d i b, isExposedFace_unitFacet i b⟩
  have hv_mem_F : ∀ (s : Fin d → Bool) (i : Fin d) (b : Bool),
      v s ∈ (F i b).1 ↔ s i = b := by
    intro s i b
    have h1 : v s ∈ (F i b).1 ↔ ({v s} : Set _) ⊆ (F i b).1 := Set.singleton_subset_iff.symm
    rw [h1, ← hv_eq s]
    change (e.symm ⟨{unitVertex s}, _⟩) ≤ e.symm ⟨unitFacet d i b, _⟩ ↔ s i = b
    rw [e.symm.map_rel_iff]
    change {unitVertex s} ⊆ unitFacet d i b ↔ s i = b
    rw [Set.singleton_subset_iff, mem_unitFacet_iff]
    have hvc : unitVertex s ∈ unitCube d := unitVertex_mem_unitCube s
    simp only [hvc, true_and, unitVertex]
    cases hs : s i <;> cases b <;> simp
  -- Extract normalized facet functionals `p i b` with range `[0, 1]` on `P`
  have hex_p : ∀ (i : Fin d) (b : Bool), ∃ p : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      (∀ x ∈ P, 0 ≤ p x ∧ p x ≤ 1) ∧
      (∃ s : Fin d → Bool, p (v s) = 1) ∧
      (F i b).1 = {x ∈ P | p x = 0} := by
    intro i b
    rcases (F i b).2 with ⟨_, φ, hφ_nn, hF_eq⟩
    have hne : (Finset.univ : Finset (Fin d → Bool)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ (fun s => φ (v s)) hne
    let M := φ (v smax)
    have hM_pos : 0 < M := by
      let s0 : Fin d → Bool := fun _ => !b
      have hnot : v s0 ∉ (F i b).1 := by
        rw [hv_mem_F]; simp [s0]
      have hv0P : v s0 ∈ P := by
        have : v s0 ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨s0, rfl⟩
        exact this.1
      have hφ0_ne : φ (v s0) ≠ 0 := by
        intro h0; apply hnot; rw [hF_eq]; exact ⟨hv0P, h0⟩
      have hφ0_pos : 0 < φ (v s0) := lt_of_le_of_ne (hφ_nn _ hv0P) (Ne.symm hφ0_ne)
      exact lt_of_lt_of_le hφ0_pos (hsmax s0 (Finset.mem_univ _))
    let p : (Fin d → ℝ) →ᵃ[ℝ] ℝ := mkAffine (M⁻¹ • φ.linear) (M⁻¹ * φ 0)
    have hp_val : ∀ x, p x = M⁻¹ * φ x := fun x => by
      change M⁻¹ * φ.linear x + M⁻¹ * φ 0 = M⁻¹ * φ x
      rw [affineMap_apply_eq φ x, mul_add]
    refine ⟨p, ?_, ⟨smax, by rw [hp_val]; exact inv_mul_cancel₀ (ne_of_gt hM_pos)⟩, ?_⟩
    · intro x hx
      refine ⟨by rw [hp_val]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hM_pos)) (hφ_nn x hx), ?_⟩
      have hle_M : φ x ≤ M := by
        have hsub : P ⊆ {y | φ y ≤ M} := by
          rw [← hPoly.convexHull_extremePoints]
          refine convexHull_min ?_ (convex_affineMap_le φ M)
          rw [hvert_eq]
          rintro _ ⟨s, rfl⟩
          exact hsmax s (Finset.mem_univ s)
        exact hsub hx
      rw [hp_val]
      have h1 := mul_le_mul_of_nonneg_left hle_M (inv_nonneg.mpr (le_of_lt hM_pos))
      rwa [inv_mul_cancel₀ (ne_of_gt hM_pos)] at h1
    · rw [hF_eq]
      ext x
      simp only [Set.mem_setOf_eq, hp_val, mul_eq_zero, inv_eq_zero, ne_of_gt hM_pos, false_or]
  choose p hp_rng hp_max hp_eq using hex_p
  -- Every point of `frontier P` lies in some facet `F i b`
  have hfrontier_in_facet : ∀ z ∈ frontier P, ∃ i b, z ∈ (F i b).1 := by
    intro z hz
    obtain ⟨ℓ, hℓne, hℓN⟩ := exists_nonzero_normal_at_frontier hBody hz
    let ψ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := mkAffine (-ℓ) (ℓ z)
    have hψ_val : ∀ x, ψ x = ℓ z - ℓ x := fun x => by
      change -ℓ x + ℓ z = ℓ z - ℓ x; ring
    let Gset := {x ∈ P | ψ x = 0}
    have hG_exp : IsExposedFace P Gset :=
      ⟨fun x hx => hx.1, ψ, fun x hx => by rw [hψ_val]; linarith [hℓN x hx], rfl⟩
    have hzG : z ∈ Gset := ⟨hBody.frontier_subset hz, by rw [hψ_val]; ring⟩
    have hG_neP : Gset ≠ P := by
      intro heq
      obtain ⟨x₀, hx₀⟩ := hBody.interior_nonempty
      rw [mem_interior_ball_iff] at hx₀
      obtain ⟨r, hr, hball⟩ := hx₀
      have hexw : ∃ w, ℓ w ≠ 0 := by
        by_contra h0; push_neg at h0
        exact hℓne (LinearMap.ext h0)
      obtain ⟨w, hw⟩ := hexw
      let t := r / (2 * (1 + ‖w‖))
      have ht_pos : 0 < t := by positivity
      have hx₀P : x₀ ∈ P := hball (Metric.mem_ball_self hr)
      have hxwP : x₀ + t • w ∈ P := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hdenom : 0 < 1 + ‖w‖ := by positivity
        calc t * ‖w‖ < t * (1 + ‖w‖) := by nlinarith
          _ = r / 2 := by simp only [t]; field_simp [ne_of_gt hdenom] <;> ring
          _ < r := by linarith
      rw [← heq] at hx₀P hxwP
      have h1 : ℓ z - ℓ x₀ = 0 := by rw [← hψ_val]; exact hx₀P.2
      have h2 : ℓ z - ℓ (x₀ + t • w) = 0 := by rw [← hψ_val]; exact hxwP.2
      rw [map_add, map_smul, smul_eq_mul] at h2
      have : t * ℓ w = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact hw h
    have heG_ne : (e ⟨Gset, hG_exp⟩).1.Nonempty := by
      rw [← orderIso_nonempty_iff e ⟨Gset, hG_exp⟩]
      exact ⟨z, hzG⟩
    obtain ⟨m, hm⟩ := isExposedFace_unitCube_exists_mask (e ⟨Gset, hG_exp⟩).2 heG_ne
    have hex_bit : ∃ i b, m i = some b := by
      by_contra hnone; push_neg at hnone
      have heG_top : (e ⟨Gset, hG_exp⟩).1 = unitCube d := by
        rw [hm]; ext x; simp only [unitSubcube, Set.mem_setOf_eq, and_iff_left_iff_imp]
        intro _ k
        exact ⟨fun h => False.elim (hnone k false h), fun h => False.elim (hnone k true h)⟩
      have hG_eq : (⟨Gset, hG_exp⟩ : {S // IsExposedFace P S}) = ⟨P, isExposedFace_self P⟩ := by
        apply e.injective; apply Subtype.ext; rw [heG_top, orderIso_map_top]
      exact hG_neP (congrArg Subtype.val hG_eq)
    obtain ⟨i, b, hmi⟩ := hex_bit
    have hle : (e ⟨Gset, hG_exp⟩).1 ⊆ unitFacet d i b := by
      rw [hm, unitFacet, unitSubcube_subset_iff]
      intro k b' hk
      by_cases hki : k = i
      · subst hki; simp at hk; subst hk; exact hmi
      · simp [hki] at hk
    have hsub : Gset ⊆ (F i b).1 := by
      have hle' : e ⟨Gset, hG_exp⟩ ≤
          (⟨unitFacet d i b, isExposedFace_unitFacet i b⟩ : {S // IsExposedFace (unitCube d) S}) :=
        hle
      have h1 := e.symm.monotone hle'
      rw [e.symm_apply_apply] at h1
      exact h1
    exact ⟨i, b, hsub hzG⟩
  -- `p i b > 0` on `interior P`
  have hp_pos_int : ∀ x ∈ interior P, ∀ i b, 0 < p i b x := by
    intro x hx i b
    have hxP : x ∈ P := interior_subset hx
    apply lt_of_le_of_ne (hp_rng i b x hxP).1
    intro h0
    have hxF : x ∈ (F i b).1 := by rw [hp_eq i b]; exact ⟨hxP, h0.symm⟩
    have hF_dim : affineDim (F i b).1 + 1 = affineDim P :=
      (isFacet_of_coatom_combinatorialCube hd1 hBody e i b).2.2.2
    have hne0 : (p i b).linear ≠ 0 := by
      intro hlin
      obtain ⟨s, hs⟩ := hp_max i b
      have h1 := affineMap_apply_eq (p i b) (v s)
      have h2 := affineMap_apply_eq (p i b) x
      rw [hlin] at h1 h2
      simp at h1 h2
      linarith
    obtain ⟨w, hw⟩ : ∃ w, (p i b).linear w ≠ 0 := by
      by_contra h; push_neg at h; exact hne0 (LinearMap.ext h)
    rw [mem_interior_ball_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    let t := r / (2 * (1 + ‖w‖))
    have ht_pos : 0 < t := by positivity
    have hball_mem : ∀ sgn : ℝ, |sgn| = 1 → x + (sgn * t) • w ∈ P := fun sgn hsgn => by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos ht_pos]
      have hdenom : 0 < 1 + ‖w‖ := by positivity
      calc t * ‖w‖ < t * (1 + ‖w‖) := by nlinarith
        _ = r / 2 := by simp only [t]; field_simp [ne_of_gt hdenom] <;> ring
        _ < r := by linarith
    have h1 := (hp_rng i b _ (hball_mem 1 (by norm_num))).1
    have h2 := (hp_rng i b _ (hball_mem (-1) (by norm_num))).1
    rw [affineMap_apply_add, map_smul, smul_eq_mul] at h1 h2
    have : t * (p i b).linear w = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hw h
  -- Exact half-space characterization of `P` and `interior P`
  have hP_halfspace : P = {x | ∀ i b, 0 ≤ p i b x} := by
    ext y
    constructor
    · intro hy i b; exact (hp_rng i b y hy).1
    · intro hy
      by_contra hyP
      obtain ⟨x₀, hx₀⟩ := hBody.interior_nonempty
      obtain ⟨t, ht0, ht1, hz⟩ := exists_boundary_on_segment hBody hx₀ hyP
      obtain ⟨i, b, hzF⟩ := hfrontier_in_facet _ hz
      rw [hp_eq i b] at hzF
      have hcomb := affineMap_comb (p i b) (by ring : (1 - t) + t = 1) (x := x₀) (y := y)
      simp only [smul_eq_mul] at hcomb
      have hx0_pos := hp_pos_int x₀ hx₀ i b
      have hy_nn := hy i b
      nlinarith [hzF.2]
  have hint_halfspace : interior P = {x | ∀ i b, 0 < p i b x} := by
    apply Set.Subset.antisymm
    · intro x hx i b; exact hp_pos_int x hx i b
    · refine interior_maximal (fun x hx => ?_) ?_
      · rw [hP_halfspace]; intro i b; exact le_of_lt (hx i b)
      · have : {x : Fin d → ℝ | ∀ i : Fin d, ∀ b : Bool, 0 < p i b x} =
            ⋂ q : Fin d × Bool, {x | 0 < p q.1 q.2 x} := by
          ext x; simp [Prod.forall]
        rw [this]
        exact isOpen_iInter_of_finite fun q =>
          isOpen_lt continuous_const (affineMap_continuous (p q.1 q.2))
  -- Define `H i = {x ∈ P | p i false x + p i true x = 1}`
  let q_sum : Fin d → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    mkAffine (-((p i false).linear + (p i true).linear)) (1 - (p i false 0 + p i true 0))
  have hq_val : ∀ i x, q_sum i x = 1 - (p i false x + p i true x) := fun i x => by
    change -((p i false).linear x + (p i true).linear x) + (1 - (p i false 0 + p i true 0)) = _
    linarith [affineMap_apply_eq (p i false) x, affineMap_apply_eq (p i true) x]
  have hp_sum_le : ∀ i, ∀ x ∈ P, p i false x + p i true x ≤ 1 := by
    intro i x hx
    have hsub : P ⊆ {y | 0 ≤ q_sum i y} := by
      rw [← hPoly.convexHull_extremePoints]
      refine convexHull_min ?_ (convex_affineMap_ge (q_sum i) 0)
      rw [hvert_eq]
      rintro _ ⟨s, rfl⟩
      rw [Set.mem_setOf_eq, hq_val]
      have hvsP : v s ∈ P := by
        have : v s ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨s, rfl⟩
        exact this.1
      cases hs : s i
      · have h0 : p i false (v s) = 0 := by
          have : v s ∈ (F i false).1 := (hv_mem_F s i false).mpr hs
          rw [hp_eq i false] at this; exact this.2
        linarith [(hp_rng i true (v s) hvsP).2]
      · have h0 : p i true (v s) = 0 := by
          have : v s ∈ (F i true).1 := (hv_mem_F s i true).mpr hs
          rw [hp_eq i true] at this; exact this.2
        linarith [(hp_rng i false (v s) hvsP).2]
    have := hsub hx
    rw [Set.mem_setOf_eq, hq_val] at this
    linarith
  let H : Fin d → {S : Set (Fin d → ℝ) // IsExposedFace P S} := fun i =>
    ⟨{x ∈ P | p i false x + p i true x = 1},
      ⟨fun x hx => hx.1, q_sum i,
        fun x hx => by rw [hq_val]; linarith [hp_sum_le i x hx],
        by ext x; simp only [Set.mem_setOf_eq, hq_val]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩⟩⟩
  -- For each `i`, `H i` meets both `F i false` and `F i true`, hence bit `i` is free in `H i`
  have hH_meets : ∀ i b, ∃ s : Fin d → Bool, s i = b ∧ v s ∈ (H i).1 ∧ p i (!b) (v s) = 1 := by
    intro i b
    obtain ⟨s, hs⟩ := hp_max i (!b)
    have hvsP : v s ∈ P := by
      have : v s ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨s, rfl⟩
      exact this.1
    have hsi : s i = b := by
      by_contra hne
      have hsi' : s i = !b := bool_eq_not_of_ne hne
      have hvF : v s ∈ (F i (!b)).1 := (hv_mem_F s i (!b)).mpr hsi'
      rw [hp_eq i (!b)] at hvF
      linarith [hvF.2]
    have hvFb : v s ∈ (F i b).1 := (hv_mem_F s i b).mpr hsi
    rw [hp_eq i b] at hvFb
    refine ⟨s, hsi, ⟨hvsP, ?_⟩, hs⟩
    cases b
    · simp only [Bool.not_false] at hs; rw [hvFb.2, hs, zero_add]
    · simp only [Bool.not_true] at hs; rw [hvFb.2, hs, add_zero]
  have hH_mask : ∀ i, ∃ m : Fin d → Option Bool, (e (H i)).1 = unitSubcube m ∧ m i = none := by
    intro i
    obtain ⟨s0, hs0, hH0, _⟩ := hH_meets i false
    obtain ⟨s1, hs1, hH1, _⟩ := hH_meets i true
    have hHne : (H i).1.Nonempty := ⟨v s0, hH0⟩
    have hene : (e (H i)).1.Nonempty := (orderIso_nonempty_iff e (H i)).mp hHne
    obtain ⟨m, hm⟩ := isExposedFace_unitCube_exists_mask (e (H i)).2 hene
    have hmem_iff : ∀ s : Fin d → Bool, v s ∈ (H i).1 ↔ ∀ k b, m k = some b → s k = b := by
      intro s
      have h1 : v s ∈ (H i).1 ↔ ({v s} : Set _) ⊆ (H i).1 := Set.singleton_subset_iff.symm
      rw [h1, ← hv_eq s]
      change e.symm ⟨{unitVertex s}, _⟩ ≤ H i ↔ _
      rw [← e.map_rel_iff, e.apply_symm_apply]
      change {unitVertex s} ⊆ (e (H i)).1 ↔ _
      rw [hm, Set.singleton_subset_iff, unitVertex_mem_unitSubcube_iff]
    refine ⟨m, hm, ?_⟩
    cases hmi : m i with
    | none => rfl
    | some b =>
      cases b
      · have := (hmem_iff s1).mp hH1 i false hmi; rw [hs1] at this; exact False.elim (by cases this)
      · have := (hmem_iff s0).mp hH0 i true hmi; rw [hs0] at this; exact False.elim (by cases this)
  choose mH hmH_eq hmH_free using hH_mask
  have hv_mem_H_iff : ∀ i s, v s ∈ (H i).1 ↔ ∀ k b, mH i k = some b → s k = b := by
    intro i s
    have h1 : v s ∈ (H i).1 ↔ ({v s} : Set _) ⊆ (H i).1 := Set.singleton_subset_iff.symm
    rw [h1, ← hv_eq s]
    change e.symm ⟨{unitVertex s}, _⟩ ≤ H i ↔ _
    rw [← e.map_rel_iff, e.apply_symm_apply]
    change {unitVertex s} ⊆ (e (H i)).1 ↔ _
    rw [hmH_eq i, Set.singleton_subset_iff, unitVertex_mem_unitSubcube_iff]
  have hH_flip_iff : ∀ i s, v (flipBit i s) ∈ (H i).1 ↔ v s ∈ (H i).1 := by
    intro i s
    rw [hv_mem_H_iff, hv_mem_H_iff]
    constructor <;> intro h k b hk
    · have hki : k ≠ i := fun h0 => by rw [h0, hmH_free i] at hk; cases hk
      have := h k b hk; rwa [flipBit_ne hki] at this
    · have hki : k ≠ i := fun h0 => by rw [h0, hmH_free i] at hk; cases hk
      rw [flipBit_ne hki]; exact h k b hk
  -- Key Lemma 2.1(1): every `i`-edge outside `H i` is jointly illuminable!
  have hedge_compat : ∀ (i : Fin d) (s : Fin d → Bool),
      s i = false → v s ∉ (H i).1 →
      ∃ dir : Fin d → ℝ, Illuminates P dir (v s) ∧ Illuminates P dir (v (flipBit i s)) := by
    intro i s hsi hnotH
    have hvsP : v s ∈ P := by
      have : v s ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨s, rfl⟩
      exact this.1
    have hvs'P : v (flipBit i s) ∈ P := by
      have : v (flipBit i s) ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨flipBit i s, rfl⟩
      exact this.1
    have hp0_s : p i false (v s) = 0 := by
      have : v s ∈ (F i false).1 := (hv_mem_F s i false).mpr hsi
      rw [hp_eq i false] at this; exact this.2
    have hp1_s_lt : p i true (v s) < 1 := by
      apply lt_of_le_of_ne (hp_rng i true (v s) hvsP).2
      intro h1
      apply hnotH
      exact ⟨hvsP, by linarith⟩
    obtain ⟨smax, hsmax_i, _, hsmax_p1⟩ := hH_meets i false
    have hp0_max : p i false (v smax) = 0 := by
      have : v smax ∈ (F i false).1 := (hv_mem_F smax i false).mpr hsmax_i
      rw [hp_eq i false] at this; exact this.2
    have hmaxP : v smax ∈ P := by
      have : v smax ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨smax, rfl⟩
      exact this.1
    let S₀ : Finset (Fin d → Bool) := Finset.univ.filter fun t => t i = false
    have hS₀_ne : S₀.Nonempty := ⟨fun _ => false, by simp [S₀]⟩
    let c_bar : Fin d → ℝ := ((S₀.card : ℝ)⁻¹) • ∑ t ∈ S₀, v t
    have hc_bar_val : ∀ j b, p j b c_bar = (S₀.card : ℝ)⁻¹ * ∑ t ∈ S₀, p j b (v t) :=
      fun j b => affineMap_avg (p j b) S₀ hS₀_ne v
    have hc_bar_p0 : p i false c_bar = 0 := by
      rw [hc_bar_val]
      have h0 : ∑ t ∈ S₀, p i false (v t) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hti : t i = false := (Finset.mem_filter.mp ht).2
        have : v t ∈ (F i false).1 := (hv_mem_F t i false).mpr hti
        rw [hp_eq i false] at this; exact this.2
      rw [h0, mul_zero]
    have hc_bar_p1_nn : 0 ≤ p i true c_bar := by
      rw [hc_bar_val]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ => ?_)
      have hvtP : v t ∈ P := by
        have : v t ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨t, rfl⟩
        exact this.1
      exact (hp_rng i true (v t) hvtP).1
    have hc_bar_other_pos : ∀ j : Fin d, j ≠ i → ∀ b : Bool, 0 < p j b c_bar := by
      intro j hji b
      rw [hc_bar_val]
      have hcard_pos : (0 : ℝ) < (S₀.card : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hS₀_ne))
      refine mul_pos hcard_pos ?_
      let tstar : Fin d → Bool := fun k => if k = i then false else if k = j then !b else false
      have htstar_mem : tstar ∈ S₀ := by simp [S₀, tstar]
      have htstar_j : tstar j = !b := by simp [tstar, hji]
      have htstar_P : v tstar ∈ P := by
        have : v tstar ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨tstar, rfl⟩
        exact this.1
      have htstar_pos : 0 < p j b (v tstar) := by
        apply lt_of_le_of_ne (hp_rng j b (v tstar) htstar_P).1
        intro h0
        have : v tstar ∈ (F j b).1 := by rw [hp_eq j b]; exact ⟨htstar_P, h0.symm⟩
        rw [hv_mem_F, htstar_j] at this
        cases b <;> simp at this
      have hle : p j b (v tstar) ≤ ∑ t ∈ S₀, p j b (v t) :=
        Finset.single_le_sum (f := fun t => p j b (v t)) (fun t _ =>
          (hp_rng j b (v t) (by
            have : v t ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨t, rfl⟩
            exact this.1)).1) htstar_mem
      linarith
    let θ : ℝ := (1 - p i true (v s)) / 2
    have hθ_def : θ = (1 - p i true (v s)) / 2 := rfl
    have hθ_pos : 0 < θ := by linarith [hθ_def]
    have hθ_lt1 : θ < 1 := by
      have : 0 ≤ p i true (v s) := (hp_rng i true (v s) hvsP).1
      linarith [hθ_def]
    let y : Fin d → ℝ := (1 - θ) • v smax + θ • c_bar
    have hy_val : ∀ j b, p j b y = (1 - θ) * p j b (v smax) + θ * p j b c_bar := fun j b => by
      simpa [smul_eq_mul] using affineMap_comb (p j b) (by ring : (1 - θ) + θ = 1) (x := v smax) (y := c_bar)
    have hy_p0 : p i false y = 0 := by rw [hy_val, hp0_max, hc_bar_p0]; ring
    have hy_p1 : p i true (v s) < p i true y := by
      simp only [Bool.not_false] at hsmax_p1
      rw [hy_val, hsmax_p1]
      have h1 : 0 ≤ θ * p i true c_bar := mul_nonneg (le_of_lt hθ_pos) hc_bar_p1_nn
      linarith [hθ_def, h1]
    have hy_other : ∀ j : Fin d, j ≠ i → ∀ b : Bool, 0 < p j b y := by
      intro j hji b
      rw [hy_val]
      have h1 := (hp_rng j b (v smax) hmaxP).1
      have h2 := hc_bar_other_pos j hji b
      have h1m : 0 ≤ (1 - θ) * p j b (v smax) := mul_nonneg (by linarith) h1
      have h2m : 0 < θ * p j b c_bar := mul_pos hθ_pos h2
      linarith
    obtain ⟨xint, hxint⟩ := hBody.interior_nonempty
    let w : Fin d → ℝ := y - v s
    let ε : ℝ := (p i true y - p i true (v s)) / (2 * (1 + |p i true xint - p i true (v s)|))
    have hε_pos : 0 < ε := by
      have hnum : 0 < p i true y - p i true (v s) := by linarith
      dsimp only [ε]
      positivity
    let dir : Fin d → ℝ := w + ε • (xint - v s)
    have hdir_lin : ∀ j b, (p j b).linear dir =
        (p j b y - p j b (v s)) + ε * (p j b xint - p j b (v s)) := fun j b => by
      simp only [dir, w, map_add, map_smul, smul_eq_mul]
      rw [affineMap_apply_sub, affineMap_apply_sub]
    refine ⟨dir, ?_, ?_⟩
    · refine illuminates_of_facet_functionals hd1 hint_halfspace hvsP
        (fun j b => (hp_rng j b (v s) hvsP).1) ⟨i, false, hp0_s⟩ ?_
      intro j b h0
      rw [hdir_lin, h0, sub_zero, sub_zero]
      by_cases hji : j = i
      · subst j
        cases b
        · rw [hy_p0, zero_add]
          exact mul_pos hε_pos (hp_pos_int xint hxint i false)
        · exfalso
          have : v s ∈ (F i true).1 := by rw [hp_eq i true]; exact ⟨hvsP, h0⟩
          rw [hv_mem_F, hsi] at this
          exact Bool.false_ne_true this
      · have h1 := hy_other j hji b
        have h2 := hp_pos_int xint hxint j b
        have h3 := mul_pos hε_pos h2
        linarith
    · have hp1_s' : p i true (v (flipBit i s)) = 0 := by
        have : v (flipBit i s) ∈ (F i true).1 := by
          rw [hv_mem_F, flipBit_self, hsi]; rfl
        rw [hp_eq i true] at this; exact this.2
      refine illuminates_of_facet_functionals hd1 hint_halfspace hvs'P
        (fun j b => (hp_rng j b (v (flipBit i s)) hvs'P).1) ⟨i, true, hp1_s'⟩ ?_
      intro j b h0
      have hvmem : v (flipBit i s) ∈ (F j b).1 := by rw [hp_eq j b]; exact ⟨hvs'P, h0⟩
      rw [hv_mem_F] at hvmem
      by_cases hji : j = i
      · subst j
        rw [flipBit_self, hsi] at hvmem
        cases b
        · simp at hvmem
        · rw [hdir_lin]
          have hdenom : 0 < 1 + |p i true xint - p i true (v s)| := by positivity
          have hmul : ε * |p i true xint - p i true (v s)| <
              (p i true y - p i true (v s)) / 2 := by
            have h1 : ε * (1 + |p i true xint - p i true (v s)|) =
                (p i true y - p i true (v s)) / 2 := by
              simp only [ε]; field_simp [ne_of_gt hdenom] <;> ring
            rw [mul_add, mul_one] at h1
            linarith [h1, hε_pos]
          have hstep : -(ε * |p i true xint - p i true (v s)|) ≤
              ε * (p i true xint - p i true (v s)) := by
            have := mul_le_mul_of_nonneg_left (neg_abs_le (p i true xint - p i true (v s)))
              (le_of_lt hε_pos)
            rwa [mul_neg] at this
          linarith [hy_p1, hmul, hstep]
      · rw [flipBit_ne hji] at hvmem
        have hp_s_0 : p j b (v s) = 0 := by
          have : v s ∈ (F j b).1 := (hv_mem_F s j b).mpr hvmem
          rw [hp_eq j b] at this; exact this.2
        rw [hdir_lin, hp_s_0, sub_zero, sub_zero]
        have h1 := hy_other j hji b
        have h2 := hp_pos_int xint hxint j b
        have h3 := mul_pos hε_pos h2
        linarith
  -- Main dichotomy: either some `H i ∩ H j = ∅` (Part 2), or all pairwise intersect (Part 3)
  by_cases hpw : ∀ i j : Fin d, ((H i).1 ∩ (H j).1).Nonempty
  · -- Part (3): Helly yields a common vertex `v s* ∈ ⋂ i, H i`, giving `HasCubeNormalForm P c`
    right
    have hpw_unit : ∀ i j : Fin d, (unitSubcube (mH i) ∩ unitSubcube (mH j)).Nonempty := by
      intro i j
      rw [← hmH_eq i, ← hmH_eq j, ← orderIso_map_inter e (H i) (H j)]
      exact (orderIso_nonempty_iff e ⟨(H i).1 ∩ (H j).1, isExposedFace_inter (H i).2 (H j).2⟩).mp (hpw i j)
    obtain ⟨sstar, hsstar⟩ := unitSubcube_helly mH hpw_unit
    have hvstar_H : ∀ i : Fin d, v sstar ∈ (H i).1 := fun i => by
      rw [hv_mem_H_iff]
      exact (unitVertex_mem_unitSubcube_iff sstar (mH i)).mp (hsstar i)
    let q0 : Fin d → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun i => p i (sstar i)
    let q1 : Fin d → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun i => p i (!sstar i)
    have hq0_star : ∀ i, q0 i (v sstar) = 0 := fun i => by
      have : v sstar ∈ (F i (sstar i)).1 := (hv_mem_F sstar i (sstar i)).mpr rfl
      rw [hp_eq i (sstar i)] at this; exact this.2
    have hq1_star : ∀ i, q1 i (v sstar) = 1 := fun i => by
      have hH := (hvstar_H i).2
      have h0 := hq0_star i
      simp only [q0, q1] at h0 ⊢
      cases hs : sstar i <;> simp only [hs, Bool.not_false, Bool.not_true] at h0 ⊢ <;> linarith
    have hP_q : ∀ x, x ∈ P ↔ (∀ i, 0 ≤ q0 i x) ∧ (∀ i, 0 ≤ q1 i x) := fun x => by
      rw [hP_halfspace, Set.mem_setOf_eq]
      constructor
      · intro h; exact ⟨fun i => h i (sstar i), fun i => h i (!sstar i)⟩
      · rintro ⟨h0, h1⟩ i b
        by_cases hb : b = sstar i
        · rw [hb]; exact h0 i
        · have hb' : b = !sstar i := bool_eq_not_of_ne hb
          rw [hb']; exact h1 i
    -- Build affine map `Φ₀ x i = q0 i x` and prove its linear part is injective
    let L₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun u i => (q0 i).linear u
        map_add' := fun u₁ u₂ => by ext i; exact map_add (q0 i).linear u₁ u₂
        map_smul' := fun r u => by ext i; exact map_smul (q0 i).linear r u }
    have hL₀_inj : Function.Injective L₀ := by
      intro u₁ u₂ hu_eq
      suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
      have hu : L₀ (u₁ - u₂) = 0 := by rw [map_sub, hu_eq, sub_self]
      set u := u₁ - u₂
      by_contra hu0
      have hq0_lin : ∀ i, (q0 i).linear u = 0 := fun i => congrFun hu i
      let M : ℝ := 1 + ∑ i : Fin d, |(q1 i).linear u|
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ i : Fin d, |(q1 i).linear u| := Finset.sum_nonneg fun i _ => abs_nonneg _
        dsimp only [M]
        linarith
      let ε : ℝ := 1 / (2 * M)
      have hε_pos : 0 < ε := by dsimp only [ε]; positivity
      have hmem_pm : ∀ sgn : ℝ, |sgn| = 1 → v sstar + (sgn * ε) • u ∈ P := fun sgn hsgn => by
        rw [hP_q]
        constructor
        · intro i
          rw [affineMap_apply_add, map_smul, smul_eq_mul, hq0_star i, hq0_lin i]
          linarith
        · intro i
          rw [affineMap_apply_add, map_smul, smul_eq_mul, hq1_star i]
          have hle : |(q1 i).linear u| ≤ M := by
            have : |(q1 i).linear u| ≤ ∑ j : Fin d, |(q1 j).linear u| :=
              Finset.single_le_sum (f := fun j => |(q1 j).linear u|)
                (fun j _ => abs_nonneg _) (Finset.mem_univ i)
            dsimp only [M]
            linarith
          have habs : |sgn * ε * (q1 i).linear u| ≤ 1 / 2 := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
            calc ε * |(q1 i).linear u| ≤ ε * M := by gcongr
              _ = 1 / 2 := by simp only [ε]; field_simp [ne_of_gt hM_pos] <;> ring
          linarith [(abs_le.mp habs).1]
      have hplus := hmem_pm 1 (by norm_num)
      have hminus := hmem_pm (-1) (by norm_num)
      have hseg : v sstar ∈ openSegment ℝ (v sstar + ((1 : ℝ) * ε) • u)
          (v sstar + ((-1 : ℝ) * ε) • u) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext k; simp; ring
      have hvstar_ext : v sstar ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨sstar, rfl⟩
      have heq := hvstar_ext.2 hplus hminus hseg
      have hzero : ((1 : ℝ) * ε) • u = 0 := by
        have := congrArg (fun z => z - v sstar) heq
        simpa using this
      rcases smul_eq_zero.mp hzero with h | h
      · linarith
      · exact hu0 h
    let L_equiv : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      LinearEquiv.ofBijective L₀ ⟨hL₀_inj, LinearMap.injective_iff_surjective.mp hL₀_inj⟩
    let Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := mkAffineEquiv L_equiv (fun i => q0 i 0)
    have hΦ_apply : ∀ x i, Φ x i = q0 i x := fun x i => by
      change (q0 i).linear x + q0 i 0 = q0 i x
      exact (affineMap_apply_eq (q0 i) x).symm
    have hΦ_star : Φ (v sstar) = 0 := by
      ext i; rw [hΦ_apply, hq0_star i]; rfl
    -- Define `g i y = 1 - y i - q1 i (Φ.symm y)` and coefficients `c i j`
    let g : Fin d → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun i =>
      mkAffine
        ((-(LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)) -
          (q1 i).linear.comp Φ.symm.linear.toLinearMap)
        (1 - q1 i (Φ.symm 0))
    have hg_val : ∀ i y, g i y = 1 - y i - q1 i (Φ.symm y) := fun i y => by
      change (-y i - (q1 i).linear (Φ.symm.linear y)) + (1 - q1 i (Φ.symm 0)) = _
      have h1 := affineEquiv_apply_eq Φ.symm y
      have h2 := affineMap_apply_add (q1 i) (Φ.symm 0) (Φ.symm.linear y)
      rw [add_comm (Φ.symm 0)] at h2
      rw [h1, h2]
      ring
    have hg_zero : ∀ i, g i 0 = 0 := fun i => by
      rw [hg_val]
      have h0 : Φ.symm 0 = v sstar := by rw [← hΦ_star, Φ.symm_apply_apply]
      rw [h0, hq1_star i]
      simp
    let c : Fin d → Fin d → ℝ := fun i j => (g i).linear (stdVec j)
    have hg_lin : ∀ i y, g i y = ∑ j : Fin d, c i j * y j := fun i y => by
      rw [affineMap_apply_eq (g i) y, hg_zero i, add_zero, linearMap_eq_sum_stdVec]
      refine Finset.sum_congr rfl fun j _ => by simp [c]; ring
    have hg_nn_on_img : ∀ i, ∀ y ∈ Φ '' P, 0 ≤ g i y := by
      rintro i _ ⟨x, hx, rfl⟩
      rw [hg_val, Φ.symm_apply_apply, hΦ_apply]
      have hsum := hp_sum_le i x hx
      simp only [q0, q1]
      cases hs : sstar i <;> simp only [hs, Bool.not_false, Bool.not_true] <;> linarith
    -- Evaluate `g i` on the `j`-edge neighbor of `v sstar` to get `c i j ≥ 0` and `c i i = 0`
    have hc_props : (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j) := by
      have hnbr : ∀ j : Fin d, ∃ t : ℝ, 0 < t ∧ t • stdVec j = Φ (v (flipBit j sstar)) := by
        intro j
        let s' := flipBit j sstar
        have hvs'P : v s' ∈ P := by
          have : v s' ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨s', rfl⟩
          exact this.1
        have ht_pos : 0 < q0 j (v s') := by
          apply lt_of_le_of_ne (hp_rng j (sstar j) (v s') hvs'P).1
          intro h0
          have : v s' ∈ (F j (sstar j)).1 := by rw [hp_eq j (sstar j)]; exact ⟨hvs'P, h0.symm⟩
          rw [hv_mem_F] at this
          simp only [s', flipBit_self] at this
          cases h : sstar j <;> simp [h] at this
        refine ⟨q0 j (v s'), ht_pos, ?_⟩
        ext k
        rw [hΦ_apply]
        by_cases hkj : k = j
        · rw [hkj]; simp [stdVec, s']
        · simp only [Pi.smul_apply, stdVec_ne hkj, smul_eq_mul, mul_zero]
          have : v s' ∈ (F k (sstar k)).1 := by
            rw [hv_mem_F]; exact flipBit_ne hkj sstar
          rw [hp_eq k (sstar k)] at this
          exact this.2.symm
      constructor
      · intro i
        obtain ⟨t, ht, hteq⟩ := hnbr i
        have hv_in_H : v (flipBit i sstar) ∈ (H i).1 := (hH_flip_iff i sstar).mpr (hvstar_H i)
        have hg0 : g i (t • stdVec i) = 0 := by
          rw [hteq, hg_val, Φ.symm_apply_apply, hΦ_apply]
          have hH := hv_in_H.2
          simp only [q0, q1]
          cases hs : sstar i <;> simp only [hs, Bool.not_false, Bool.not_true] <;> linarith
        rw [hg_lin] at hg0
        have hsum : ∑ j : Fin d, c i j * (t • stdVec i) j = c i i * t := by
          rw [Finset.sum_eq_single i]
          · simp [stdVec]
          · intro j _ hji; simp [stdVec, hji]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        rw [hsum] at hg0
        exact (mul_eq_zero.mp hg0).resolve_right (ne_of_gt ht)
      · intro i j
        obtain ⟨t, ht, hteq⟩ := hnbr j
        have hvs'P : v (flipBit j sstar) ∈ P := by
          have : v (flipBit j sstar) ∈ P.extremePoints ℝ := by rw [hvert_eq]; exact ⟨flipBit j sstar, rfl⟩
          exact this.1
        have hgnn : 0 ≤ g i (t • stdVec j) := by
          rw [hteq]; exact hg_nn_on_img i _ ⟨_, hvs'P, rfl⟩
        rw [hg_lin] at hgnn
        have hsum : ∑ k : Fin d, c i k * (t • stdVec j) k = c i j * t := by
          rw [Finset.sum_eq_single j]
          · simp [stdVec]
          · intro k _ hkj; simp [stdVec, hkj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        rw [hsum] at hgnn
        exact nonneg_of_mul_nonneg_left hgnn ht
    have hq1_formula : ∀ i y,
        q1 i (Φ.symm y) = 1 - (y i + ∑ j ∈ Finset.univ.erase i, c i j * y j) := fun i y => by
      have h1 := hg_val i y
      have h2 := hg_lin i y
      have hsum : ∑ j : Fin d, c i j * y j = ∑ j ∈ Finset.univ.erase i, c i j * y j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hc_props.1 i, zero_mul, zero_add]
      linarith
    have hΦP_eq : Φ '' P = cubeNormalBody c := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [hΦ_apply]; exact ((hP_q x).mp hx).1 i
        · have h1 := ((hP_q x).mp hx).2 i
          have h2 := hq1_formula i (Φ x)
          rw [Φ.symm_apply_apply] at h2
          linarith
      · rintro ⟨hy0, hy1⟩
        refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
        rw [hP_q]
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := hΦ_apply (Φ.symm y) i
          rw [Φ.apply_symm_apply] at this
          linarith [hy0 i]
        · rw [hq1_formula i y]; linarith [hy1 i]
    refine ⟨c, hc_props.1, hc_props.2, Φ, hΦP_eq, fun i => ?_⟩
    have hlow_eq : cubeLowerFacet c i = Φ '' (F i (sstar i)).1 := by
      ext y
      simp only [cubeLowerFacet, Set.mem_setOf_eq, ← hΦP_eq]
      constructor
      · rintro ⟨⟨x, hxP, rfl⟩, hyi⟩
        refine ⟨x, ?_, rfl⟩
        rw [hp_eq i (sstar i)]
        rw [hΦ_apply] at hyi
        exact ⟨hxP, hyi⟩
      · rintro ⟨x, hxF, rfl⟩
        rw [hp_eq i (sstar i)] at hxF
        exact ⟨⟨x, hxF.1, rfl⟩, by rw [hΦ_apply]; exact hxF.2⟩
    have hup_eq : cubeUpperFacet c i = Φ '' (F i (!sstar i)).1 := by
      ext y
      simp only [cubeUpperFacet, Set.mem_setOf_eq, ← hΦP_eq]
      constructor
      · rintro ⟨⟨x, hxP, rfl⟩, hyi⟩
        refine ⟨x, ?_, rfl⟩
        rw [hp_eq i (!sstar i)]
        have hq := hq1_formula i (Φ x)
        rw [Φ.symm_apply_apply] at hq
        exact ⟨hxP, by linarith⟩
      · rintro ⟨x, hxF, rfl⟩
        rw [hp_eq i (!sstar i)] at hxF
        have hq := hq1_formula i (Φ x)
        rw [Φ.symm_apply_apply] at hq
        exact ⟨⟨x, hxF.1, rfl⟩, by linarith [hxF.2]⟩
    have hdisj_P : Disjoint (F i (sstar i)).1 (F i (!sstar i)).1 := by
      rw [orderIso_disjoint_iff e, e.apply_symm_apply, e.apply_symm_apply]
      rw [unitFacet_disjoint_iff]
      exact ⟨rfl, by cases sstar i <;> decide⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hΦP_eq, hlow_eq]
      exact isFacet_affineEquiv Φ (isFacet_of_coatom_combinatorialCube hd1 hBody e i (sstar i))
    · rw [← hΦP_eq, hup_eq]
      exact isFacet_affineEquiv Φ (isFacet_of_coatom_combinatorialCube hd1 hBody e i (!sstar i))
    · rw [hlow_eq, hup_eq]
      exact Set.disjoint_image_of_injective Φ.injective hdisj_P
  · -- Part (2): `H i ∩ H j = ∅` for some `i ≠ j`; pair up all `2^d` vertices into `2^(d-1)` pairs
    left
    push_neg at hpw
    obtain ⟨i, j, hij_empty⟩ := hpw
    have hij : i ≠ j := by
      intro h
      obtain ⟨s, _, hsH, _⟩ := hH_meets i false
      have : v s ∈ (H i).1 ∩ (H j).1 := ⟨hsH, h ▸ hsH⟩
      rw [hij_empty] at this; exact this
    let E_i : Finset (Fin d → Bool) :=
      Finset.univ.filter fun s => v s ∈ (H i).1 ∨ v (flipBit j s) ∈ (H i).1
    have hE_flip_i : ∀ s, flipBit i s ∈ E_i ↔ s ∈ E_i := fun s => by
      simp only [E_i, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hH_flip_iff i s, ← flipBit_comm hij, hH_flip_iff i (flipBit j s)]
    have hE_flip_j : ∀ s, flipBit j s ∈ E_i ↔ s ∈ E_i := fun s => by
      simp only [E_i, Finset.mem_filter, Finset.mem_univ, true_and, flipBit_involutive, or_comm]
    let A : Finset (Fin d → Bool) := Finset.univ.filter fun s => s ∉ E_i ∧ s i = false
    let B : Finset (Fin d → Bool) := Finset.univ.filter fun s => s ∈ E_i ∧ s j = false
    have hA_dir : ∀ s ∈ A, ∃ dir : Fin d → ℝ,
        Illuminates P dir (v s) ∧ Illuminates P dir (v (flipBit i s)) := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      have hnotHi : v s ∉ (H i).1 := fun h => hs'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
      exact hedge_compat i s hs'.2 hnotHi
    have hB_dir : ∀ s ∈ B, ∃ dir : Fin d → ℝ,
        Illuminates P dir (v s) ∧ Illuminates P dir (v (flipBit j s)) := by
      intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      have hnotHj : v s ∉ (H j).1 := by
        intro hvHj
        have hmem := (Finset.mem_filter.mp hs'.1).2
        rcases hmem with hvHi | hvfHi
        · have : v s ∈ (H i).1 ∩ (H j).1 := ⟨hvHi, hvHj⟩
          rw [hij_empty] at this; exact this
        · have hvfHj : v (flipBit j s) ∈ (H j).1 := (hH_flip_iff j s).mpr hvHj
          have : v (flipBit j s) ∈ (H i).1 ∩ (H j).1 := ⟨hvfHi, hvfHj⟩
          rw [hij_empty] at this; exact this
      exact hedge_compat j s hs'.2 hnotHj
    let dA : (Fin d → Bool) → (Fin d → ℝ) := fun s =>
      if h : s ∈ A then Classical.choose (hA_dir s h) else 0
    let dB : (Fin d → Bool) → (Fin d → ℝ) := fun s =>
      if h : s ∈ B then Classical.choose (hB_dir s h) else 0
    let U : Finset (Fin d → ℝ) := A.image dA ∪ B.image dB
    -- Count `A.card + B.card = 2^(d - 1)`
    let A' : Finset (Fin d → Bool) := Finset.univ.filter fun s => s ∉ E_i ∧ s i = true
    let B' : Finset (Fin d → Bool) := Finset.univ.filter fun s => s ∈ E_i ∧ s j = true
    have hA_card : A.card = A'.card := by
      refine Finset.card_bij (fun s _ => flipBit i s) ?_ ?_ ?_
      · intro s hs
        have hs' := (Finset.mem_filter.mp hs).2
        simp only [A', Finset.mem_filter, Finset.mem_univ, true_and, hE_flip_i, flipBit_self, hs'.2]
        exact ⟨hs'.1, rfl⟩
      · intro s₁ _ s₂ _ heq
        have := congrArg (flipBit i) heq
        rwa [flipBit_involutive, flipBit_involutive] at this
      · intro t ht
        have ht' := (Finset.mem_filter.mp ht).2
        refine ⟨flipBit i t, ?_, flipBit_involutive i t⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hE_flip_i, flipBit_self, ht'.2]
        exact ⟨ht'.1, rfl⟩
    have hB_card : B.card = B'.card := by
      refine Finset.card_bij (fun s _ => flipBit j s) ?_ ?_ ?_
      · intro s hs
        have hs' := (Finset.mem_filter.mp hs).2
        simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, hE_flip_j, flipBit_self, hs'.2]
        exact ⟨hs'.1, rfl⟩
      · intro s₁ _ s₂ _ heq
        have := congrArg (flipBit j) heq
        rwa [flipBit_involutive, flipBit_involutive] at this
      · intro t ht
        have ht' := (Finset.mem_filter.mp ht).2
        refine ⟨flipBit j t, ?_, flipBit_involutive j t⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hE_flip_j, flipBit_self, ht'.2]
        exact ⟨ht'.1, rfl⟩
    have hpart_notE : (A ∪ A').card = (Finset.univ.filter (fun s => s ∉ E_i)).card := by
      congr 1; ext s
      simp only [A, A', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s i <;> simp
    have hpart_E : (B ∪ B').card = (Finset.univ.filter (fun s => s ∈ E_i)).card := by
      congr 1; ext s
      simp only [B, B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s j <;> simp
    have hdisjA : Disjoint A A' := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2.2
      rw [h1'] at h2'; exact Bool.false_ne_true h2'
    have hdisjB : Disjoint B B' := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2.2
      rw [h1'] at h2'; exact Bool.false_ne_true h2'
    have hsum_all : (Finset.univ.filter (fun s => s ∉ E_i)).card +
        (Finset.univ.filter (fun s => s ∈ E_i)).card = 2 ^ d := by
      have hunion : (Finset.univ.filter (fun s => s ∉ E_i)) ∪
          (Finset.univ.filter (fun s => s ∈ E_i)) = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint (Finset.univ.filter (fun s => s ∉ E_i))
          (Finset.univ.filter (fun s => s ∈ E_i)) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hAB_card : A.card + B.card = 2 ^ (d - 1) := by
      rw [Finset.card_union_of_disjoint hdisjA, ← hA_card] at hpart_notE
      rw [Finset.card_union_of_disjoint hdisjB, ← hB_card] at hpart_E
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, pow_succ]
        ring
      omega
    have hU_card : U.card ≤ 2 ^ (d - 1) := by
      calc U.card ≤ (A.image dA).card + (B.image dB).card := Finset.card_union_le _ _
        _ ≤ A.card + B.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 ^ (d - 1) := hAB_card
    have hU_illum : IlluminatesSet P U (P.extremePoints ℝ) := by
      intro x hx
      rw [hvert_eq] at hx
      obtain ⟨s, rfl⟩ := hx
      by_cases hsE : s ∈ E_i
      · cases hsj : s j
        · have hsB : s ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsE, hsj⟩
          refine ⟨dB s, Finset.mem_union_right _ (Finset.mem_image_of_mem dB hsB), ?_⟩
          simp only [dB, hsB, ↓reduceDIte]
          exact (Classical.choose_spec (hB_dir s hsB)).1
        · have hfsB : flipBit j s ∈ B := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hE_flip_j, flipBit_self, hsj]
            exact ⟨hsE, rfl⟩
          refine ⟨dB (flipBit j s), Finset.mem_union_right _ (Finset.mem_image_of_mem dB hfsB), ?_⟩
          simp only [dB, hfsB, ↓reduceDIte]
          exact (congrArg (fun t => Illuminates P (Classical.choose (hB_dir (flipBit j s) hfsB)) (v t))
            (flipBit_involutive j s)).mp (Classical.choose_spec (hB_dir (flipBit j s) hfsB)).2
      · cases hsi : s i
        · have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsE, hsi⟩
          refine ⟨dA s, Finset.mem_union_left _ (Finset.mem_image_of_mem dA hsA), ?_⟩
          simp only [dA, hsA, ↓reduceDIte]
          exact (Classical.choose_spec (hA_dir s hsA)).1
        · have hfsA : flipBit i s ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hE_flip_i, flipBit_self, hsi]
            exact ⟨hsE, rfl⟩
          refine ⟨dA (flipBit i s), Finset.mem_union_left _ (Finset.mem_image_of_mem dA hfsA), ?_⟩
          simp only [dA, hfsA, ↓reduceDIte]
          exact (congrArg (fun t => Illuminates P (Classical.choose (hA_dir (flipBit i s) hfsA)) (v t))
            (flipBit_involutive i s)).mp (Classical.choose_spec (hA_dir (flipBit i s) hfsA)).2
    have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by
      rw [finrank_fin_fun_real]; omega
    rw [← minLights_extremePoints_eq_illuminationNumber hdim hBody hPoly]
    exact le_trans (minLights_le_of_illuminatesSet hU_illum) hU_card

/-! ### Lemma 2.2(1): Exact Directed Subset Cover Formula for Normal-Form Cubes -/

private def upperLin {d : ℕ} (c : Fin d → Fin d → ℝ) (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i + ∑ j ∈ Finset.univ.erase i, c i j * x j
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∑ j ∈ Finset.univ.erase i, c i j * (r * x j) =
        ∑ j ∈ Finset.univ.erase i, r * (c i j * x j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← Finset.mul_sum]
    ring

private lemma interior_cubeNormalBody {d : ℕ} (c : Fin d → Fin d → ℝ) :
    interior (cubeNormalBody c) =
      {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ (∀ i, upperLin c i x < 1)} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxQ : x ∈ cubeNormalBody c := interior_subset hx
    rw [mem_interior_ball_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    · apply lt_of_le_of_ne (hxQ.1 i)
      intro h0
      have hmem : x + (-(r / 2)) • stdVec i ∈ cubeNormalBody c := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
        exact norm_smul_stdVec_lt i hr
      have hge := hmem.1 i
      simp [stdVec, ← h0] at hge
      linarith
    · apply lt_of_le_of_ne (hxQ.2 i)
      intro h1
      have hmem : x + (r / 2) • stdVec i ∈ cubeNormalBody c := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact norm_smul_stdVec_lt i hr
      have hle : upperLin c i (x + (r / 2) • stdVec i) ≤ 1 := hmem.2 i
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hstd : upperLin c i (stdVec i) = 1 := by
        change stdVec i i + ∑ j ∈ Finset.univ.erase i, c i j * stdVec i j = 1
        rw [stdVec_self]
        have hsum0 : ∑ j ∈ Finset.univ.erase i, c i j * stdVec i j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [stdVec_ne (Finset.mem_erase.mp hj).1, mul_zero]
        linarith
      rw [hstd] at hle
      change x i + ∑ j ∈ Finset.univ.erase i, c i j * x j = 1 at h1
      have hcur : upperLin c i x = 1 := h1
      linarith
  · refine interior_maximal (fun x hx => ⟨fun i => le_of_lt (hx.1 i), fun i => le_of_lt (hx.2 i)⟩) ?_
    have h1 : IsOpen {x : Fin d → ℝ | ∀ i : Fin d, 0 < x i} := by
      have : {x : Fin d → ℝ | ∀ i : Fin d, 0 < x i} = ⋂ i : Fin d, {x | 0 < x i} := by
        ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have h2 : IsOpen {x : Fin d → ℝ | ∀ i : Fin d, upperLin c i x < 1} := by
      have : {x : Fin d → ℝ | ∀ i : Fin d, upperLin c i x < 1} =
          ⋂ i : Fin d, {x | upperLin c i x < 1} := by
        ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (upperLin c i).continuous_of_finiteDimensional continuous_const
    exact h1.inter h2

/-- Lemma 2.2(1): For a combinatorial `d`-cube `P` (`d ≥ 2`) with normal form `(1)` given by `c`,
`I(P)` equals the minimum directed subset cover number of `arrowOf c`. -/
theorem lemma_2_2_cube_cover {d : ℕ} (hd : 2 ≤ d)
    {P : Set (Fin d → ℝ)} (hP : IsCombinatorialCube P)
    {c : Fin d → Fin d → ℝ} (hc : HasCubeNormalForm P c) :
    illuminationNumber P = minDirSubsetCover (arrowOf c) := by
  rcases hc with ⟨hc_diag, hc_nonneg, Φ, hΦ, hfacets⟩
  let Q := cubeNormalBody c
  have hQ_eq : Φ '' P = Q := hΦ
  rw [← illuminationNumber_affineEquiv Φ, hQ_eq]
  have hQ_cube : IsCombinatorialCube Q := by
    rw [← hQ_eq]; exact isCombinatorialCube_affineEquiv hP Φ
  rcases hQ_cube with ⟨hQ_poly, hQ_body, ⟨e⟩⟩
  obtain ⟨vQ, hvQ_eq, hvQ_inj, hQ_vert_eq⟩ := combinatorialCube_vertices hQ_body hQ_poly e
  -- Map each lower/upper facet pair of `Q` to an opposite facet pair of `unitCube d`
  have hpair_map : ∀ i : Fin d, ∃ (π : Fin d) (β : Bool),
      (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).1 = unitFacet d π β ∧
      (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).1 = unitFacet d π (!β) := by
    intro i
    have hlow_coatom := coatom_of_isFacet (hfacets i).1
    have hup_coatom := coatom_of_isFacet (hfacets i).2.1
    have he_low_coatom :
        (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).1.Nonempty ∧
        (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).1 ≠ unitCube d ∧
        ∀ G, IsExposedFace (unitCube d) G →
          (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).1 ⊆ G →
          G = (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).1 ∨ G = unitCube d := by
      refine ⟨(orderIso_nonempty_iff e _).mp hlow_coatom.1, ?_, ?_⟩
      · intro heq
        have h1 : (⟨cubeLowerFacet c i, (hfacets i).1.1⟩ : {F // IsExposedFace Q F}) =
            ⟨Q, isExposedFace_self Q⟩ := by
          apply e.injective; apply Subtype.ext; rw [heq, orderIso_map_top]
        exact hlow_coatom.2.1 (congrArg Subtype.val h1)
      · intro G hG hsub
        have hsub' : cubeLowerFacet c i ⊆ (e.symm ⟨G, hG⟩).1 := by
          have hsub_le : e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩ ≤
              (⟨G, hG⟩ : {S // IsExposedFace (unitCube d) S}) := hsub
          have h1 := e.symm.monotone hsub_le
          rw [e.symm_apply_apply] at h1
          exact h1
        rcases hlow_coatom.2.2 _ (e.symm ⟨G, hG⟩).2 hsub' with h1 | h1
        · left
          have h2 : e.symm ⟨G, hG⟩ = ⟨cubeLowerFacet c i, (hfacets i).1.1⟩ := Subtype.ext h1
          have := congrArg (fun x => (e x).1) h2
          simpa using this
        · right
          have h2 : e.symm ⟨G, hG⟩ = ⟨Q, isExposedFace_self Q⟩ := Subtype.ext h1
          have := congrArg (fun x => (e x).1) h2
          simpa [orderIso_map_top] using this
    obtain ⟨π, β, hπβ⟩ := (unitCube_coatom_iff (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).2).mp he_low_coatom
    have he_up_coatom :
        (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).1.Nonempty ∧
        (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).1 ≠ unitCube d ∧
        ∀ G, IsExposedFace (unitCube d) G →
          (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).1 ⊆ G →
          G = (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).1 ∨ G = unitCube d := by
      refine ⟨(orderIso_nonempty_iff e _).mp hup_coatom.1, ?_, ?_⟩
      · intro heq
        have h1 : (⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩ : {F // IsExposedFace Q F}) =
            ⟨Q, isExposedFace_self Q⟩ := by
          apply e.injective; apply Subtype.ext; rw [heq, orderIso_map_top]
        exact hup_coatom.2.1 (congrArg Subtype.val h1)
      · intro G hG hsub
        have hsub' : cubeUpperFacet c i ⊆ (e.symm ⟨G, hG⟩).1 := by
          have hsub_le : e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩ ≤
              (⟨G, hG⟩ : {S // IsExposedFace (unitCube d) S}) := hsub
          have h1 := e.symm.monotone hsub_le
          rw [e.symm_apply_apply] at h1
          exact h1
        rcases hup_coatom.2.2 _ (e.symm ⟨G, hG⟩).2 hsub' with h1 | h1
        · left
          have h2 : e.symm ⟨G, hG⟩ = ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩ := Subtype.ext h1
          have := congrArg (fun x => (e x).1) h2
          simpa using this
        · right
          have h2 : e.symm ⟨G, hG⟩ = ⟨Q, isExposedFace_self Q⟩ := Subtype.ext h1
          have := congrArg (fun x => (e x).1) h2
          simpa [orderIso_map_top] using this
    obtain ⟨π', β', hπβ'⟩ := (unitCube_coatom_iff (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).2).mp he_up_coatom
    have hdisj : Disjoint (unitFacet d π β) (unitFacet d π' β') := by
      rw [← hπβ, ← hπβ', ← orderIso_disjoint_iff e]
      exact (hfacets i).2.2
    obtain ⟨rfl, hβne⟩ := (unitFacet_disjoint_iff π π' β β').mp hdisj
    have hβ' : β' = !β := bool_eq_not_of_ne hβne.symm
    rw [hβ'] at hπβ'
    exact ⟨π, β, hπβ, hπβ'⟩
  choose π β hπ_low hπ_up using hpair_map
  have hπ_inj : Function.Injective π := by
    intro i j hij
    by_contra hne
    by_cases hβ : β i = β j
    · have heq_e : e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩ =
          e ⟨cubeLowerFacet c j, (hfacets j).1.1⟩ :=
        Subtype.ext (by rw [hπ_low i, hπ_low j, hij, hβ])
      have hfeq : cubeLowerFacet c i = cubeLowerFacet c j := congrArg Subtype.val (e.injective heq_e)
      let ψ : (Fin d → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun w => ![w i, w j]
          map_add' := fun w₁ w₂ => by ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [vec2_zero, vec2_one]
          map_smul' := fun r w => by ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [vec2_zero, vec2_one] }
      have hψ_surj : Function.Surjective ψ := by
        intro y
        refine ⟨y 0 • stdVec i + y 1 • stdVec j, ?_⟩
        ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp [ψ, stdVec, hne, vec2_zero]
        · simp [ψ, stdVec, Ne.symm hne, vec2_one]
      have hker_le : vectorSpan ℝ (cubeLowerFacet c i) ≤ LinearMap.ker ψ := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro u ⟨x, hx, y, hy, rfl⟩
        have hxj : x ∈ cubeLowerFacet c j := hfeq ▸ hx
        have hyj : y ∈ cubeLowerFacet c j := hfeq ▸ hy
        change ψ (x -ᵥ y) = 0
        ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp [ψ, vsub_eq_sub, hx.2, hy.2, vec2_zero]
        · simp [ψ, vsub_eq_sub, hxj.2, hyj.2, vec2_one]
      have hrank := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hψ_surj, Submodule.topEquiv.finrank_eq, finrank_fin_fun_real,
        finrank_fin_fun_real] at hrank
      have hdim_le : affineDim (cubeLowerFacet c i) ≤ d - 2 := by
        have := Submodule.finrank_mono hker_le
        unfold affineDim
        omega
      have hdim_eq : affineDim (cubeLowerFacet c i) + 1 = affineDim Q := (hfacets i).1.2.2.2
      rw [affineDim_eq_of_isConvexBody hQ_body] at hdim_eq
      omega
    · have hβ' : β j = !β i := bool_eq_not_of_ne (Ne.symm hβ)
      have heq_e : e ⟨cubeLowerFacet c j, (hfacets j).1.1⟩ =
          e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩ :=
        Subtype.ext (by rw [hπ_low j, hπ_up i, hij, hβ'])
      have hfeq : cubeLowerFacet c j = cubeUpperFacet c i := congrArg Subtype.val (e.injective heq_e)
      have h0_mem : (0 : Fin d → ℝ) ∈ cubeLowerFacet c j := by
        refine ⟨⟨fun _ => le_refl _, fun k => ?_⟩, rfl⟩
        simp
      rw [hfeq] at h0_mem
      have h0_up := h0_mem.2
      simp at h0_up
  let π_eq : Fin d ≃ Fin d := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  -- Index vertices of `Q` by `S : Finset (Fin d)`
  let bitOf : Finset (Fin d) → (Fin d → Bool) := fun S k =>
    if π_eq.symm k ∈ S then !(β (π_eq.symm k)) else β (π_eq.symm k)
  let vS : Finset (Fin d) → (Fin d → ℝ) := fun S => vQ (bitOf S)
  have hbit_surj : Function.Surjective bitOf := by
    intro b
    refine ⟨Finset.univ.filter (fun i => b (π i) = !β i), ?_⟩
    ext k
    simp only [bitOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have hπk : π (π_eq.symm k) = k := π_eq.apply_symm_apply k
    rw [hπk]
    cases hb : b k <;> cases hβ : β (π_eq.symm k) <;> simp
  have hvS_range : Q.extremePoints ℝ = Set.range vS := by
    rw [hQ_vert_eq]
    ext x; constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨S, rfl⟩ := hbit_surj b
      exact ⟨S, rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨bitOf S, rfl⟩
  have hvS_low : ∀ S i, i ∉ S → vS S ∈ cubeLowerFacet c i := by
    intro S i hi
    have hsub : ({vS S} : Set _) ⊆ cubeLowerFacet c i := by
      rw [← hvQ_eq (bitOf S)]
      change (e.symm ⟨{unitVertex (bitOf S)}, _⟩) ≤ ⟨cubeLowerFacet c i, (hfacets i).1.1⟩
      rw [← e.map_rel_iff, e.apply_symm_apply]
      change {unitVertex (bitOf S)} ⊆ (e ⟨cubeLowerFacet c i, (hfacets i).1.1⟩).1
      rw [hπ_low i, Set.singleton_subset_iff, mem_unitFacet_iff]
      refine ⟨unitVertex_mem_unitCube (bitOf S), ?_⟩
      have hsym : π_eq.symm (π i) = i := π_eq.symm_apply_apply i
      have hbit : bitOf S (π i) = β i := by simp only [bitOf, hsym, hi, ↓reduceIte]
      simp only [unitVertex, hbit]
    exact hsub rfl
  have hvS_up : ∀ S i, i ∈ S → vS S ∈ cubeUpperFacet c i := by
    intro S i hi
    have hsub : ({vS S} : Set _) ⊆ cubeUpperFacet c i := by
      rw [← hvQ_eq (bitOf S)]
      change (e.symm ⟨{unitVertex (bitOf S)}, _⟩) ≤ ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩
      rw [← e.map_rel_iff, e.apply_symm_apply]
      change {unitVertex (bitOf S)} ⊆ (e ⟨cubeUpperFacet c i, (hfacets i).2.1.1⟩).1
      rw [hπ_up i, Set.singleton_subset_iff, mem_unitFacet_iff]
      refine ⟨unitVertex_mem_unitCube (bitOf S), ?_⟩
      have hsym : π_eq.symm (π i) = i := π_eq.symm_apply_apply i
      have hbit : bitOf S (π i) = !β i := by simp only [bitOf, hsym, hi, ↓reduceIte]
      simp only [unitVertex, hbit]
    exact hsub rfl
  have hvS_strict_low : ∀ S i, i ∉ S → vS S i = 0 ∧ upperLin c i (vS S) < 1 := by
    intro S i hi
    have hlow := hvS_low S i hi
    refine ⟨hlow.2, lt_of_le_of_ne (hlow.1.2 i) ?_⟩
    intro h1
    exact Set.disjoint_left.mp (hfacets i).2.2 hlow ⟨hlow.1, h1⟩
  have hvS_strict_up : ∀ S i, i ∈ S → 0 < vS S i ∧ upperLin c i (vS S) = 1 := by
    intro S i hi
    have hup := hvS_up S i hi
    refine ⟨lt_of_le_of_ne (hup.1.1 i) ?_, hup.2⟩
    intro h0
    exact Set.disjoint_left.mp (hfacets i).2.2 ⟨hup.1, h0.symm⟩ hup
  -- Exact illumination criterion at `vS S`
  have hillum_vS : ∀ (S : Finset (Fin d)) (w : Fin d → ℝ),
      Illuminates Q w (vS S) ↔ (∀ i, i ∉ S → 0 < w i) ∧ (∀ i, i ∈ S → upperLin c i w < 0) := by
    intro S w
    constructor
    · rintro ⟨_, ε, hε, hmem⟩
      rw [interior_cubeNormalBody] at hmem
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := hmem.1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hvS_strict_low S i hi).1, zero_add] at h1
        exact (mul_pos_iff_of_pos_left hε).mp h1
      · have h2 := hmem.2 i
        rw [map_add, map_smul, smul_eq_mul, (hvS_strict_up S i hi).2] at h2
        nlinarith
    · rintro ⟨hpos, hneg⟩
      have hw_ne : w ≠ 0 := by
        intro h0
        let i0 : Fin d := ⟨0, by omega⟩
        by_cases hi0 : i0 ∈ S
        · have := hneg i0 hi0; rw [h0, map_zero] at this; linarith
        · have := hpos i0 hi0; rw [h0] at this; simp at this
      refine ⟨hw_ne, ?_⟩
      let δ : Fin d → ℝ := fun i =>
        if h : i ∈ S then (vS S i) / (1 + |w i|)
        else (1 - upperLin c i (vS S)) / (1 + |upperLin c i w|)
      have hδ_pos : ∀ i : Fin d, 0 < δ i := fun i => by
        simp only [δ]
        split_ifs with hi
        · have := (hvS_strict_up S i hi).1; positivity
        · have := (hvS_strict_low S i hi).2; have : 0 < 1 - upperLin c i (vS S) := by linarith
          positivity
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let m := Finset.univ.inf' hne δ
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ => hδ_pos i
      refine ⟨m / 2, by linarith, ?_⟩
      rw [interior_cubeNormalBody]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ S
        · have hle : m ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
          dsimp only [δ] at hle
          rw [dif_pos hi] at hle
          have hdenom : 0 < 1 + |w i| := by positivity
          have hm_lt : m / 2 < vS S i / (1 + |w i|) := by linarith
          have h1 : (m / 2) * (1 + |w i|) < vS S i := (lt_div_iff₀ hdenom).mp hm_lt
          rw [mul_add, mul_one] at h1
          have h2 : -(m / 2 * |w i|) ≤ m / 2 * w i := by
            have := mul_le_mul_of_nonneg_left (neg_abs_le (w i)) (by linarith : (0 : ℝ) ≤ m / 2)
            rwa [mul_neg] at this
          linarith [h1, h2, hm_pos]
        · rw [(hvS_strict_low S i hi).1, zero_add]
          exact mul_pos (by linarith) (hpos i hi)
      · rw [map_add, map_smul, smul_eq_mul]
        by_cases hi : i ∈ S
        · rw [(hvS_strict_up S i hi).2]
          have : m / 2 * upperLin c i w < 0 := mul_neg_of_pos_of_neg (by linarith) (hneg i hi)
          linarith
        · have hle : m ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
          dsimp only [δ] at hle
          rw [dif_neg hi] at hle
          have hdenom : 0 < 1 + |upperLin c i w| := by positivity
          have hm_lt : m / 2 < (1 - upperLin c i (vS S)) / (1 + |upperLin c i w|) := by linarith
          have h1 : (m / 2) * (1 + |upperLin c i w|) < 1 - upperLin c i (vS S) :=
            (lt_div_iff₀ hdenom).mp hm_lt
          rw [mul_add, mul_one] at h1
          have h2 : m / 2 * upperLin c i w ≤ m / 2 * |upperLin c i w| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith : (0 : ℝ) ≤ m / 2)
          linarith [h1, h2, hm_pos]
  -- Prove both inequalities between `illuminationNumber Q` and `minDirSubsetCover (arrowOf c)`
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by
    rw [finrank_fin_fun_real]; omega
  apply le_antisymm
  · -- Upper bound: `illuminationNumber Q ≤ minDirSubsetCover (arrowOf c)`
    have hcov_ne : {n : ℕ | ∃ F : Finset (Finset (Fin d)), F.card ≤ n ∧
        ∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers (arrowOf c) T S}.Nonempty := by
      refine ⟨(Finset.univ : Finset (Finset (Fin d))).card, Finset.univ, le_refl _, fun S => ?_⟩
      exact ⟨S, Finset.mem_univ S, Finset.Subset.refl S, fun i hi => by simp at hi⟩
    obtain ⟨F, hF_card, hF_cov⟩ := Nat.sInf_mem hcov_ne
    let B : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, c i j
    have hB_ge : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, c i j ≤ B := fun i => by
      have h1 : ∑ j ∈ Finset.univ.erase i, c i j ≤ ∑ j : Fin d, c i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          (fun j _ _ => hc_nonneg i j)
      have h2 : ∑ j : Fin d, c i j ≤ ∑ k : Fin d, ∑ j : Fin d, c k j :=
        Finset.single_le_sum (f := fun k => ∑ j : Fin d, c k j)
          (fun k _ => Finset.sum_nonneg fun j _ => hc_nonneg k j)
          (Finset.mem_univ i)
      dsimp only [B]
      linarith
    let posPairs : Finset (Fin d × Fin d) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p => 0 < c p.1 p.2
    let M : ℝ := 1 + B + ∑ p ∈ posPairs, (1 + B) / c p.1 p.2
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, c i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc_nonneg i j
      dsimp only [B]
      linarith
    have hsum_pos_nn : 0 ≤ ∑ p ∈ posPairs, (1 + B) / c p.1 p.2 :=
      Finset.sum_nonneg fun p hp =>
        div_nonneg (by linarith : 0 ≤ 1 + B) (le_of_lt (Finset.mem_filter.mp hp).2)
    have hM_gt_B : B < M := by dsimp only [M]; linarith
    have hM_gt_one : 1 < M := by dsimp only [M]; linarith
    have hM_mul : ∀ i j : Fin d, 0 < c i j → 1 + B < c i j * M := by
      intro i j hcij
      have hmem : (i, j) ∈ posPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hcij⟩
      have hle : (1 + B) / c i j ≤ ∑ p ∈ posPairs, (1 + B) / c p.1 p.2 :=
        Finset.single_le_sum (f := fun p : Fin d × Fin d => (1 + B) / c p.1 p.2)
          (fun p hp => div_nonneg (by linarith : 0 ≤ 1 + B) (le_of_lt (Finset.mem_filter.mp hp).2))
          hmem
      have hlt : (1 + B) / c i j < M := by dsimp only [M]; linarith
      calc 1 + B = c i j * ((1 + B) / c i j) := (mul_div_cancel₀ _ (ne_of_gt hcij)).symm
        _ < c i j * M := mul_lt_mul_of_pos_left hlt hcij
    let wOf : Finset (Fin d) → (Fin d → ℝ) := fun T j => if j ∈ T then -M else 1
    let D : Finset (Fin d → ℝ) := F.image wOf
    have hD_illum : IlluminatesSet Q D (Q.extremePoints ℝ) := by
      intro x hx
      rw [hvS_range] at hx
      obtain ⟨S, rfl⟩ := hx
      obtain ⟨T, hTF, hTsub, hTcov⟩ := hF_cov S
      refine ⟨wOf T, Finset.mem_image_of_mem wOf hTF, ?_⟩
      rw [hillum_vS]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hiT : i ∉ T := fun h => hi (hTsub h)
        simp [wOf, hiT]
      · change wOf T i + ∑ j ∈ Finset.univ.erase i, c i j * wOf T j < 0
        have hterm_le : ∀ j : Fin d, c i j * wOf T j ≤ c i j := fun j => by
          have hw_le : wOf T j ≤ 1 := by
            simp only [wOf]; split_ifs <;> linarith
          have := mul_le_mul_of_nonneg_left hw_le (hc_nonneg i j)
          simpa using this
        by_cases hiT : i ∈ T
        · have hwi : wOf T i = -M := by simp [wOf, hiT]
          have hsum_le : ∑ j ∈ Finset.univ.erase i, c i j * wOf T j ≤
              ∑ j ∈ Finset.univ.erase i, c i j :=
            Finset.sum_le_sum fun j _ => hterm_le j
          linarith [hB_ge i]
        · obtain ⟨j₀, hj₀T, hj₀ne, hcij₀⟩ := hTcov i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩)
          have hj₀_er : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hj₀ne, Finset.mem_univ j₀⟩
          rw [← Finset.add_sum_erase _ _ hj₀_er]
          have hwi : wOf T i = 1 := by simp [wOf, hiT]
          have hwj₀ : wOf T j₀ = -M := by simp [wOf, hj₀T]
          have hrest_le : ∑ j ∈ (Finset.univ.erase i).erase j₀, c i j * wOf T j ≤ B := by
            calc ∑ j ∈ (Finset.univ.erase i).erase j₀, c i j * wOf T j
                ≤ ∑ j ∈ (Finset.univ.erase i).erase j₀, c i j :=
                  Finset.sum_le_sum fun j _ => hterm_le j
              _ ≤ ∑ j ∈ Finset.univ.erase i, c i j :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    (fun j _ _ => hc_nonneg i j)
              _ ≤ B := hB_ge i
          rw [hwi, hwj₀, mul_neg]
          linarith [hM_mul i j₀ hcij₀]
    rw [← minLights_extremePoints_eq_illuminationNumber hdim hQ_body hQ_poly]
    exact le_trans (minLights_le_of_illuminatesSet hD_illum) (le_trans Finset.card_image_le hF_card)
  · -- Lower bound: `minDirSubsetCover (arrowOf c) ≤ illuminationNumber Q`
    have hvert_sub : Q.extremePoints ℝ ⊆ Q := fun x hx => hx.1
    obtain ⟨D, hD_card, hD_illum⟩ := exists_minLights_attained hdim hQ_body hvert_sub
    rw [minLights_extremePoints_eq_illuminationNumber hdim hQ_body hQ_poly] at hD_card
    let TOf : (Fin d → ℝ) → Finset (Fin d) := fun w => Finset.univ.filter fun j => w j < 0
    let F : Finset (Finset (Fin d)) := D.image TOf
    refine Nat.sInf_le ⟨F, le_trans Finset.card_image_le (le_of_eq hD_card), fun S => ?_⟩
    have hvS_mem : vS S ∈ Q.extremePoints ℝ := by rw [hvS_range]; exact ⟨S, rfl⟩
    obtain ⟨w, hwD, hwillum⟩ := hD_illum (vS S) hvS_mem
    obtain ⟨hpos, hneg⟩ := (hillum_vS S w).mp hwillum
    refine ⟨TOf w, Finset.mem_image_of_mem TOf hwD, ?_, ?_⟩
    · intro j hj
      have hwj : w j < 0 := (Finset.mem_filter.mp hj).2
      by_contra hjS
      linarith [hpos j hjS]
    · intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiT⟩
      have hwi : 0 ≤ w i := by
        by_contra hlt
        push_neg at hlt
        exact hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hlt : w i + ∑ j ∈ Finset.univ.erase i, c i j * w j < 0 := hneg i hiS
      have hsum_neg : ∑ j ∈ Finset.univ.erase i, c i j * w j < 0 := by linarith
      have hexj : ∃ j ∈ Finset.univ.erase i, c i j * w j < 0 := by
        by_contra hall
        push_neg at hall
        have := Finset.sum_nonneg hall
        linarith
      obtain ⟨j, hj_er, hprod⟩ := hexj
      have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
      have hcij : 0 < c i j := by
        apply lt_of_le_of_ne (hc_nonneg i j)
        intro h0; rw [← h0, zero_mul] at hprod; linarith
      have hwj : w j < 0 := by nlinarith
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj⟩, Ne.symm hji, hcij⟩

/-! ### Non-Parallelogram Convex Quadrilaterals in `ℝ²` -/

private lemma three_le_illuminationNumber_dim2 {K : Set (Fin 2 → ℝ)} (hK : IsConvexBody K) :
    3 ≤ illuminationNumber K := by
  by_contra hlt
  have hle2 : illuminationNumber K ≤ 2 := by omega
  have hdim : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [finrank_fin_fun_real]; omega
  obtain ⟨U, hU_card, hU_illum⟩ :=
    exists_minLights_attained hdim hK hK.frontier_subset
  have hU_le2 : U.card ≤ 2 := by rw [hU_card]; exact hle2
  have hex_pair : ∃ v₁ v₂ : Fin 2 → ℝ, ∀ v ∈ U, v = v₁ ∨ v = v₂ := by
    by_cases h0 : U = ∅
    · exact ⟨0, 0, fun v hv => False.elim (by simp [h0] at hv)⟩
    · obtain ⟨v₁, hv₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      let U₁ := U.erase v₁
      have hU₁_le1 : U₁.card ≤ 1 := by
        dsimp only [U₁]
        rw [Finset.card_erase_of_mem hv₁]
        omega
      by_cases h1 : U₁ = ∅
      · refine ⟨v₁, v₁, fun v hv => Or.inl ?_⟩
        by_contra hne
        have : v ∈ U₁ := Finset.mem_erase.mpr ⟨hne, hv⟩
        simp [h1] at this
      · obtain ⟨v₂, hv₂⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        refine ⟨v₁, v₂, fun v hv => ?_⟩
        by_cases heq1 : v = v₁
        · exact Or.inl heq1
        · right
          have hvU₁ : v ∈ U₁ := Finset.mem_erase.mpr ⟨heq1, hv⟩
          have hcard1 : U₁.card = 1 := le_antisymm hU₁_le1 (Finset.card_pos.mpr ⟨v₂, hv₂⟩)
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          rw [hw, Finset.mem_singleton] at hvU₁ hv₂
          exact hvU₁.trans hv₂.symm
  obtain ⟨v₁, v₂, hU_sub⟩ := hex_pair
  let ℓ₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    if v₁ = 0 then
      { toFun := fun x => x 0
        map_add' := fun x y => rfl
        map_smul' := fun r x => rfl }
    else
      { toFun := fun x => -(v₁ 1) * x 0 + (v₁ 0) * x 1
        map_add' := fun x y => by simp; ring
        map_smul' := fun r x => by simp; ring }
  have hℓ₀_ne : ℓ₀ ≠ 0 := by
    by_cases hv10 : v₁ = 0
    · intro h0
      have := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f ![1, 0]) h0
      simp [ℓ₀, hv10, vec2_zero, vec2_one] at this
    · intro h0
      by_cases h00 : v₁ 0 = 0
      · have h01 : v₁ 1 ≠ 0 := by
          intro h1; apply hv10; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [h00, h1]
        have := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f ![1, 0]) h0
        simp [ℓ₀, hv10, vec2_zero, vec2_one] at this
        exact h01 this
      · have := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f ![0, 1]) h0
        simp [ℓ₀, hv10, vec2_zero, vec2_one] at this
        exact h00 this
  have hℓ₀_v1 : ℓ₀ v₁ = 0 := by
    by_cases hv10 : v₁ = 0
    · subst hv10; simp [ℓ₀]
    · simp only [ℓ₀, hv10, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]; ring
  let ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := if 0 ≤ ℓ₀ v₂ then ℓ₀ else -ℓ₀
  have hℓ_ne : ℓ ≠ 0 := by
    simp only [ℓ]; split_ifs
    · exact hℓ₀_ne
    · exact neg_ne_zero.mpr hℓ₀_ne
  have hℓ_v1 : ℓ v₁ = 0 := by
    simp only [ℓ]; split_ifs <;> simp [hℓ₀_v1]
  have hℓ_v2 : 0 ≤ ℓ v₂ := by
    simp only [ℓ]; split_ifs with h
    · exact h
    · simp; linarith
  obtain ⟨x, hxK, hxmax⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty ℓ.continuous_of_finiteDimensional.continuousOn
  have hx_fr : x ∈ frontier K := by
    rw [hK.frontier_eq_sdiff]
    refine ⟨hxK, fun hxint => ?_⟩
    have hexw : ∃ w, 0 < ℓ w := by
      have hexne : ∃ w, ℓ w ≠ 0 := by
        by_contra h; push_neg at h; exact hℓ_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hexne
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · exact ⟨-w, by rw [map_neg]; linarith⟩
      · exact ⟨w, hgt⟩
    obtain ⟨w, hw⟩ := hexw
    rw [mem_interior_ball_iff] at hxint
    obtain ⟨r, hr, hball⟩ := hxint
    let t := r / (2 * (1 + ‖w‖))
    have ht_pos : 0 < t := by positivity
    have hmem : x + t • w ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hdenom : 0 < 1 + ‖w‖ := by positivity
      calc t * ‖w‖ < t * (1 + ‖w‖) := by nlinarith
        _ = r / 2 := by simp only [t]; field_simp [ne_of_gt hdenom] <;> ring
        _ < r := by linarith
    have hle : ℓ (x + t • w) ≤ ℓ x := hxmax hmem
    rw [map_add, map_smul, smul_eq_mul] at hle
    nlinarith
  obtain ⟨v, hvU, hvillum⟩ := hU_illum x hx_fr
  have hℓv_neg : ℓ v < 0 :=
    (illuminates_iff_normalCone hK hx_fr hvillum.1).mp hvillum ℓ (fun y hy => hxmax hy) hℓ_ne
  rcases hU_sub v hvU with rfl | rfl <;> linarith

private lemma affine_dependence_four_dim2 (v₁ v₂ v₃ v₄ : Fin 2 → ℝ) (h12 : v₁ ≠ v₂) :
    ∃ c₁ c₂ c₃ c₄ : ℝ,
      (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0) ∧
      c₁ + c₂ + c₃ + c₄ = 0 ∧
      c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ = 0 := by
  let u₁ := v₂ - v₁
  let u₂ := v₃ - v₁
  let u₃ := v₄ - v₁
  let d₁ := u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0
  let d₂ := -(u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0)
  let d₃ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  by_cases hd : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0
  · refine ⟨-(d₁ + d₂ + d₃), d₁, d₂, d₃, ?_, by ring, ?_⟩
    · rcases hd with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [d₁, d₂, d₃, u₁, u₂, u₃] <;> ring
  · push_neg at hd
    rcases hd with ⟨_, _, hd3⟩
    have hu1_ne : u₁ ≠ 0 := fun h => h12 (sub_eq_zero.mp h).symm
    by_cases h0 : u₁ 0 ≠ 0
    · refine ⟨-(u₂ 0 - u₁ 0), u₂ 0, -u₁ 0, 0, Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr h0))),
        by ring, ?_⟩
      ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
      · simp [u₁, u₂]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply]
        have h : -(u₂ 0 - u₁ 0) * v₁ 1 + u₂ 0 * v₂ 1 + -(u₁ 0) * v₃ 1 = -d₃ := by
          simp only [d₃, u₁, u₂, Pi.sub_apply]; ring
        linarith [h, hd3]
    · push_neg at h0
      have h1 : u₁ 1 ≠ 0 := by
        intro h1; apply hu1_ne; ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [h0, h1]
      refine ⟨-(u₂ 1 - u₁ 1), u₂ 1, -u₁ 1, 0, Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr h1))),
        by ring, ?_⟩
      ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply]
        have h : -(u₂ 1 - u₁ 1) * v₁ 0 + u₂ 1 * v₂ 0 + -(u₁ 1) * v₃ 0 = d₃ := by
          simp only [d₃, u₁, u₂, Pi.sub_apply]; ring
        linarith [h, hd3]
      · simp [u₁, u₂]; ring

private lemma not_convex_comb_of_extremePoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : Set E} (hconv : Convex ℝ Q) {v a b c : E}
    (hv : v ∈ Q.extremePoints ℝ) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hva : a ≠ v) (hvb : b ≠ v) (hvc : c ≠ v)
    {wa wb wc : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc)
    (hsum : wa + wb + wc = 1) (hcomb : wa • a + wb • b + wc • c = v) : False := by
  have hQ' : Convex ℝ (Q \ {v}) := convex_diff_extremePoint hconv hv
  have hmem : wa • a + wb • b + wc • c ∈ Q \ {v} := by
    by_cases hbc : wb + wc = 0
    · have hwb0 : wb = 0 := by linarith
      have hwc0 : wc = 0 := by linarith
      have hwa1 : wa = 1 := by linarith
      rw [hwa1, hwb0, hwc0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact ⟨ha, hva⟩
    · have hbc_pos : 0 < wb + wc := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      let q := (wb / (wb + wc)) • b + (wc / (wb + wc)) • c
      have hq : q ∈ Q \ {v} :=
        hQ' ⟨hb, hvb⟩ ⟨hc, hvc⟩ (div_nonneg hwb (le_of_lt hbc_pos))
          (div_nonneg hwc (le_of_lt hbc_pos)) (by rw [← add_div, div_self hbc])
      have hcomb' : wa • a + wb • b + wc • c = wa • a + (wb + wc) • q := by
        simp only [q, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]
      rw [hcomb']
      exact hQ' ⟨ha, hva⟩ hq hwa (le_of_lt hbc_pos) (by linarith)
  rw [hcomb] at hmem
  exact hmem.2 rfl

private lemma no_neg1_of_four {Q : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Q)
    {w₁ w₂ w₃ w₄ : Fin 2 → ℝ} {k₁ k₂ k₃ k₄ : ℝ}
    (hw1 : w₁ ∈ Q.extremePoints ℝ) (hw2 : w₂ ∈ Q) (hw3 : w₃ ∈ Q) (hw4 : w₄ ∈ Q)
    (h21 : w₂ ≠ w₁) (h31 : w₃ ≠ w₁) (h41 : w₄ ≠ w₁)
    (hk1 : k₁ < 0) (hk2 : 0 ≤ k₂) (hk3 : 0 ≤ k₃) (hk4 : 0 ≤ k₄)
    (hs : k₁ + k₂ + k₃ + k₄ = 0)
    (hc : k₁ • w₁ + k₂ • w₂ + k₃ • w₃ + k₄ • w₄ = 0) : False := by
  have hpos : 0 < -k₁ := by linarith
  refine not_convex_comb_of_extremePoint hconv hw1 hw2 hw3 hw4 h21 h31 h41
    (div_nonneg hk2 (le_of_lt hpos)) (div_nonneg hk3 (le_of_lt hpos))
    (div_nonneg hk4 (le_of_lt hpos)) ?_ ?_
  · simp only [← add_div]
    rw [div_eq_iff (ne_of_gt hpos)]
    linarith
  · ext i
    have hi := congrFun hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    simp only [div_mul_eq_mul_div, ← add_div]
    rw [div_eq_iff (ne_of_gt hpos)]
    linarith [show w₁ i * -k₁ = -(k₁ * w₁ i) by ring]

private lemma no_pos1_of_four {Q : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Q)
    {w₁ w₂ w₃ w₄ : Fin 2 → ℝ} {k₁ k₂ k₃ k₄ : ℝ}
    (hw1 : w₁ ∈ Q.extremePoints ℝ) (hw2 : w₂ ∈ Q) (hw3 : w₃ ∈ Q) (hw4 : w₄ ∈ Q)
    (h21 : w₂ ≠ w₁) (h31 : w₃ ≠ w₁) (h41 : w₄ ≠ w₁)
    (hk1 : 0 < k₁) (hk2 : k₂ ≤ 0) (hk3 : k₃ ≤ 0) (hk4 : k₄ ≤ 0)
    (hs : k₁ + k₂ + k₃ + k₄ = 0)
    (hc : k₁ • w₁ + k₂ • w₂ + k₃ • w₃ + k₄ • w₄ = 0) : False := by
  refine no_neg1_of_four hconv hw1 hw2 hw3 hw4 h21 h31 h41
    (k₁ := -k₁) (k₂ := -k₂) (k₃ := -k₃) (k₄ := -k₄)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  simp only [neg_smul]
  have hneg : -(k₁ • w₁) + -(k₂ • w₂) + -(k₃ • w₃) + -(k₄ • w₄) =
      -(k₁ • w₁ + k₂ • w₂ + k₃ • w₃ + k₄ • w₄) := by abel
  rw [hneg, hc, neg_zero]

private lemma mk_diag_of_four {Q : Set (Fin 2 → ℝ)} {v₁ v₂ v₃ v₄ a b c d : Fin 2 → ℝ}
    {ka kb kc kd : ℝ}
    (hset : ({a, b, c, d} : Set (Fin 2 → ℝ)) = {v₁, v₂, v₃, v₄})
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hka : 0 < ka) (hkc : 0 < kc) (hkb : kb < 0) (hkd : kd < 0)
    (hs : ka + kb + kc + kd = 0)
    (hcm : ka • a + kb • b + kc • c + kd • d = 0) :
    ∃ a' b' c' d' : Fin 2 → ℝ,
      ({a', b', c', d'} : Set (Fin 2 → ℝ)) = {v₁, v₂, v₃, v₄} ∧
      a' ∈ Q ∧ b' ∈ Q ∧ c' ∈ Q ∧ d' ∈ Q ∧
      a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d' ∧
      ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        s • a' + (1 - s) • c' = t • b' + (1 - t) • d' := by
  let S := ka + kc
  have hS : 0 < S := by dsimp only [S]; linarith
  have hS' : -(kb + kd) = S := by dsimp only [S]; linarith
  refine ⟨a, b, c, d, hset, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
    ka / S, (-kb) / S, div_pos hka hS, (div_lt_one hS).mpr (by dsimp only [S]; linarith),
    div_pos (by linarith) hS, (div_lt_one hS).mpr (by linarith [hS']), ?_⟩
  ext i
  have hi := congrFun hcm i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  have h1 : 1 - ka / S = kc / S := by
    rw [one_sub_div (ne_of_gt hS)]; congr 1; dsimp only [S]; linarith
  have h2 : 1 - (-kb) / S = (-kd) / S := by
    rw [one_sub_div (ne_of_gt hS)]; congr 1; dsimp only [S]; linarith
  rw [h1, h2]
  simp only [div_mul_eq_mul_div, ← add_div, neg_mul]
  congr 1
  linarith

private lemma no_three_dep_of_four {Q : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Q)
    {w₁ w₂ w₃ w₄ : Fin 2 → ℝ} {k₁ k₂ k₃ : ℝ}
    (hw1 : w₁ ∈ Q.extremePoints ℝ) (hw2 : w₂ ∈ Q.extremePoints ℝ)
    (hw3 : w₃ ∈ Q.extremePoints ℝ) (hw4 : w₄ ∈ Q)
    (h12' : w₁ ≠ w₂) (h13' : w₁ ≠ w₃) (h14' : w₁ ≠ w₄)
    (h23' : w₂ ≠ w₃) (h24' : w₂ ≠ w₄) (h34' : w₃ ≠ w₄)
    (hne3 : k₁ ≠ 0 ∨ k₂ ≠ 0 ∨ k₃ ≠ 0)
    (hs3 : k₁ + k₂ + k₃ = 0)
    (hc3 : k₁ • w₁ + k₂ • w₂ + k₃ • w₃ = 0) : False := by
  rcases lt_or_ge k₁ 0 with h1 | h1
  · rcases lt_or_ge k₂ 0 with h2 | h2
    · exact no_pos1_of_four hconv (k₁ := k₃) (k₂ := k₁) (k₃ := k₂) (k₄ := 0)
        hw3 hw1.1 hw2.1 hw4 h13' h23' h34'.symm
        (by linarith) (le_of_lt h1) (le_of_lt h2) (le_refl 0)
        (by linarith) (by rw [zero_smul, add_zero, ← hc3]; abel)
    · rcases lt_or_ge k₃ 0 with h3 | h3
      · exact no_pos1_of_four hconv (k₁ := k₂) (k₂ := k₁) (k₃ := k₃) (k₄ := 0)
          hw2 hw1.1 hw3.1 hw4 h12' h23'.symm h24'.symm
          (by linarith) (le_of_lt h1) (le_of_lt h3) (le_refl 0)
          (by linarith) (by rw [zero_smul, add_zero, ← hc3]; abel)
      · exact no_neg1_of_four hconv (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := 0)
          hw1 hw2.1 hw3.1 hw4 h12'.symm h13'.symm h14'.symm
          h1 h2 h3 (le_refl 0)
          (by linarith) (by rw [zero_smul, add_zero, hc3])
  · rcases lt_or_ge k₂ 0 with h2 | h2
    · rcases lt_or_ge k₃ 0 with h3 | h3
      · exact no_pos1_of_four hconv (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := 0)
          hw1 hw2.1 hw3.1 hw4 h12'.symm h13'.symm h14'.symm
          (by linarith) (le_of_lt h2) (le_of_lt h3) (le_refl 0)
          (by linarith) (by rw [zero_smul, add_zero, hc3])
      · exact no_neg1_of_four hconv (k₁ := k₂) (k₂ := k₁) (k₃ := k₃) (k₄ := 0)
          hw2 hw1.1 hw3.1 hw4 h12' h23'.symm h24'.symm
          h2 h1 h3 (le_refl 0)
          (by linarith) (by rw [zero_smul, add_zero, ← hc3]; abel)
    · rcases lt_or_ge k₃ 0 with h3 | h3
      · exact no_neg1_of_four hconv (k₁ := k₃) (k₂ := k₁) (k₃ := k₂) (k₄ := 0)
          hw3 hw1.1 hw2.1 hw4 h13' h23' h34'.symm
          h3 h1 h2 (le_refl 0)
          (by linarith) (by rw [zero_smul, add_zero, ← hc3]; abel)
      · rcases hne3 with h | h | h <;> exact h (by linarith)

private lemma diagonal_intersection_of_four_extremePoints {Q : Set (Fin 2 → ℝ)}
    (hconv : Convex ℝ Q) {v₁ v₂ v₃ v₄ : Fin 2 → ℝ}
    (hv1 : v₁ ∈ Q.extremePoints ℝ) (hv2 : v₂ ∈ Q.extremePoints ℝ)
    (hv3 : v₃ ∈ Q.extremePoints ℝ) (hv4 : v₄ ∈ Q.extremePoints ℝ)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    ∃ a b c d : Fin 2 → ℝ,
      ({a, b, c, d} : Set (Fin 2 → ℝ)) = {v₁, v₂, v₃, v₄} ∧
      a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ d ∈ Q ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        s • a + (1 - s) • c = t • b + (1 - t) • d := by
  obtain ⟨c₁, c₂, c₃, c₄, hne, hsum, hcomb⟩ := affine_dependence_four_dim2 v₁ v₂ v₃ v₄ h12
  have hc1_ne : c₁ ≠ 0 := by
    intro h0; subst h0
    refine no_three_dep_of_four hconv (k₁ := c₂) (k₂ := c₃) (k₃ := c₄)
      hv2 hv3 hv4 hv1.1 h23 h24 h12.symm h34 h13.symm h14.symm
      (by rcases hne with h | h | h | h
          · exact False.elim (h rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h))
      (by linarith) (by simp only [zero_smul, zero_add] at hcomb; exact hcomb)
  have hc2_ne : c₂ ≠ 0 := by
    intro h0; subst h0
    refine no_three_dep_of_four hconv (k₁ := c₁) (k₂ := c₃) (k₃ := c₄)
      hv1 hv3 hv4 hv2.1 h13 h14 h12 h34 h23.symm h24.symm
      (Or.inl hc1_ne) (by linarith)
      (by simp only [zero_smul, add_zero] at hcomb; exact hcomb)
  have hc3_ne : c₃ ≠ 0 := by
    intro h0; subst h0
    refine no_three_dep_of_four hconv (k₁ := c₁) (k₂ := c₂) (k₃ := c₄)
      hv1 hv2 hv4 hv3.1 h12 h14 h13 h24 h23 h34.symm
      (Or.inl hc1_ne) (by linarith)
      (by simp only [zero_smul, add_zero] at hcomb; exact hcomb)
  have hc4_ne : c₄ ≠ 0 := by
    intro h0; subst h0
    refine no_three_dep_of_four hconv (k₁ := c₁) (k₂ := c₂) (k₃ := c₃)
      hv1 hv2 hv3 hv4.1 h12 h13 h14 h23 h24 h34
      (Or.inl hc1_ne) (by linarith)
      (by simp only [zero_smul, add_zero] at hcomb; exact hcomb)
  rcases lt_or_gt_of_ne hc1_ne with h1 | h1 <;>
  rcases lt_or_gt_of_ne hc2_ne with h2 | h2 <;>
  rcases lt_or_gt_of_ne hc3_ne with h3 | h3 <;>
  rcases lt_or_gt_of_ne hc4_ne with h4 | h4
  · linarith
  · exact False.elim (no_pos1_of_four hconv hv4 hv1.1 hv2.1 hv3.1 h14 h24 h34 h4 (le_of_lt h1) (le_of_lt h2) (le_of_lt h3) (by rw [← hsum]; ring) (by rw [← hcomb]; abel))
  · exact False.elim (no_pos1_of_four hconv hv3 hv1.1 hv2.1 hv4.1 h13 h23 h34.symm h3 (le_of_lt h1) (le_of_lt h2) (le_of_lt h4) (by rw [← hsum]; ring) (by rw [← hcomb]; abel))
  · exact mk_diag_of_four (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hv3.1 hv1.1 hv4.1 hv2.1 h13.symm h34 h23.symm h14 h12 h24.symm h3 h4 h1 h2 (by rw [← hsum]; ring) (by rw [← hcomb]; abel)
  · exact False.elim (no_pos1_of_four hconv hv2 hv1.1 hv3.1 hv4.1 h12 h23.symm h24.symm h2 (le_of_lt h1) (le_of_lt h3) (le_of_lt h4) (by rw [← hsum]; ring) (by rw [← hcomb]; abel))
  · exact mk_diag_of_four (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hv2.1 hv1.1 hv4.1 hv3.1 h12.symm h24 h23 h14 h13 h34.symm h2 h4 h1 h3 (by rw [← hsum]; ring) (by rw [← hcomb]; abel)
  · exact mk_diag_of_four (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hv2.1 hv1.1 hv3.1 hv4.1 h12.symm h23 h24 h13 h14 h34 h2 h3 h1 h4 (by rw [← hsum]; ring) (by rw [← hcomb]; abel)
  · exact False.elim (no_neg1_of_four hconv hv1 hv2.1 hv3.1 hv4.1 h12.symm h13.symm h14.symm h1 (le_of_lt h2) (le_of_lt h3) (le_of_lt h4) hsum hcomb)
  · exact False.elim (no_pos1_of_four hconv hv1 hv2.1 hv3.1 hv4.1 h12.symm h13.symm h14.symm h1 (le_of_lt h2) (le_of_lt h3) (le_of_lt h4) hsum hcomb)
  · exact mk_diag_of_four (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hv1.1 hv2.1 hv4.1 hv3.1 h12 h14 h13 h24 h23 h34.symm h1 h4 h2 h3 (by rw [← hsum]; ring) (by rw [← hcomb]; abel)
  · exact mk_diag_of_four rfl hv1.1 hv2.1 hv3.1 hv4.1 h12 h13 h14 h23 h24 h34 h1 h3 h2 h4 hsum hcomb
  · exact False.elim (no_neg1_of_four hconv hv2 hv1.1 hv3.1 hv4.1 h12 h23.symm h24.symm h2 (le_of_lt h1) (le_of_lt h3) (le_of_lt h4) (by rw [← hsum]; ring) (by rw [← hcomb]; abel))
  · exact mk_diag_of_four (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) hv1.1 hv3.1 hv2.1 hv4.1 h13 h12 h14 h23.symm h34 h24 h1 h2 h3 h4 (by rw [← hsum]; ring) (by rw [← hcomb]; abel)
  · exact False.elim (no_neg1_of_four hconv hv3 hv1.1 hv2.1 hv4.1 h13 h23 h34.symm h3 (le_of_lt h1) (le_of_lt h2) (le_of_lt h4) (by rw [← hsum]; ring) (by rw [← hcomb]; abel))
  · exact False.elim (no_neg1_of_four hconv hv4 hv1.1 hv2.1 hv3.1 h14 h24 h34 h4 (le_of_lt h1) (le_of_lt h2) (le_of_lt h3) (by rw [← hsum]; ring) (by rw [← hcomb]; abel))
  · linarith

/-- Every non-parallelogram convex quadrilateral `Q ⊂ ℝ²` has `I(Q) = 3`. -/
theorem nonParallelogramQuad_illuminationNumber {Q : Set (Fin 2 → ℝ)}
    (hQ : IsNonParallelogramQuad Q) :
    illuminationNumber Q = 3 := by
  rcases hQ with ⟨hPoly, hBody, hcard4, hnotPar⟩
  apply le_antisymm _ (three_le_illuminationNumber_dim2 hBody)
  have hdim : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [finrank_fin_fun_real]; omega
  rw [← minLights_extremePoints_eq_illuminationNumber hdim hBody hPoly]
  let V : Finset (Fin 2 → ℝ) := hPoly.extremePoints_finite.toFinset
  have hV_coe : (V : Set (Fin 2 → ℝ)) = Q.extremePoints ℝ :=
    Set.Finite.coe_toFinset _
  have hV_card : V.card = 4 := by
    rw [← hV_coe] at hcard4
    simpa using hcard4
  -- Unpack the 4 distinct vertices of `Q`
  obtain ⟨v₁, hv₁V⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  let V₁ := V.erase v₁
  have hV₁_card : V₁.card = 3 := by dsimp only [V₁]; rw [Finset.card_erase_of_mem hv₁V]; omega
  obtain ⟨v₂, hv₂V₁⟩ := Finset.card_pos.mp (by omega : 0 < V₁.card)
  let V₂ := V₁.erase v₂
  have hV₂_card : V₂.card = 2 := by dsimp only [V₂]; rw [Finset.card_erase_of_mem hv₂V₁]; omega
  obtain ⟨v₃, hv₃V₂⟩ := Finset.card_pos.mp (by omega : 0 < V₂.card)
  let V₃ := V₂.erase v₃
  have hV₃_card : V₃.card = 1 := by dsimp only [V₃]; rw [Finset.card_erase_of_mem hv₃V₂]; omega
  obtain ⟨v₄, hV₃_eq⟩ := Finset.card_eq_one.mp hV₃_card
  have hv₄V₃ : v₄ ∈ V₃ := by rw [hV₃_eq]; exact Finset.mem_singleton_self v₄
  have h12 : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂V₁).1.symm
  have hv₂V : v₂ ∈ V := (Finset.mem_erase.mp hv₂V₁).2
  have h23 : v₂ ≠ v₃ := (Finset.mem_erase.mp hv₃V₂).1.symm
  have hv₃V₁ : v₃ ∈ V₁ := (Finset.mem_erase.mp hv₃V₂).2
  have h13 : v₁ ≠ v₃ := (Finset.mem_erase.mp hv₃V₁).1.symm
  have hv₃V : v₃ ∈ V := (Finset.mem_erase.mp hv₃V₁).2
  have h34 : v₃ ≠ v₄ := (Finset.mem_erase.mp hv₄V₃).1.symm
  have hv₄V₂ : v₄ ∈ V₂ := (Finset.mem_erase.mp hv₄V₃).2
  have h24 : v₂ ≠ v₄ := (Finset.mem_erase.mp hv₄V₂).1.symm
  have hv₄V₁ : v₄ ∈ V₁ := (Finset.mem_erase.mp hv₄V₂).2
  have h14 : v₁ ≠ v₄ := (Finset.mem_erase.mp hv₄V₁).1.symm
  have hv₄V : v₄ ∈ V := (Finset.mem_erase.mp hv₄V₁).2
  have hV_eq : (V : Set (Fin 2 → ℝ)) = {v₁, v₂, v₃, v₄} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hx1 : x = v₁
      · exact Or.inl hx1
      · have hxV₁ : x ∈ V₁ := Finset.mem_erase.mpr ⟨hx1, hx⟩
        by_cases hx2 : x = v₂
        · exact Or.inr (Or.inl hx2)
        · have hxV₂ : x ∈ V₂ := Finset.mem_erase.mpr ⟨hx2, hxV₁⟩
          by_cases hx3 : x = v₃
          · exact Or.inr (Or.inr (Or.inl hx3))
          · have hxV₃ : x ∈ V₃ := Finset.mem_erase.mpr ⟨hx3, hxV₂⟩
            rw [hV₃_eq, Finset.mem_singleton] at hxV₃
            exact Or.inr (Or.inr (Or.inr hxV₃))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hv1_ext : v₁ ∈ Q.extremePoints ℝ := by rw [← hV_coe]; exact Finset.mem_coe.mpr hv₁V
  have hv2_ext : v₂ ∈ Q.extremePoints ℝ := by rw [← hV_coe]; exact Finset.mem_coe.mpr hv₂V
  have hv3_ext : v₃ ∈ Q.extremePoints ℝ := by rw [← hV_coe]; exact Finset.mem_coe.mpr hv₃V
  have hv4_ext : v₄ ∈ Q.extremePoints ℝ := by rw [← hV_coe]; exact Finset.mem_coe.mpr hv₄V
  -- If any two distinct vertices are compatible, 3 lights suffice
  by_cases hcompat : ∃ x ∈ V, ∃ y ∈ V, AreCompatible Q x y
  · obtain ⟨x, hxV, y, hyV, hxy, dxy, hdx, hdy⟩ := hcompat
    obtain ⟨p, hp⟩ := hBody.interior_nonempty
    let rem := (V.erase x).erase y
    have hrem_card : rem.card = 2 := by
      dsimp only [rem]
      have hyx : y ∈ V.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyV⟩
      rw [Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hxV, hV_card]
    let D : Finset (Fin 2 → ℝ) := insert dxy (rem.image fun z => p - z)
    have hD_card : D.card ≤ 3 := by
      calc D.card ≤ (rem.image fun z => p - z).card + 1 := Finset.card_insert_le _ _
        _ ≤ rem.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 3 := by omega
    have hD_illum : IlluminatesSet Q D (Q.extremePoints ℝ) := by
      intro z hz
      have hzV : z ∈ V := Finset.mem_coe.mp (hV_coe.symm ▸ hz)
      by_cases hzx : z = x
      · rw [hzx]; exact ⟨dxy, Finset.mem_insert_self _ _, hdx⟩
      · by_cases hzy : z = y
        · rw [hzy]; exact ⟨dxy, Finset.mem_insert_self _ _, hdy⟩
        · have hzrem : z ∈ rem :=
            Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzV⟩⟩
          have hzfr : z ∈ frontier Q := hBody.extremePoints_subset_frontier hz
          have hzp : z ≠ p := fun heq => (hBody.frontier_eq_sdiff ▸ hzfr).2 (heq.symm ▸ hp)
          exact ⟨p - z, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzrem),
            illuminates_sub_of_mem_interior hzp hp⟩
    exact le_trans (minLights_le_of_illuminatesSet hD_illum) hD_card
  · -- Otherwise all 4 vertices are pairwise antipodal, forcing `Q` to be a parallelogram!
    exfalso
    push_neg at hcompat
    have hant : ∀ x ∈ Q.extremePoints ℝ, ∀ y ∈ Q.extremePoints ℝ, x ≠ y → AreAntipodal Q x y := by
      intro x hx y hy hxy
      rw [← not_areCompatible_iff_areAntipodal hBody
        (hBody.extremePoints_subset_frontier hx) (hBody.extremePoints_subset_frontier hy) hxy]
      exact hcompat x (Finset.mem_coe.mp (hV_coe.symm ▸ hx)) y (Finset.mem_coe.mp (hV_coe.symm ▸ hy))
    obtain ⟨a, b, c, d, hset, haQ, hbQ, hcQ, hdQ, hab, hac, had, hbc, hbd, hcd,
      s, t, hs0, hs1, ht0, ht1, hdiag⟩ :=
      diagonal_intersection_of_four_extremePoints hBody.convex
        hv1_ext hv2_ext hv3_ext hv4_ext h12 h13 h14 h23 h24 h34
    have hmem_ext : ∀ z, z ∈ ({a, b, c, d} : Set (Fin 2 → ℝ)) → z ∈ Q.extremePoints ℝ := by
      intro z hz; rw [hset, ← hV_eq, hV_coe] at hz; exact hz
    have ha_ext := hmem_ext a (by simp)
    have hb_ext := hmem_ext b (by simp)
    have hc_ext := hmem_ext c (by simp)
    have hd_ext := hmem_ext d (by simp)
    -- Apply antipodality to the 4 adjacent pairs `(a,b)`, `(b,c)`, `(c,d)`, `(d,a)`
    have hst1 : s + t ≤ 1 := by
      obtain ⟨_, _, ℓ, hlt, hbnd⟩ := hant a ha_ext b hb_ext hab
      have h1 := congrArg ℓ hdiag
      simp only [map_add, map_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hbnd c hcQ).2 (by linarith : (0 : ℝ) ≤ 1 - s)
      have h3 := mul_le_mul_of_nonneg_left (hbnd d hdQ).1 (by linarith : (0 : ℝ) ≤ 1 - t)
      nlinarith
    have hst2 : t ≤ s := by
      obtain ⟨_, _, ℓ, hlt, hbnd⟩ := hant b hb_ext c hc_ext hbc
      have h1 := congrArg ℓ hdiag
      simp only [map_add, map_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hbnd a haQ).1 (le_of_lt hs0)
      have h3 := mul_le_mul_of_nonneg_left (hbnd d hdQ).2 (by linarith : (0 : ℝ) ≤ 1 - t)
      nlinarith
    have hst3 : 1 ≤ s + t := by
      obtain ⟨_, _, ℓ, hlt, hbnd⟩ := hant c hc_ext d hd_ext hcd
      have h1 := congrArg ℓ hdiag
      simp only [map_add, map_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hbnd a haQ).2 (le_of_lt hs0)
      have h3 := mul_le_mul_of_nonneg_left (hbnd b hbQ).1 (le_of_lt ht0)
      nlinarith
    have hst4 : s ≤ t := by
      obtain ⟨_, _, ℓ, hlt, hbnd⟩ := hant d hd_ext a ha_ext had.symm
      have h1 := congrArg ℓ hdiag
      simp only [map_add, map_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hbnd c hcQ).1 (by linarith : (0 : ℝ) ≤ 1 - s)
      have h3 := mul_le_mul_of_nonneg_left (hbnd b hbQ).2 (le_of_lt ht0)
      nlinarith
    have hs_eq : s = 1 / 2 := by linarith
    have ht_eq : t = 1 / 2 := by linarith
    rw [hs_eq, ht_eq] at hdiag
    have hc_eq : c = a + (b - a) + (d - a) := by
      ext i
      have hi := congrFun hdiag i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
      linarith
    -- Build the affine map sending `unitCube 2` onto `Q`
    let u := b - a
    let w := d - a
    let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => x 0 • u + x 1 • w
        map_add' := fun x y => by ext k; simp; ring
        map_smul' := fun r x => by ext k; simp; ring }
    let f : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := mkAffine L a
    have hf_img : f '' unitCube 2 = Q := by
      rw [← (unitCube_isPolytope 2).convexHull_extremePoints, unitCube_extremePoints_eq 2,
        affineMap_image_convexHull, ← hPoly.convexHull_extremePoints, ← hV_coe, hV_eq, ← hset]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨bits, rfl⟩, rfl⟩
        cases hb0 : bits 0 <;> cases hb1 : bits 1
        · left; ext k; simp [f, mkAffine, L, hb0, hb1]
        · right; right; right; ext k; simp [f, mkAffine, L, w, hb0, hb1]
        · right; left; ext k; simp [f, mkAffine, L, u, hb0, hb1]
        · right; right; left; rw [hc_eq]; ext k; simp [f, mkAffine, L, u, w, hb0, hb1] <;> ring
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨fun _ => 0, ⟨fun _ => false, by ext k; simp⟩, by ext k; simp [f, mkAffine, L]⟩
        · refine ⟨![1, 0], ⟨![true, false], by ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [vec2_zero, vec2_one]⟩,
            by ext k; simp [f, mkAffine, L, u, vec2_zero, vec2_one] <;> ring⟩
        · refine ⟨![1, 1], ⟨fun _ => true, by ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [vec2_zero, vec2_one]⟩, ?_⟩
          rw [hc_eq]; ext k; simp [f, mkAffine, L, u, w, vec2_zero, vec2_one] <;> ring
        · refine ⟨![0, 1], ⟨![false, true], by ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [vec2_zero, vec2_one]⟩,
            by ext k; simp [f, mkAffine, L, w, vec2_zero, vec2_one] <;> ring⟩
    -- Show `det = u 0 * w 1 - u 1 * w 0 ≠ 0` since `interior Q` is nonempty
    let det := u 0 * w 1 - u 1 * w 0
    have hdet_ne : det ≠ 0 := by
      intro hdet0
      have hu_ne : u ≠ 0 := fun h => hab (sub_eq_zero.mp h).symm
      let ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun z => -(u 1) * z 0 + (u 0) * z 1
          map_add' := fun z₁ z₂ => by simp; ring
          map_smul' := fun r z => by simp; ring }
      have hℓ_ne : ℓ ≠ 0 := by
        intro h0
        by_cases hu0 : u 0 = 0
        · have hu1 : u 1 ≠ 0 := by
            intro h1; apply hu_ne; ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [hu0, h1]
          have := congrArg (fun φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => φ ![1, 0]) h0
          simp [ℓ, vec2_zero, vec2_one] at this; exact hu1 this
        · have := congrArg (fun φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => φ ![0, 1]) h0
          simp [ℓ, vec2_zero, vec2_one] at this; exact hu0 this
      have hℓ_const : ∀ z ∈ Q, ℓ z = ℓ a := by
        intro z hz
        rw [← hf_img] at hz
        obtain ⟨x, _, rfl⟩ := hz
        change -(u 1) * (x 0 * u 0 + x 1 * w 0 + a 0) + (u 0) * (x 0 * u 1 + x 1 * w 1 + a 1) =
          -(u 1) * a 0 + (u 0) * a 1
        calc -(u 1) * (x 0 * u 0 + x 1 * w 0 + a 0) + (u 0) * (x 0 * u 1 + x 1 * w 1 + a 1)
            = -(u 1) * a 0 + (u 0) * a 1 + x 1 * det := by simp only [det]; ring
          _ = -(u 1) * a 0 + (u 0) * a 1 := by rw [hdet0, mul_zero, add_zero]
      obtain ⟨p, hp⟩ := hBody.interior_nonempty
      rw [mem_interior_ball_iff] at hp
      obtain ⟨r, hr, hball⟩ := hp
      have hexv : ∃ v, ℓ v ≠ 0 := by
        by_contra h; push_neg at h; exact hℓ_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hexv
      let t := r / (2 * (1 + ‖v‖))
      have ht_pos : 0 < t := by positivity
      have hpQ : p ∈ Q := hball (Metric.mem_ball_self hr)
      have hpvQ : p + t • v ∈ Q := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hdenom : 0 < 1 + ‖v‖ := by positivity
        calc t * ‖v‖ < t * (1 + ‖v‖) := by nlinarith
          _ = r / 2 := by simp only [t]; field_simp [ne_of_gt hdenom] <;> ring
          _ < r := by linarith
      have h1 := hℓ_const p hpQ
      have h2 := hℓ_const (p + t • v) hpvQ
      rw [map_add, map_smul, smul_eq_mul] at h2
      have : t * ℓ v = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact hv h
    -- Nonzero determinant gives `LinearEquiv` and `AffineEquiv` witnessing `IsParallelotope Q`
    have hL_inj : Function.Injective L := by
      intro x₁ x₂ h
      have hx : L (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have h0 : (x₁ - x₂) 0 * u 0 + (x₁ - x₂) 1 * w 0 = 0 := by
        have := congrFun hx 0; simpa [L] using this
      have h1 : (x₁ - x₂) 0 * u 1 + (x₁ - x₂) 1 * w 1 = 0 := by
        have := congrFun hx 1; simpa [L] using this
      have hx0 : (x₁ - x₂) 0 = 0 := by
        have hmul : det * (x₁ - x₂) 0 = 0 := by
          have : det * (x₁ - x₂) 0 =
              w 1 * ((x₁ - x₂) 0 * u 0 + (x₁ - x₂) 1 * w 0) -
              w 0 * ((x₁ - x₂) 0 * u 1 + (x₁ - x₂) 1 * w 1) := by
            dsimp only [det]; ring
          rw [this, h0, h1]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
      have hx1 : (x₁ - x₂) 1 = 0 := by
        have hmul : det * (x₁ - x₂) 1 = 0 := by
          have : det * (x₁ - x₂) 1 =
              u 0 * ((x₁ - x₂) 0 * u 1 + (x₁ - x₂) 1 * w 1) -
              u 1 * ((x₁ - x₂) 0 * u 0 + (x₁ - x₂) 1 * w 0) := by
            dsimp only [det]; ring
          rw [this, h0, h1]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
      ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
      · exact sub_eq_zero.mp hx0
      · exact sub_eq_zero.mp hx1
    let L_equiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
    let Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) := mkAffineEquiv L_equiv a
    have hΦ_img : Φ '' unitCube 2 = Q := (Set.image_congr fun _ _ => rfl).trans hf_img
    have hpar : IsParallelotope Q := by
      rw [← hΦ_img, isParallelotope_affineEquiv_iff Φ]
      exact unitCube_isParallelotope 2
    exact hnotPar hpar

/-! ### Product Characterization of `I(P) = 3 * 2^(d - 2)` -/

private lemma interior_unitCube (m : ℕ) :
    interior (unitCube m) = {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxC : x ∈ unitCube m := interior_subset hx
    rw [mem_interior_ball_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    intro i
    constructor
    · apply lt_of_le_of_ne (hxC i).1
      intro h0
      have hmem : x + (-(r / 2)) • stdVec i ∈ unitCube m := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
        exact norm_smul_stdVec_lt i hr
      have := (hmem i).1
      simp [stdVec, ← h0] at this
      linarith
    · apply lt_of_le_of_ne (hxC i).2
      intro h1
      have hmem : x + (r / 2) • stdVec i ∈ unitCube m := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact norm_smul_stdVec_lt i hr
      have := (hmem i).2
      simp [stdVec, h1] at this
      linarith
  · refine interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) ?_
    have : {x : Fin m → ℝ | ∀ i : Fin m, x i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin m, ({x | 0 < x i} ∩ {x | x i < 1}) := by
      ext x; simp [Set.mem_Ioo]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)

private lemma illuminationNumber_prod_unitCube {m : ℕ} {Q : Set (Fin 2 → ℝ)}
    (hQ : IsNonParallelogramQuad Q) :
    illuminationNumber (Q ×ˢ unitCube m) = 3 * 2 ^ m := by
  have hQ_body : IsConvexBody Q := hQ.2.1
  have hI_Q : illuminationNumber Q = 3 := nonParallelogramQuad_illuminationNumber hQ
  have hprod_body : IsConvexBody (Q ×ˢ unitCube m) := hQ_body.prod (unitCube_isConvexBody m)
  have hdimQ : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [finrank_fin_fun_real]; omega
  have hdimP : 1 ≤ Module.finrank ℝ ((Fin 2 → ℝ) × (Fin m → ℝ)) := by
    rw [Module.finrank_prod, finrank_fin_fun_real, finrank_fin_fun_real]; omega
  apply le_antisymm
  · -- Upper bound `≤ 3 * 2 ^ m`
    obtain ⟨U, hU_card, hU_illum⟩ :=
      exists_minLights_attained hdimQ hQ_body hQ_body.frontier_subset
    rw [show minLights Q (frontier Q) = illuminationNumber Q from rfl, hI_Q] at hU_card
    have hex_u0 : ∃ u₀ ∈ U, u₀ ≠ 0 := by
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a frontier point of `Q` to obtain a guaranteed nonzero `u₀ ∈ U`
      obtain ⟨x₀, hx₀⟩ := hQ_body.interior_nonempty
      have hnot_univ : ∃ y, y ∉ Q := by
        obtain ⟨R, hR⟩ := hQ_body.isCompact.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
        refine ⟨fun _ => |R| + 1, fun hmem => ?_⟩
        have hle := Metric.mem_closedBall.mp (hR hmem)
        rw [dist_zero_right] at hle
        have h0 : ‖((fun _ : Fin 2 => |R| + 1) 0)‖ ≤ ‖(fun _ : Fin 2 => |R| + 1)‖ :=
          norm_le_pi_norm (fun _ : Fin 2 => |R| + 1) 0
        rw [Real.norm_of_nonneg (by positivity)] at h0
        linarith [le_abs_self R]
      obtain ⟨y, hy⟩ := hnot_univ
      obtain ⟨_, _, _, hz⟩ := exists_boundary_on_segment hQ_body hx₀ hy
      obtain ⟨u₀, hu₀U, hu₀illum⟩ := hU_illum _ hz
      exact ⟨u₀, hu₀U, hu₀illum.1⟩
    obtain ⟨u₀, hu₀U, hu₀ne⟩ := hex_u0
    let signVec : (Fin m → Bool) → (Fin m → ℝ) := fun b i => if b i then -1 else 1
    let D : Finset ((Fin 2 → ℝ) × (Fin m → ℝ)) :=
      (U ×ˢ (Finset.univ : Finset (Fin m → Bool))).image fun p => (p.1, signVec p.2)
    have hD_card : D.card ≤ 3 * 2 ^ m := by
      calc D.card ≤ (U ×ˢ (Finset.univ : Finset (Fin m → Bool))).card := Finset.card_image_le
        _ = U.card * (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_product _ _
        _ = 3 * 2 ^ m := by
            rw [hU_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hD_illum : IlluminatesSet (Q ×ˢ unitCube m) D (frontier (Q ×ˢ unitCube m)) := by
      intro p hp
      have hp_mem : p ∈ Q ×ˢ unitCube m := hprod_body.frontier_subset hp
      have hxQ : p.1 ∈ Q := hp_mem.1
      have hyC : p.2 ∈ unitCube m := hp_mem.2
      have hex_u : ∃ u ∈ U, Illuminates Q u p.1 := by
        by_cases hxint : p.1 ∈ interior Q
        · exact ⟨u₀, hu₀U, illuminates_of_mem_interior hu₀ne hxint⟩
        · have hxfr : p.1 ∈ frontier Q := by
            rw [hQ_body.frontier_eq_sdiff]; exact ⟨hxQ, hxint⟩
          exact hU_illum p.1 hxfr
      obtain ⟨u, huU, hu_ne, ε₁, hε₁, hx_int⟩ := hex_u
      let b : Fin m → Bool := fun i => decide (p.2 i = 1)
      refine ⟨(u, signVec b),
        Finset.mem_image.mpr ⟨(u, b), Finset.mem_product.mpr ⟨huU, Finset.mem_univ b⟩, rfl⟩, ?_, ?_⟩
      · intro h0; exact hu_ne (congrArg Prod.fst h0)
      · -- Choose small `ε ∈ (0, ε₁]` keeping both coordinates in their respective interiors
        let δ : Fin m → ℝ := fun i =>
          if p.2 i = 1 then 1 / 2 else (1 - p.2 i) / 2
        have hδ_pos : ∀ i : Fin m, 0 < δ i := fun i => by
          simp only [δ]
          split_ifs with h1
          · norm_num
          · have hlt : p.2 i < 1 := lt_of_le_of_ne (hyC i).2 h1
            linarith
        let ε : ℝ :=
          if hm : (Finset.univ : Finset (Fin m)).Nonempty then
            min ε₁ (Finset.univ.inf' hm δ)
          else ε₁
        have hε_pos : 0 < ε := by
          simp only [ε]
          split_ifs with hm
          · exact lt_min hε₁ ((Finset.lt_inf'_iff hm).mpr fun i _ => hδ_pos i)
          · exact hε₁
        have hε_le : ε ≤ ε₁ := by
          simp only [ε]
          split_ifs with hm
          · exact min_le_left _ _
          · exact le_refl _
        refine ⟨ε, hε_pos, ?_⟩
        rw [interior_prod_eq]
        refine ⟨Illuminates.mono hQ_body.convex hxQ hε₁ hx_int hε_pos hε_le, ?_⟩
        rw [interior_unitCube]
        intro i
        have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
        have hε_le_δ : ε ≤ δ i := by
          simp only [ε, hm, ↓reduceDIte]
          exact le_trans (min_le_right _ _) (Finset.inf'_le δ (Finset.mem_univ i))
        change 0 < p.2 i + ε * signVec b i ∧ p.2 i + ε * signVec b i < 1
        by_cases hi1 : p.2 i = 1
        · have hbi : b i = true := by simp [b, hi1]
          have hsi : signVec b i = -1 := by simp [signVec, hbi]
          simp only [δ, hi1, ↓reduceIte] at hε_le_δ
          rw [hi1, hsi]
          constructor <;> linarith
        · have hbi : b i = false := by simp [b, hi1]
          have hsi : signVec b i = 1 := by simp [signVec, hbi]
          simp only [δ, hi1, ↓reduceIte] at hε_le_δ
          rw [hsi]
          have hlt : p.2 i < 1 := lt_of_le_of_ne (hyC i).2 hi1
          have hnn : 0 ≤ p.2 i := (hyC i).1
          constructor <;> linarith
    exact le_trans (minLights_le_of_illuminatesSet hD_illum) hD_card
  · -- Lower bound `3 * 2 ^ m ≤ illuminationNumber (Q ×ˢ unitCube m)`
    obtain ⟨D, hD_card, hD_illum⟩ :=
      exists_minLights_attained hdimP hprod_body hprod_body.frontier_subset
    let Db : (Fin m → Bool) → Finset ((Fin 2 → ℝ) × (Fin m → ℝ)) := fun b =>
      D.filter fun v => ∀ i : Fin m, if b i then v.2 i < 0 else 0 < v.2 i
    have hDb_disj : Pairwise fun b₁ b₂ => Disjoint (Db b₁) (Db b₂) := by
      intro b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hex : ∃ i : Fin m, b₁ i ≠ b₂ i := by
        by_contra hall; push_neg at hall; apply hne; ext i; exact hall i
      obtain ⟨i, hi⟩ := hex
      have h1 := (Finset.mem_filter.mp hv₁).2 i
      have h2 := (Finset.mem_filter.mp hv₂).2 i
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi h1 h2 <;> linarith
    have hDb_card : ∀ b : Fin m → Bool, 3 ≤ (Db b).card := by
      intro b
      let q : Fin m → ℝ := fun i => if b i then 1 else 0
      have hqC : q ∈ unitCube m := fun i => by dsimp only [q]; split_ifs <;> norm_num
      have hillumQ : IlluminatesSet Q ((Db b).image Prod.fst) (frontier Q) := by
        intro x hxfr
        have hxQ : x ∈ Q := hQ_body.frontier_subset hxfr
        have hx_nint : x ∉ interior Q := (hQ_body.frontier_eq_sdiff ▸ hxfr).2
        have hxq_fr : (x, q) ∈ frontier (Q ×ˢ unitCube m) := by
          rw [hprod_body.frontier_eq_sdiff, interior_prod_eq]
          exact ⟨⟨hxQ, hqC⟩, fun h => hx_nint h.1⟩
        obtain ⟨v, hvD, _, ε, hε, hmem⟩ := hD_illum (x, q) hxq_fr
        rw [interior_prod_eq] at hmem
        have hvDb : v ∈ Db b := by
          refine Finset.mem_filter.mpr ⟨hvD, fun i => ?_⟩
          have hmem2 : q + ε • v.2 ∈ interior (unitCube m) := hmem.2
          rw [interior_unitCube m] at hmem2
          have hi := hmem2 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at hi
          cases hbi : b i
          · simp only [q, hbi, Bool.false_eq_true, ↓reduceIte, zero_add] at hi ⊢
            exact (mul_pos_iff_of_pos_left hε).mp hi.1
          · simp only [q, hbi, ↓reduceIte] at hi ⊢
            nlinarith
        have hv1_ne : v.1 ≠ 0 := by
          intro h0
          have hmem1 : x + ε • v.1 ∈ interior Q := hmem.1
          simp only [h0, smul_zero, add_zero] at hmem1
          exact hx_nint hmem1
        exact ⟨v.1, Finset.mem_image_of_mem Prod.fst hvDb, hv1_ne, ε, hε, hmem.1⟩
      have hle : illuminationNumber Q ≤ ((Db b).image Prod.fst).card :=
        minLights_le_of_illuminatesSet hillumQ
      rw [hI_Q] at hle
      exact le_trans hle Finset.card_image_le
    have hsum_le : ∑ b : Fin m → Bool, (Db b).card ≤ D.card := by
      rw [← Finset.card_biUnion (fun b₁ _ b₂ _ hne => hDb_disj hne)]
      refine Finset.card_le_card ?_
      intro v hv
      obtain ⟨b, _, hvb⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hvb).1
    calc 3 * 2 ^ m = ∑ _b : Fin m → Bool, 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ b : Fin m → Bool, (Db b).card := Finset.sum_le_sum fun b _ => hDb_card b
      _ ≤ D.card := hsum_le
      _ = illuminationNumber (Q ×ˢ unitCube m) := hD_card

private lemma isNonParallelogramQuad_of_2d_normal {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (hpos : 0 < a ∨ 0 < b) :
    IsNonParallelogramQuad
      {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + a * y 1 ≤ 1 ∧ y 1 + b * y 0 ≤ 1} := by
  let Q₂ : Set (Fin 2 → ℝ) :=
    {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + a * y 1 ≤ 1 ∧ y 1 + b * y 0 ≤ 1}
  have hden_pos : 0 < 1 - a * b := by nlinarith
  have hden_ne : 1 - a * b ≠ 0 := ne_of_gt hden_pos
  let v00 : Fin 2 → ℝ := ![0, 0]
  let v10 : Fin 2 → ℝ := ![1, 0]
  let v01 : Fin 2 → ℝ := ![0, 1]
  let v11 : Fin 2 → ℝ := ![(1 - a) / (1 - a * b), (1 - b) / (1 - a * b)]
  have hv11_0_pos : 0 < v11 0 := by
    simp only [v11, vec2_zero]; exact div_pos (by linarith) hden_pos
  have hv11_1_pos : 0 < v11 1 := by
    simp only [v11, vec2_one]; exact div_pos (by linarith) hden_pos
  have hv11_eq1 : v11 0 + a * v11 1 = 1 := by
    simp only [v11, vec2_zero, vec2_one]
    have h1 : (1 - a) / (1 - a * b) + a * ((1 - b) / (1 - a * b)) =
        ((1 - a) + a * (1 - b)) / (1 - a * b) := by ring
    rw [h1, div_eq_iff hden_ne]; ring
  have hv11_eq2 : v11 1 + b * v11 0 = 1 := by
    simp only [v11, vec2_zero, vec2_one]
    have h1 : (1 - b) / (1 - a * b) + b * ((1 - a) / (1 - a * b)) =
        ((1 - b) + b * (1 - a)) / (1 - a * b) := by ring
    rw [h1, div_eq_iff hden_ne]; ring
  have hv00_mem : v00 ∈ Q₂ := by simp [Q₂, v00, vec2_zero, vec2_one]
  have hv10_mem : v10 ∈ Q₂ := by simp [Q₂, v10, vec2_zero, vec2_one]; linarith
  have hv01_mem : v01 ∈ Q₂ := by simp [Q₂, v01, vec2_zero, vec2_one]; linarith
  have hv11_mem : v11 ∈ Q₂ := ⟨le_of_lt hv11_0_pos, le_of_lt hv11_1_pos, le_of_eq hv11_eq1, le_of_eq hv11_eq2⟩
  have hQ₂_conv : Convex ℝ Q₂ := by
    intro x hx y hy s t hs ht hst
    refine ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2.1, hy.2.1], ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcomb : s * x 0 + t * y 0 + a * (s * x 1 + t * y 1) =
          s * (x 0 + a * x 1) + t * (y 0 + a * y 1) := by ring
      rw [hcomb]; nlinarith [hx.2.2.1, hy.2.2.1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcomb : s * x 1 + t * y 1 + b * (s * x 0 + t * y 0) =
          s * (x 1 + b * x 0) + t * (y 1 + b * y 0) := by ring
      rw [hcomb]; nlinarith [hx.2.2.2, hy.2.2.2]
  -- `Q₂ = convexHull ℝ {v00, v10, v01, v11}`
  let verts : Finset (Fin 2 → ℝ) := {v00, v10, v01, v11}
  have hQ₂_hull : Q₂ = convexHull ℝ (verts : Set (Fin 2 → ℝ)) := by
    apply Set.Subset.antisymm
    · intro y hy
      rcases hy with ⟨hy0, hy1, hya, hyb⟩
      have htri : ∀ (u w : Fin 2 → ℝ) (l₀ l₁ l₂ : ℝ),
          u ∈ (verts : Set (Fin 2 → ℝ)) → w ∈ (verts : Set (Fin 2 → ℝ)) →
          0 ≤ l₀ → 0 ≤ l₁ → 0 ≤ l₂ → l₀ + l₁ + l₂ = 1 →
          l₀ • v00 + l₁ • u + l₂ • w = y → y ∈ convexHull ℝ (verts : Set (Fin 2 → ℝ)) := by
        intro u w l₀ l₁ l₂ hu hw h0 h1 h2 hsum hcomb
        have hv00_in : v00 ∈ convexHull ℝ (verts : Set (Fin 2 → ℝ)) :=
          subset_convexHull ℝ _ (by simp [verts])
        have hu_in : u ∈ convexHull ℝ (verts : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ hu
        have hw_in : w ∈ convexHull ℝ (verts : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ hw
        rw [← hcomb]
        by_cases h12 : l₁ + l₂ = 0
        · have hl1 : l₁ = 0 := by linarith
          have hl2 : l₂ = 0 := by linarith
          have hl0 : l₀ = 1 := by linarith
          rw [hl0, hl1, hl2, one_smul, zero_smul, zero_smul, add_zero, add_zero]
          exact hv00_in
        · have h12_pos : 0 < l₁ + l₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          let q := (l₁ / (l₁ + l₂)) • u + (l₂ / (l₁ + l₂)) • w
          have hq : q ∈ convexHull ℝ (verts : Set (Fin 2 → ℝ)) :=
            convex_convexHull ℝ _ hu_in hw_in (div_nonneg h1 (le_of_lt h12_pos))
              (div_nonneg h2 (le_of_lt h12_pos)) (by rw [← add_div, div_self h12])
          have hEq : l₀ • v00 + l₁ • u + l₂ • w = l₀ • v00 + (l₁ + l₂) • q := by
            simp only [q, smul_add, smul_smul]
            rw [mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
          rw [hEq]
          exact convex_convexHull ℝ _ hv00_in hq h0 (le_of_lt h12_pos) (by linarith)
      by_cases hcmp : y 1 * (1 - a) ≤ y 0 * (1 - b)
      · let l₂ := y 1 * (1 - a * b) / (1 - b)
        let l₁ := y 0 - y 1 * (1 - a) / (1 - b)
        let l₀ := 1 - (l₁ + l₂)
        have h1b_pos : 0 < 1 - b := by linarith
        have hl2_nn : 0 ≤ l₂ := div_nonneg (mul_nonneg hy1 (le_of_lt hden_pos)) (le_of_lt h1b_pos)
        have hl1_nn : 0 ≤ l₁ := by
          simp only [l₁]
          have : y 1 * (1 - a) / (1 - b) ≤ y 0 := (div_le_iff₀ h1b_pos).mpr hcmp
          linarith
        have h1b_ne : 1 - b ≠ 0 := ne_of_gt h1b_pos
        have h12_eq : l₁ + l₂ = y 0 + a * y 1 := by
          simp only [l₁, l₂]
          have h1 : y 0 - y 1 * (1 - a) / (1 - b) + y 1 * (1 - a * b) / (1 - b) =
              y 0 + (y 1 * (1 - a * b) - y 1 * (1 - a)) / (1 - b) := by ring
          have h2 : y 1 * (1 - a * b) - y 1 * (1 - a) = (a * y 1) * (1 - b) := by ring
          rw [h1, h2, mul_div_cancel_right₀ _ h1b_ne]
        have hl0_nn : 0 ≤ l₀ := by dsimp only [l₀]; linarith
        refine htri v10 v11 l₀ l₁ l₂ (by simp [verts]) (by simp [verts]) hl0_nn hl1_nn hl2_nn
          (by dsimp only [l₀]; ring) ?_
        ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v00, v10, v11,
            vec2_zero, mul_zero, zero_add, mul_one, l₁, l₂]
          have h1 : y 1 * (1 - a * b) / (1 - b) * ((1 - a) / (1 - a * b)) =
              (y 1 * (1 - a) / (1 - b)) * ((1 - a * b) / (1 - a * b)) := by ring
          rw [h1, div_self hden_ne, mul_one]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v00, v10, v11,
            vec2_one, mul_zero, zero_add, l₂]
          have h1 : y 1 * (1 - a * b) / (1 - b) * ((1 - b) / (1 - a * b)) =
              y 1 * ((1 - a * b) / (1 - a * b)) * ((1 - b) / (1 - b)) := by ring
          rw [h1, div_self hden_ne, div_self h1b_ne]; ring
      · push_neg at hcmp
        let l₂ := y 0 * (1 - a * b) / (1 - a)
        let l₁ := y 1 - y 0 * (1 - b) / (1 - a)
        let l₀ := 1 - (l₁ + l₂)
        have h1a_pos : 0 < 1 - a := by linarith
        have h1a_ne : 1 - a ≠ 0 := ne_of_gt h1a_pos
        have hl2_nn : 0 ≤ l₂ := div_nonneg (mul_nonneg hy0 (le_of_lt hden_pos)) (le_of_lt h1a_pos)
        have hl1_nn : 0 ≤ l₁ := by
          simp only [l₁]
          have : y 0 * (1 - b) / (1 - a) ≤ y 1 := (div_le_iff₀ h1a_pos).mpr (le_of_lt hcmp)
          linarith
        have h12_eq : l₁ + l₂ = y 1 + b * y 0 := by
          simp only [l₁, l₂]
          have h1 : y 1 - y 0 * (1 - b) / (1 - a) + y 0 * (1 - a * b) / (1 - a) =
              y 1 + (y 0 * (1 - a * b) - y 0 * (1 - b)) / (1 - a) := by ring
          have h2 : y 0 * (1 - a * b) - y 0 * (1 - b) = (b * y 0) * (1 - a) := by ring
          rw [h1, h2, mul_div_cancel_right₀ _ h1a_ne]
        have hl0_nn : 0 ≤ l₀ := by dsimp only [l₀]; linarith
        refine htri v01 v11 l₀ l₁ l₂ (by simp [verts]) (by simp [verts]) hl0_nn hl1_nn hl2_nn
          (by dsimp only [l₀]; ring) ?_
        ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v00, v01, v11,
            vec2_zero, mul_zero, zero_add, l₂]
          have h1 : y 0 * (1 - a * b) / (1 - a) * ((1 - a) / (1 - a * b)) =
              y 0 * ((1 - a * b) / (1 - a * b)) * ((1 - a) / (1 - a)) := by ring
          rw [h1, div_self hden_ne, div_self h1a_ne]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v00, v01, v11,
            vec2_one, mul_zero, zero_add, mul_one, l₁, l₂]
          have h1 : y 0 * (1 - a * b) / (1 - a) * ((1 - b) / (1 - a * b)) =
              (y 0 * (1 - b) / (1 - a)) * ((1 - a * b) / (1 - a * b)) := by ring
          rw [h1, div_self hden_ne, mul_one]; ring
    · refine convexHull_min ?_ hQ₂_conv
      intro y hy
      simp only [verts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hv00_mem
      · exact hv10_mem
      · exact hv01_mem
      · exact hv11_mem
  have hQ₂_poly : IsPolytope Q₂ := ⟨verts, hQ₂_hull⟩
  have hQ₂_body : IsConvexBody Q₂ := by
    refine ⟨hQ₂_conv, hQ₂_poly.isCompact, ?_⟩
    refine ⟨![1 / 4, 1 / 4], ?_⟩
    rw [mem_interior_ball_iff]
    refine ⟨1 / 8, by norm_num, fun y hy => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : |y 0 - 1 / 4| < 1 / 8 := by
      have := norm_le_pi_norm (y - ![1 / 4, 1 / 4]) 0
      simpa [Real.norm_eq_abs, vec2_zero] using lt_of_le_of_lt this hy
    have h1 : |y 1 - 1 / 4| < 1 / 8 := by
      have := norm_le_pi_norm (y - ![1 / 4, 1 / 4]) 1
      simpa [Real.norm_eq_abs, vec2_one] using lt_of_le_of_lt this hy
    have hb0' := abs_lt.mp h0
    have hb1' := abs_lt.mp h1
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  -- Compute `Q₂.extremePoints ℝ = verts` and `ncard = 4`
  have hQ₂_ext : Q₂.extremePoints ℝ = (verts : Set (Fin 2 → ℝ)) := by
    apply Set.Subset.antisymm
    · rw [hQ₂_hull]; exact extremePoints_convexHull_subset
    · intro y hy
      simp only [verts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · let L0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun x => -(x 0 + x 1)
            map_add' := fun x y => by simp; ring
            map_smul' := fun r x => by simp; ring }
        refine extremePoint_of_strict_max hv00_mem (mkAffine L0 0) ?_
        intro x hx hne
        change -(x 0 + x 1) + 0 < -(v00 0 + v00 1) + 0
        simp only [v00, vec2_zero, vec2_one, add_zero, neg_zero]
        by_contra hge
        apply hne; ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [v00, vec2_zero, vec2_one] <;> linarith [hx.1, hx.2.1]
      · let L1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun x => x 0 + (a - 1) * x 1
            map_add' := fun x y => by simp; ring
            map_smul' := fun r x => by simp; ring }
        refine extremePoint_of_strict_max hv10_mem (mkAffine L1 0) ?_
        intro x hx hne
        change x 0 + (a - 1) * x 1 + 0 < v10 0 + (a - 1) * v10 1 + 0
        simp only [v10, vec2_zero, vec2_one, mul_zero, add_zero]
        by_contra hge
        have hlin : (a - 1) * x 1 = a * x 1 - x 1 := by ring
        have hx1 : x 1 = 0 := by linarith [hx.2.1, hx.2.2.1, hlin]
        have hx0 : x 0 = 1 := by
          have h1 := hx.2.2.1; rw [hx1, mul_zero, add_zero] at h1 hge; linarith
        apply hne; ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [v10, vec2_zero, vec2_one, hx0, hx1]
      · let L2 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun x => x 1 + (b - 1) * x 0
            map_add' := fun x y => by simp; ring
            map_smul' := fun r x => by simp; ring }
        refine extremePoint_of_strict_max hv01_mem (mkAffine L2 0) ?_
        intro x hx hne
        change x 1 + (b - 1) * x 0 + 0 < v01 1 + (b - 1) * v01 0 + 0
        simp only [v01, vec2_zero, vec2_one, mul_zero, add_zero]
        by_contra hge
        have hlin : (b - 1) * x 0 = b * x 0 - x 0 := by ring
        have hx0 : x 0 = 0 := by linarith [hx.1, hx.2.2.2, hlin]
        have hx1 : x 1 = 1 := by
          have h2 := hx.2.2.2; rw [hx0, mul_zero, add_zero] at h2 hge; linarith
        apply hne; ext k; rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [v01, vec2_zero, vec2_one, hx0, hx1]
      · let L3 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun x => (x 0 + a * x 1) + (x 1 + b * x 0)
            map_add' := fun x y => by simp; ring
            map_smul' := fun r x => by simp; ring }
        refine extremePoint_of_strict_max hv11_mem (mkAffine L3 0) ?_
        intro x hx hne
        change (x 0 + a * x 1) + (x 1 + b * x 0) + 0 < (v11 0 + a * v11 1) + (v11 1 + b * v11 0) + 0
        rw [hv11_eq1, hv11_eq2]
        by_contra hge
        have h1 : x 0 + a * x 1 = 1 := by linarith [hx.2.2.1, hx.2.2.2]
        have h2 : x 1 + b * x 0 = 1 := by linarith [hx.2.2.1, hx.2.2.2]
        have hx0_eq : x 0 = (1 - a) / (1 - a * b) := by
          rw [eq_div_iff hden_ne]
          have hlin : x 0 * (1 - a * b) = (x 0 + a * x 1) - a * (x 1 + b * x 0) := by ring
          rw [h1, h2] at hlin; linarith
        have hx1_eq : x 1 = (1 - b) / (1 - a * b) := by
          rw [eq_div_iff hden_ne]
          have hlin : x 1 * (1 - a * b) = (x 1 + b * x 0) - b * (x 0 + a * x 1) := by ring
          rw [h1, h2] at hlin; linarith
        apply hne; ext k; rcases fin2_eq_zero_or_one k with rfl | rfl
        · simp only [v11, vec2_zero]; exact hx0_eq
        · simp only [v11, vec2_one]; exact hx1_eq
  have hncard4 : (Q₂.extremePoints ℝ).ncard = 4 := by
    rw [hQ₂_ext, show ((verts : Set (Fin 2 → ℝ)).ncard) = verts.card by simp]
    have h01 : v00 ≠ v10 := fun h => by have := congrFun h 0; simp [v00, v10, vec2_zero] at this
    have h02 : v00 ≠ v01 := fun h => by have := congrFun h 1; simp [v00, v01, vec2_one] at this
    have h03 : v00 ≠ v11 := fun h => by have := congrFun h 0; simp [v00, vec2_zero] at this; linarith [hv11_0_pos]
    have h12 : v10 ≠ v01 := fun h => by have := congrFun h 0; simp [v10, v01, vec2_zero] at this
    have h13 : v10 ≠ v11 := fun h => by have := congrFun h 1; simp [v10, vec2_one] at this; linarith [hv11_1_pos]
    have h23 : v01 ≠ v11 := fun h => by have := congrFun h 0; simp [v01, vec2_zero] at this; linarith [hv11_0_pos]
    have hpair_eq : verts = ({v00, v10} : Finset _) ∪ {v01, v11} := by
      ext x; simp [verts]; tauto
    have hdisj : Disjoint ({v00, v10} : Finset _) {v01, v11} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact h02 h
      · exact h03 h
      · exact h12 h
      · exact h13 h
    rw [hpair_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair h01, Finset.card_pair h23]
  -- `¬ IsParallelotope Q₂` (vertices cannot pair up with equal diagonal sums)
  have hnotPar : ¬ IsParallelotope Q₂ := by
    intro hpar
    rcases hpar with ⟨e, he⟩
    have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := finrank_fin_fun_real 2
    let c00 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → ℝ := fun _ => 0
    let c10 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → ℝ := fun i => if i.val = 0 then 1 else 0
    let c01 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → ℝ := fun i => if i.val = 1 then 1 else 0
    let c11 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → ℝ := fun _ => 1
    have hc_ext : ∀ x ∈ ({c00, c10, c01, c11} : Set _),
        x ∈ (unitCube (Module.finrank ℝ (Fin 2 → ℝ))).extremePoints ℝ := by
      intro x hx
      rw [unitCube_extremePoints_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨fun _ => false, by ext i; simp [c00]⟩
      · exact ⟨fun i => decide (i.val = 0), by ext i; simp [c10]⟩
      · exact ⟨fun i => decide (i.val = 1), by ext i; simp [c01]⟩
      · exact ⟨fun _ => true, by ext i; simp [c11]⟩
    have he_ext : ∀ x ∈ ({c00, c10, c01, c11} : Set _), e x ∈ (verts : Set (Fin 2 → ℝ)) := by
      intro x hx
      rw [← hQ₂_ext, ← he, extremePoints_affineEquiv]
      exact ⟨x, hc_ext x hx, rfl⟩
    have hc_sum : (1 / 2 : ℝ) • c00 + (1 / 2 : ℝ) • c11 = (1 / 2 : ℝ) • c10 + (1 / 2 : ℝ) • c01 := by
      ext i
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases hi with h | h <;> simp [c00, c10, c01, c11, h]
    have he_sum : e c00 + e c11 = e c10 + e c01 := by
      have h1 := congrArg e hc_sum
      rw [affineEquiv_comb e (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1),
        affineEquiv_comb e (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)] at h1
      ext k
      have hk := congrFun h1 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      linarith
    have hc_ne : c00 ≠ c10 ∧ c00 ≠ c01 ∧ c00 ≠ c11 ∧ c10 ≠ c01 ∧ c10 ≠ c11 ∧ c01 ≠ c11 := by
      let i0 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) := ⟨0, by omega⟩
      let i1 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) := ⟨1, by omega⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congrFun h i0; simp [c00, c10, i0] at this
      · intro h; have := congrFun h i1; simp [c00, c01, i1] at this
      · intro h; have := congrFun h i0; simp [c00, c11, i0] at this
      · intro h; have := congrFun h i0; simp [c10, c01, i0] at this
      · intro h; have := congrFun h i1; simp [c10, c11, i1] at this
      · intro h; have := congrFun h i0; simp [c01, c11, i0] at this
    have he_ne : e c00 ≠ e c10 ∧ e c00 ≠ e c01 ∧ e c00 ≠ e c11 ∧
        e c10 ≠ e c01 ∧ e c10 ≠ e c11 ∧ e c01 ≠ e c11 :=
      ⟨fun h => hc_ne.1 (e.injective h), fun h => hc_ne.2.1 (e.injective h),
       fun h => hc_ne.2.2.1 (e.injective h), fun h => hc_ne.2.2.2.1 (e.injective h),
       fun h => hc_ne.2.2.2.2.1 (e.injective h), fun h => hc_ne.2.2.2.2.2 (e.injective h)⟩
    have hm00 := he_ext c00 (by simp)
    have hm10 := he_ext c10 (by simp)
    have hm01 := he_ext c01 (by simp)
    have hm11 := he_ext c11 (by simp)
    simp only [verts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm00 hm10 hm01 hm11
    -- Check that NO permutation of `{v00, v10, v01, v11}` satisfies `x + y = z + w`
    have hbad1 : v00 + v11 ≠ v10 + v01 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Pi.add_apply, v00, v10, v01, vec2_zero, vec2_one, zero_add, add_zero] at h0 h1
      have h1' : a = 0 := by have h' := hv11_eq1; rw [h0, h1] at h'; linarith
      have h2' : b = 0 := by have h' := hv11_eq2; rw [h0, h1] at h'; linarith
      rcases hpos with h' | h' <;> linarith
    have hbad2 : v00 + v10 ≠ v01 + v11 := by
      intro h
      have h1 := congrFun h 1
      simp only [Pi.add_apply, v00, v10, v01, vec2_one, add_zero] at h1
      linarith [hv11_1_pos]
    have hbad3 : v00 + v01 ≠ v10 + v11 := by
      intro h
      have h0 := congrFun h 0
      simp only [Pi.add_apply, v00, v10, v01, vec2_zero, add_zero] at h0
      linarith [hv11_0_pos]
    have hno_v00 : ∀ y z w : Fin 2 → ℝ,
        (y = v10 ∨ y = v01 ∨ y = v11) →
        (z = v10 ∨ z = v01 ∨ z = v11) →
        (w = v10 ∨ w = v01 ∨ w = v11) →
        y ≠ z → y ≠ w → z ≠ w →
        v00 + y ≠ z + w := by
      intro y z w hy hz hw hyz hyw hzw hsum
      rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl
      all_goals
        first
          | exact hyz rfl | exact hyw rfl | exact hzw rfl
          | exact hbad1 hsum | exact hbad1 (by rw [hsum]; abel)
          | exact hbad2 hsum | exact hbad2 (by rw [hsum]; abel)
          | exact hbad3 hsum | exact hbad3 (by rw [hsum]; abel)
    have hno4_in_3 : ∀ {x y z w : Fin 2 → ℝ},
        (x = v10 ∨ x = v01 ∨ x = v11) →
        (y = v10 ∨ y = v01 ∨ y = v11) →
        (z = v10 ∨ z = v01 ∨ z = v11) →
        (w = v10 ∨ w = v01 ∨ w = v11) →
        x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w → False := by
      intro x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw
      rcases hx with rfl | rfl | rfl <;>
      · rcases hy with rfl | rfl | rfl
        all_goals first | exact hxy rfl | skip
        all_goals
          rcases hz with rfl | rfl | rfl
          all_goals first | exact hxz rfl | exact hyz rfl | skip
          all_goals
            rcases hw with rfl | rfl | rfl
            all_goals first | exact hxw rfl | exact hyw rfl | exact hzw rfl
    have hno_eq : ∀ x y z w : Fin 2 → ℝ,
        (x = v00 ∨ x = v10 ∨ x = v01 ∨ x = v11) →
        (y = v00 ∨ y = v10 ∨ y = v01 ∨ y = v11) →
        (z = v00 ∨ z = v10 ∨ z = v01 ∨ z = v11) →
        (w = v00 ∨ w = v10 ∨ w = v01 ∨ w = v11) →
        x ≠ z → x ≠ w → x ≠ y → z ≠ w → z ≠ y → w ≠ y →
        x + y = z + w → False := by
      intro x y z w hx hy hz hw hxz hxw hxy hzw hzy hwy hsum
      rcases hx with rfl | hx'
      · exact hno_v00 y z w (hy.resolve_left hxy.symm) (hz.resolve_left hxz.symm)
          (hw.resolve_left hxw.symm) hzy.symm hwy.symm hzw hsum
      · rcases hy with rfl | hy'
        · exact hno_v00 x z w hx' (hz.resolve_left hzy) (hw.resolve_left hwy)
            hxz hxw hzw (by rw [add_comm, hsum])
        · rcases hz with rfl | hz'
          · exact hno_v00 w x y (hw.resolve_left hzw.symm) hx' hy'
              hxw.symm hwy hxy hsum.symm
          · rcases hw with rfl | hw'
            · exact hno_v00 z x y hz' hx' hy' hxz.symm hzy hxy (by rw [add_comm, ← hsum])
            · exact hno4_in_3 hx' hy' hz' hw' hxy hxz hxw hzy.symm hwy.symm hzw
    exact hno_eq (e c00) (e c11) (e c10) (e c01) hm00 hm11 hm10 hm01
      he_ne.1 he_ne.2.1 he_ne.2.2.1 he_ne.2.2.2.1 he_ne.2.2.2.2.1 he_ne.2.2.2.2.2 he_sum
  exact ⟨hQ₂_poly, hQ₂_body, hncard4, hnotPar⟩

private lemma arrowOf_irrefl {d : ℕ} (c : Fin d → Fin d → ℝ) : ∀ i, ¬ arrowOf c i i :=
  fun _ h => h.1 rfl

/-- Product characterization of `3 * 2^(d - 2)` in Theorem 1.1:
for a combinatorial `d`-cube `P` (`d ≥ 2`), `I(P) = 3 * 2^(d - 2)` if and only if `P` is
affinely equivalent to `Q₂ × [0, 1]^(d - 2)` for some non-parallelogram convex quadrilateral `Q₂`. -/
theorem combinatorialCube_eq_three_quarters_iff {d : ℕ} (hd : 2 ≤ d)
    {P : Set (Fin d → ℝ)} (hP : IsCombinatorialCube P) :
    illuminationNumber P = 3 * 2 ^ (d - 2) ↔
      ∃ (Q₂ : Set (Fin 2 → ℝ)) (Φ : ((Fin 2 → ℝ) × (Fin (d - 2) → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ)),
        IsNonParallelogramQuad Q₂ ∧ Φ '' (Q₂ ×ˢ unitCube (d - 2)) = P := by
  constructor
  · intro hI
    have hgt : 2 ^ (d - 1) < illuminationNumber P := by
      rw [hI]
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      rw [hd1, pow_succ]
      have hpos : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
      omega
    rcases lemma_2_1_dichotomy hd hP with hle | ⟨c, hc⟩
    · omega
    · have hcov : minDirSubsetCover (arrowOf c) = 3 * 2 ^ (d - 2) := by
        rw [← lemma_2_2_cube_cover hd hP hc, hI]
      have hstar1 : MatchesTable1 (arrowOf c) (.star 1) :=
        (digraph_table1_sharp_values hd (arrowOf_irrefl c)).2.1.mp hcov
      rcases hstar1 with ⟨_, u, L, huL, hLcard, hadj⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hLcard
      have huv : u ≠ v := fun h => huL (by simp [h])
      rcases hc with ⟨hc_diag, hc_nonneg, ΦP, hΦP, hfacets⟩
      let a := c u v
      let b := c v u
      have hab_pos : 0 < a ∨ 0 < b := by
        have h := (hadj u v).mpr (Or.inl ⟨rfl, Finset.mem_singleton_self v⟩)
        rcases h with h1 | h2
        · exact Or.inl h1.2
        · exact Or.inr h2.2
      have hc_zero_other : ∀ i j : Fin d, ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) → c i j = 0 := by
        intro i j hnot
        by_cases hij : i = j
        · rw [hij]; exact hc_diag j
        · apply le_antisymm _ (hc_nonneg i j)
          by_contra hlt; push_neg at hlt
          have : adjOf (arrowOf c) i j := Or.inl ⟨hij, hlt⟩
          rw [hadj] at this
          simp only [Finset.mem_singleton] at this
          exact hnot (by rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩)
      -- Show `a < 1` and `b < 1` using disjointness of opposite facets
      have ha_lt1 : a < 1 := by
        by_contra hge; push_neg at hge
        have ha_pos : 0 < a := by linarith
        let x : Fin d → ℝ := fun k => if k = v then 1 / a else 0
        have hx_mem : x ∈ cubeNormalBody c := by
          refine ⟨fun k => ?_, fun k => ?_⟩
          · simp only [x]; split_ifs
            · exact div_nonneg zero_le_one (le_of_lt ha_pos)
            · exact le_refl 0
          · by_cases hku : k = u
            · rw [hku]
              have hxv : x u = 0 := by simp [x, huv]
              rw [hxv, zero_add, Finset.sum_eq_single v]
              · rw [show x v = 1 / a from if_pos rfl]
                exact le_of_eq (mul_one_div_cancel (ne_of_gt ha_pos))
              · intro j _ hjv; simp [x, hjv]
              · intro hv_er; exact False.elim (hv_er (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩))
            · by_cases hkv : k = v
              · rw [hkv]
                have hxv : x v = 1 / a := by simp [x]
                have hsum0 : ∑ j ∈ Finset.univ.erase v, c v j * x j = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
                    simp [x, hjv]
                rw [hxv, hsum0, add_zero]
                exact (div_le_one ha_pos).mpr hge
              · have hxk : x k = 0 := by simp [x, hkv]
                have hsum0 : ∑ j ∈ Finset.univ.erase k, c k j * x j = 0 :=
                  Finset.sum_eq_zero fun j _ => by
                    have hckj : c k j = 0 := hc_zero_other k j (fun h => by
                      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hku h1; exact hkv h1)
                    rw [hckj, zero_mul]
                rw [hxk, hsum0, add_zero]; exact zero_le_one
        have hx_low : x ∈ cubeLowerFacet c u := ⟨hx_mem, by simp [x, huv]⟩
        have hx_up : x ∈ cubeUpperFacet c u := by
          refine ⟨hx_mem, ?_⟩
          have hxu : x u = 0 := by simp [x, huv]
          rw [hxu, zero_add, Finset.sum_eq_single v]
          · rw [show x v = 1 / a from if_pos rfl]; exact mul_one_div_cancel (ne_of_gt ha_pos)
          · intro j _ hjv; simp [x, hjv]
          · intro hv_er; exact False.elim (hv_er (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩))
        exact Set.disjoint_left.mp (hfacets u).2.2 hx_low hx_up
      have hb_lt1 : b < 1 := by
        by_contra hge; push_neg at hge
        have hb_pos : 0 < b := by linarith
        let x : Fin d → ℝ := fun k => if k = u then 1 / b else 0
        have hx_mem : x ∈ cubeNormalBody c := by
          refine ⟨fun k => ?_, fun k => ?_⟩
          · simp only [x]; split_ifs
            · exact div_nonneg zero_le_one (le_of_lt hb_pos)
            · exact le_refl 0
          · by_cases hkv : k = v
            · rw [hkv]
              have hxv : x v = 0 := by simp [x, huv.symm]
              rw [hxv, zero_add, Finset.sum_eq_single u]
              · rw [show x u = 1 / b from if_pos rfl]
                exact le_of_eq (mul_one_div_cancel (ne_of_gt hb_pos))
              · intro j _ hju; simp [x, hju]
              · intro hu_er; exact False.elim (hu_er (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩))
            · by_cases hku : k = u
              · rw [hku]
                have hxu : x u = 1 / b := by simp [x]
                have hsum0 : ∑ j ∈ Finset.univ.erase u, c u j * x j = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    have hju : j ≠ u := (Finset.mem_erase.mp hj).1
                    simp [x, hju]
                rw [hxu, hsum0, add_zero]
                exact (div_le_one hb_pos).mpr hge
              · have hxk : x k = 0 := by simp [x, hku]
                have hsum0 : ∑ j ∈ Finset.univ.erase k, c k j * x j = 0 :=
                  Finset.sum_eq_zero fun j _ => by
                    have hckj : c k j = 0 := hc_zero_other k j (fun h => by
                      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hku h1; exact hkv h1)
                    rw [hckj, zero_mul]
                rw [hxk, hsum0, add_zero]; exact zero_le_one
        have hx_low : x ∈ cubeLowerFacet c v := ⟨hx_mem, by simp [x, huv.symm]⟩
        have hx_up : x ∈ cubeUpperFacet c v := by
          refine ⟨hx_mem, ?_⟩
          have hxv : x v = 0 := by simp [x, huv.symm]
          rw [hxv, zero_add, Finset.sum_eq_single u]
          · rw [show x u = 1 / b from if_pos rfl]; exact mul_one_div_cancel (ne_of_gt hb_pos)
          · intro j _ hju; simp [x, hju]
          · intro hu_er; exact False.elim (hu_er (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩))
        exact Set.disjoint_left.mp (hfacets v).2.2 hx_low hx_up
      -- Build coordinate splitting `e : Fin 2 ⊕ Fin (d - 2) ≃ Fin d`
      let S : Finset (Fin d) := {u, v}
      let R : Finset (Fin d) := Finset.univ \ S
      have hS_card : S.card = 2 := Finset.card_pair huv
      have hR_card : R.card = d - 2 := by
        have h1 : R ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
        have h2 : Disjoint R S := Finset.sdiff_disjoint
        have h3 := Finset.card_union_of_disjoint h2
        rw [h1, Finset.card_univ, Fintype.card_fin, hS_card] at h3
        omega
      let eR : Fin (d - 2) ≃ {k : Fin d // k ∈ R} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
      let eCoord : Fin 2 ⊕ Fin (d - 2) ≃ Fin d :=
        { toFun := fun s => match s with
            | Sum.inl i => if i = 0 then u else v
            | Sum.inr j => (eR j).1
          invFun := fun k =>
            if hku : k = u then Sum.inl 0
            else if hkv : k = v then Sum.inl 1
            else Sum.inr (eR.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, by simp [S, hku, hkv]⟩⟩)
          left_inv := fun s => by
            cases s with
            | inl i =>
              rcases fin2_eq_zero_or_one i with rfl | rfl
              · simp
              · simp [huv.symm]
            | inr j =>
              have hjR := (eR j).2
              have hju : (eR j).1 ≠ u := fun h => (Finset.mem_sdiff.mp hjR).2 (by simp [S, h])
              have hjv : (eR j).1 ≠ v := fun h => (Finset.mem_sdiff.mp hjR).2 (by simp [S, h])
              simp [hju, hjv]
          right_inv := fun k => by
            by_cases hku : k = u
            · simp [hku]
            · by_cases hkv : k = v
              · dsimp; rw [dif_neg hku, dif_pos hkv]; simp [hkv]
              · simp [hku, hkv] }
      let L_split : ((Fin 2 → ℝ) × (Fin (d - 2) → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun p k => match eCoord.symm k with
            | Sum.inl i => p.1 i
            | Sum.inr j => p.2 j
          invFun := fun x => (fun i => x (eCoord (Sum.inl i)), fun j => x (eCoord (Sum.inr j)))
          map_add' := fun p₁ p₂ => by
            ext k; simp only [Pi.add_apply]; cases eCoord.symm k <;> rfl
          map_smul' := fun r p => by
            ext k; simp only [Pi.smul_apply, RingHom.id_apply]; cases eCoord.symm k <;> rfl
          left_inv := fun p => by
            refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp
          right_inv := fun x => by
            ext k
            cases h : eCoord.symm k with
            | inl i =>
              have hk : eCoord (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
              dsimp; rw [h]; dsimp; rw [hk]
            | inr j =>
              have hk : eCoord (Sum.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
              dsimp; rw [h]; dsimp; rw [hk] }
      let Ψ : ((Fin 2 → ℝ) × (Fin (d - 2) → ℝ)) ≃ᵃ[ℝ] (Fin d → ℝ) := mkAffineEquiv L_split 0
      let Q₂ : Set (Fin 2 → ℝ) :=
        {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + a * y 1 ≤ 1 ∧ y 1 + b * y 0 ≤ 1}
      have hΨ_img : Ψ '' (Q₂ ×ˢ unitCube (d - 2)) = cubeNormalBody c := by
        ext x
        constructor
        · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
          have hval_u : Ψ (y, z) u = y 0 := by
            have hu : eCoord.symm u = Sum.inl 0 :=
              eCoord.symm_apply_eq.mpr (by change u = (if (0 : Fin 2) = 0 then u else v); simp)
            change (match eCoord.symm u with | Sum.inl i => y i | Sum.inr j => z j) + 0 = y 0
            rw [hu, add_zero]
          have hval_v : Ψ (y, z) v = y 1 := by
            have hv : eCoord.symm v = Sum.inl 1 :=
              eCoord.symm_apply_eq.mpr (by change v = (if (1 : Fin 2) = 0 then u else v); simp)
            change (match eCoord.symm v with | Sum.inl i => y i | Sum.inr j => z j) + 0 = y 1
            rw [hv, add_zero]
          refine ⟨fun k => ?_, fun k => ?_⟩
          · change 0 ≤ (match eCoord.symm k with | Sum.inl i => y i | Sum.inr j => z j) + 0
            rw [add_zero]
            cases eCoord.symm k with
            | inl i =>
              rcases fin2_eq_zero_or_one i with rfl | rfl
              · exact hy.1
              · exact hy.2.1
            | inr j => exact (hz j).1
          · by_cases hku : k = u
            · rw [hku, hval_u, Finset.sum_eq_single v]
              · rw [hval_v]; exact hy.2.2.1
              · intro j _ hjv
                rw [hc_zero_other u j (fun h => by
                  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hjv h2; exact huv h1), zero_mul]
              · intro hv_er; exact False.elim (hv_er (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩))
            · by_cases hkv : k = v
              · rw [hkv, hval_v, Finset.sum_eq_single u]
                · rw [hval_u]; exact hy.2.2.2
                · intro j _ hju
                  rw [hc_zero_other v j (fun h => by
                    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huv h1.symm; exact hju h2), zero_mul]
                · intro hu_er; exact False.elim (hu_er (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩))
              · have hsum0 : ∑ j ∈ Finset.univ.erase k, c k j * Ψ (y, z) j = 0 :=
                  Finset.sum_eq_zero fun j _ => by
                    rw [hc_zero_other k j (fun h => by
                      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hku h1; exact hkv h1), zero_mul]
                rw [hsum0, add_zero]
                change (match eCoord.symm k with | Sum.inl i => y i | Sum.inr j => z j) + 0 ≤ 1
                rw [add_zero]
                cases h : eCoord.symm k with
                | inl i =>
                  exfalso
                  have hk := eCoord.symm_apply_eq.mp h
                  rcases fin2_eq_zero_or_one i with rfl | rfl
                  · change k = (if (0 : Fin 2) = 0 then u else v) at hk; simp at hk; exact hku hk
                  · change k = (if (1 : Fin 2) = 0 then u else v) at hk; simp at hk; exact hkv hk
                | inr j => exact (hz j).2
        · intro hx
          let p := L_split.symm x
          have hp_eq : Ψ p = x := by
            change L_split (L_split.symm x) + 0 = x
            simp
          refine ⟨p, ⟨?_, ?_⟩, hp_eq⟩
          · have hp0 : p.1 0 = x u := by
              change x (if (0 : Fin 2) = 0 then u else v) = x u; simp
            have hp1 : p.1 1 = x v := by
              change x (if (1 : Fin 2) = 0 then u else v) = x v; simp
            refine ⟨by rw [hp0]; exact hx.1 u, by rw [hp1]; exact hx.1 v, ?_, ?_⟩
            · rw [hp0, hp1]
              have h1 := hx.2 u
              rw [Finset.sum_eq_single v] at h1
              · exact h1
              · intro j _ hjv
                rw [hc_zero_other u j (fun h => by
                  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hjv h2; exact huv h1), zero_mul]
              · intro hv_er; exact False.elim (hv_er (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩))
            · rw [hp0, hp1]
              have h1 := hx.2 v
              rw [Finset.sum_eq_single u] at h1
              · exact h1
              · intro j _ hju
                rw [hc_zero_other v j (fun h => by
                  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huv h1.symm; exact hju h2), zero_mul]
              · intro hu_er; exact False.elim (hu_er (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩))
          · intro j
            have hpj : p.2 j = x (eR j).1 := rfl
            rw [hpj]
            have hku : (eR j).1 ≠ u := fun h => (Finset.mem_sdiff.mp (eR j).2).2 (by simp [S, h])
            have hkv : (eR j).1 ≠ v := fun h => (Finset.mem_sdiff.mp (eR j).2).2 (by simp [S, h])
            have h2 := hx.2 (eR j).1
            have hsum0 : ∑ l ∈ Finset.univ.erase (eR j).1, c (eR j).1 l * x l = 0 :=
              Finset.sum_eq_zero fun l _ => by
                rw [hc_zero_other (eR j).1 l (fun h => by
                  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hku h1; exact hkv h1), zero_mul]
            rw [hsum0, add_zero] at h2
            exact ⟨hx.1 _, h2⟩
      refine ⟨Q₂, Ψ.trans ΦP.symm,
        isNonParallelogramQuad_of_2d_normal (hc_nonneg u v) ha_lt1 (hc_nonneg v u) hb_lt1 hab_pos, ?_⟩
      have hcomp : (Ψ.trans ΦP.symm) '' (Q₂ ×ˢ unitCube (d - 2)) =
          ΦP.symm '' (Ψ '' (Q₂ ×ˢ unitCube (d - 2))) := by
        ext x
        simp only [Set.mem_image, AffineEquiv.trans_apply]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨Ψ p, ⟨p, hp, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      rw [hcomp, hΨ_img, ← hΦP]
      ext x; simp
  · rintro ⟨Q₂, Φ, hQ₂, rfl⟩
    rw [illuminationNumber_affineEquiv Φ]
    exact illuminationNumber_prod_unitCube hQ₂

/-! ### Theorem 1.1: Complete Above-Half Classification and Realization -/

private lemma hasCubeNormalForm_isParallelotope_of_none {d : ℕ}
    {P : Set (Fin d → ℝ)} {c : Fin d → Fin d → ℝ}
    (hc : HasCubeNormalForm P c) (hnone : MatchesTable1 (arrowOf c) .none) :
    IsParallelotope P := by
  rcases hc with ⟨hc_diag, hc_nonneg, Φ, hΦ, _⟩
  have hc0 : ∀ i j, c i j = 0 := by
    intro i j
    by_cases hij : i = j
    · rw [hij]; exact hc_diag j
    · apply le_antisymm _ (hc_nonneg i j)
      by_contra hlt; push_neg at hlt
      exact hnone i j ⟨hij, hlt⟩
  have hcube : cubeNormalBody c = unitCube d := by
    ext x
    simp only [cubeNormalBody, unitCube, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩ i
      have hi := h1 i
      simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero] at hi
      exact ⟨h0 i, hi⟩
    · intro hx
      refine ⟨fun i => (hx i).1, fun i => ?_⟩
      simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero]
      exact (hx i).2
  rw [← isParallelotope_affineEquiv_iff Φ, hΦ, hcube]
  exact unitCube_isParallelotope d

/-- Theorem 1.1 (Complete above-half classification and realization for combinatorial `d`-cubes):
for `d ≥ 2`,
1. If `I(P) > 2^(d - 1)`, then `P` admits a normal form `(1)` whose digraph belongs to a Table 1
   family `fam` with `I(P) = table1Count d fam`.
2. Conversely, for any combinatorial `d`-cube with normal form `c`, `I(P) > 2^(d - 1)` iff
   `arrowOf c` belongs to Table 1 (with exact value `table1Count d fam`).
3. Every Table 1 entry valid in dimension `d` (in fact every loopless digraph) is realized.
4. Apart from parallelotopes (`I = 2^d`), the largest value is `3 * 2^(d - 2)` (attained
   precisely by products of a non-parallelogram quadrilateral with a `(d - 2)`-parallelotope),
   and for `d ≥ 3` the next largest value is `5 * 2^(d - 3)` (attained). -/
theorem theorem_1_1_combinatorial_cubes {d : ℕ} (hd : 2 ≤ d) :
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
      ∃ P : Set (Fin d → ℝ), IsCombinatorialCube P ∧ illuminationNumber P = 5 * 2 ^ (d - 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro P hP hgt
    rcases lemma_2_1_dichotomy hd hP with hle | ⟨c, hc⟩
    · omega
    · have hI := lemma_2_2_cube_cover hd hP hc
      have hclass := digraph_table1_classification hd (arrowOf_irrefl c)
      obtain ⟨fam, hfam⟩ := hclass.1.mp (hI ▸ hgt)
      exact ⟨c, fam, hc, hfam, hI.trans (hclass.2 fam hfam)⟩
  · -- Part 2
    intro P c hP hc
    rw [lemma_2_2_cube_cover hd hP hc]
    exact digraph_table1_classification hd (arrowOf_irrefl c)
  · -- Part 3
    intro R hloop
    obtain ⟨c, _, _, harr, hcube, hnf⟩ := realize_digraph_as_combinatorial_cube hd R hloop
    exact ⟨cubeNormalBody c, c, hcube, hnf, harr⟩
  · -- Part 4a: `¬ IsParallelotope P → I(P) ≤ 3 * 2^(d - 2)`
    intro P hP hnp
    rcases lemma_2_1_dichotomy hd hP with hle | ⟨c, hc⟩
    · have hd1 : d - 1 = (d - 2) + 1 := by omega
      rw [hd1, pow_succ] at hle
      omega
    · rw [lemma_2_2_cube_cover hd hP hc]
      have hnot_none : ¬ MatchesTable1 (arrowOf c) .none :=
        fun hnone => hnp (hasCubeNormalForm_isParallelotope_of_none hc hnone)
      exact (digraph_table1_sharp_values hd (arrowOf_irrefl c)).1 hnot_none
  · -- Part 4b: exact characterization of `3 * 2^(d - 2)`
    intro P hP
    exact combinatorialCube_eq_three_quarters_iff hd hP
  · -- Part 4c: `d ≥ 3` bound `5 * 2^(d - 3)` and realization
    intro hd3
    constructor
    · intro P hP hnp hne
      rcases lemma_2_1_dichotomy hd hP with hle | ⟨c, hc⟩
      · have hd1 : d - 1 = (d - 3) + 2 := by omega
        rw [hd1, pow_add] at hle
        omega
      · have hI := lemma_2_2_cube_cover hd hP hc
        rw [hI]
        have hnot_none : ¬ MatchesTable1 (arrowOf c) .none :=
          fun hnone => hnp (hasCubeNormalForm_isParallelotope_of_none hc hnone)
        have hsharp := digraph_table1_sharp_values hd (arrowOf_irrefl c)
        have hnot_star1 : ¬ MatchesTable1 (arrowOf c) (.star 1) :=
          fun hstar1 => hne (hI.trans (hsharp.2.1.mpr hstar1))
        exact hsharp.2.2 hd3 hnot_none hnot_star1
    · let a : Fin d := ⟨0, by omega⟩
      let b : Fin d := ⟨1, by omega⟩
      let c₀ : Fin d := ⟨2, by omega⟩
      let R : Fin d → Fin d → Prop := fun i j =>
        (i = a ∧ j = b) ∨ (i = b ∧ j = c₀) ∨ (i = c₀ ∧ j = a)
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
      have hbc : b ≠ c₀ := by intro h; have := congrArg Fin.val h; simp [b, c₀] at this
      have hca : c₀ ≠ a := by intro h; have := congrArg Fin.val h; simp [c₀, a] at this
      have hloop : ∀ i, ¬ R i i := by
        intro i hi
        rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hab h
        · exact hbc h
        · exact hca h
      obtain ⟨c, _, _, harr, hcube, hnf⟩ := realize_digraph_as_combinatorial_cube hd R hloop
      refine ⟨cubeNormalBody c, hcube, ?_⟩
      rw [lemma_2_2_cube_cover hd hcube hnf]
      have hmatch : MatchesTable1 (arrowOf c) .dirCycle3 :=
        ⟨a, b, c₀, hab, hbc, hca, fun i j => harr i j⟩
      exact (digraph_table1_classification hd (arrowOf_irrefl c)).2 .dirCycle3 hmatch

end CubeIllumination
