-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Planar Hadwiger Illumination Theorem (Section 4)

Self-contained proof that every 2-dimensional compact convex body `Q ⊂ ℝ²` (not necessarily
polyhedral or smooth) satisfies the ordinary Hadwiger assertion:
`3 ≤ I(Q) ≤ 4`, with `I(Q) = 4 ↔ IsParallelotope Q` and `I(Q) = 3` otherwise.

The gap-angle / apex-criterion proof of Levi's 1955 theorem (that every non-parallelogram
planar convex body is illuminated by 3 directions) is adapted for `Fin 2 → ℝ` from
`proofs/wpc_illumination_conjecture_R1_H1.lean` in Following the Light
(`https://github.com/metavert-io/following-the-light`, Copyright (c) 2026 Metavert LLC,
MIT License; credit `@jonradoff`). See `NOTICE` and `third_party/MIT-Metavert.txt`.
-/

open Set Finset Real
open scoped BigOperators Classical

namespace CubeIllumination

namespace PlanarHadwiger

/-- Linear functional `x ↦ cos θ * x 0 + sin θ * x 1` on `Fin 2 → ℝ`. -/
noncomputable def pr (θ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.cos θ * x 0 + Real.sin θ * x 1

/-- `θ` is an outer normal angle of `K` at `x`: `x ∈ K` maximizes `pr θ` on `K`. -/
def IsNormal (K : Set (Fin 2 → ℝ)) (θ : ℝ) (x : Fin 2 → ℝ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, pr θ y ≤ pr θ x

/-- Unit direction vector at angle `θ` in `Fin 2 → ℝ`. -/
noncomputable def dir (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

/-- `θ` is a gap angle: it does not lie strictly inside the normal arc of any point of `K`. -/
def IsGap (K : Set (Fin 2 → ℝ)) (θ : ℝ) : Prop :=
  ¬ ∃ (x : Fin 2 → ℝ) (a b : ℝ),
    a < θ ∧ θ < b ∧ b - a < π ∧ IsNormal K a x ∧ IsNormal K b x

private lemma dir_apply_zero (θ : ℝ) : dir θ 0 = Real.cos θ := rfl
private lemma dir_apply_one (θ : ℝ) : dir θ 1 = Real.sin θ := rfl

private lemma dir_ne_zero (θ : ℝ) : dir θ ≠ 0 := by
  intro h
  have h0 : Real.cos θ = 0 := congr_fun h 0
  have h1 : Real.sin θ = 0 := congr_fun h 1
  have hsq := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at hsq
  norm_num at hsq

private lemma norm_dir_le_one (θ : ℝ) : ‖dir θ‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · simpa [dir_apply_zero, Real.norm_eq_abs] using Real.abs_cos_le_one θ
  · simpa [dir_apply_one, Real.norm_eq_abs] using Real.abs_sin_le_one θ

private lemma pr_comb (a b θ : ℝ) (x : Fin 2 → ℝ) :
    Real.sin (b - a) * pr θ x = Real.sin (b - θ) * pr a x + Real.sin (θ - a) * pr b x := by
  simp only [pr, Real.sin_sub]
  ring

private lemma pr_add_two_pi_mul (θ : ℝ) (k : ℤ) (x : Fin 2 → ℝ) :
    pr (θ + 2 * π * k) x = pr θ x := by
  have h : θ + 2 * π * k = θ + (k : ℝ) * (2 * π) := by ring
  simp only [pr, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma pr_add_pi (θ : ℝ) (x : Fin 2 → ℝ) : pr (θ + π) x = -pr θ x := by
  simp only [pr, Real.cos_add_pi, Real.sin_add_pi]
  ring

private lemma pr_add (θ : ℝ) (x y : Fin 2 → ℝ) : pr θ (x + y) = pr θ x + pr θ y := by
  simp [pr]; ring

private lemma pr_sub (θ : ℝ) (x y : Fin 2 → ℝ) : pr θ (x - y) = pr θ x - pr θ y := by
  simp [pr]; ring

private lemma pr_smul (θ t : ℝ) (x : Fin 2 → ℝ) : pr θ (t • x) = t * pr θ x := by
  simp [pr]; ring

private lemma pr_zero (θ : ℝ) : pr θ (0 : Fin 2 → ℝ) = 0 := by
  simp [pr]

private lemma isNormal_add_two_pi_mul {K : Set (Fin 2 → ℝ)} {θ : ℝ} {x : Fin 2 → ℝ} (k : ℤ) :
    IsNormal K (θ + 2 * π * k) x ↔ IsNormal K θ x := by
  simp only [IsNormal, pr_add_two_pi_mul]

private lemma isGap_add_two_pi_mul {K : Set (Fin 2 → ℝ)} {θ : ℝ} (k : ℤ) :
    IsGap K (θ + 2 * π * k) ↔ IsGap K θ := by
  unfold IsGap
  constructor
  · intro h ⟨x, a, b, ha, hb, hab, hna, hnb⟩
    exact h ⟨x, a + 2 * π * k, b + 2 * π * k, by linarith, by linarith, by linarith,
      (isNormal_add_two_pi_mul k).mpr hna, (isNormal_add_two_pi_mul k).mpr hnb⟩
  · intro h ⟨x, a, b, ha, hb, hab, hna, hnb⟩
    refine h ⟨x, a - 2 * π * k, b - 2 * π * k, by linarith, by linarith, by linarith, ?_, ?_⟩
    · exact (isNormal_add_two_pi_mul k).mp (by simpa only [sub_add_cancel] using hna)
    · exact (isNormal_add_two_pi_mul k).mp (by simpa only [sub_add_cancel] using hnb)

private lemma isNormal_of_between {K : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    {a b θ : ℝ} (ha : IsNormal K a x) (hb : IsNormal K b x) (h1 : a ≤ θ) (h2 : θ ≤ b)
    (h3 : b - a < π) : IsNormal K θ x := by
  by_cases hab : a = b
  · have hθ : θ = a := by linarith
    simpa only [hθ] using ha
  · have hab' : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans h1 h2) hab)
    have hs : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi hab' h3
    have hs₁ : 0 ≤ Real.sin (b - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs₂ : 0 ≤ Real.sin (θ - a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine ⟨ha.1, fun y hy => ?_⟩
    apply le_of_mul_le_mul_left (a := Real.sin (b - a)) _ hs
    rw [pr_comb a b θ y, pr_comb a b θ x]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.2 y hy) hs₁)
      (mul_le_mul_of_nonneg_left (hb.2 y hy) hs₂)

private lemma not_isNormal_add_pi {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty)
    {θ : ℝ} {x : Fin 2 → ℝ} (h : IsNormal K θ x) : ¬ IsNormal K (θ + π) x := by
  intro h'
  have heq : ∀ y ∈ K, pr θ y = pr θ x := by
    intro y hy
    have hle := h.2 y hy
    have hge := h'.2 y hy
    rw [pr_add_pi, pr_add_pi] at hge
    linarith
  obtain ⟨c, hc⟩ := hKi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hy : c + (r / 2) • dir θ ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    have hle : (r / 2) * ‖dir θ‖ ≤ (r / 2) * 1 :=
      mul_le_mul_of_nonneg_left (norm_dir_le_one θ) (by positivity)
    linarith
  have hpr : pr θ (c + (r / 2) • dir θ) = pr θ c + r / 2 := by
    simp only [pr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir_apply_zero, dir_apply_one]
    linear_combination (r / 2) * Real.sin_sq_add_cos_sq θ
  have hc' := heq c (interior_subset hc)
  have hy' := heq (c + (r / 2) • dir θ) hy
  rw [hpr] at hy'
  linarith

private lemma eq_of_isNormal_strict {K : Set (Fin 2 → ℝ)}
    {x y : Fin 2 → ℝ} {a b θ : ℝ} (ha : IsNormal K a x) (hb : IsNormal K b x)
    (h1 : a < θ) (h2 : θ < b) (h3 : b - a < π) (hy : IsNormal K θ y) : y = x := by
  have hd : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h3
  have hs : 0 < Real.sin (b - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : 0 < Real.sin (θ - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hya := ha.2 y hy.1
  have hyb := hb.2 y hy.1
  have hxy := hy.2 x ha.1
  have hsa : 0 ≤ Real.sin (b - θ) * (pr a x - pr a y) :=
    mul_nonneg hs.le (sub_nonneg.mpr hya)
  have htb : 0 ≤ Real.sin (θ - a) * (pr b x - pr b y) :=
    mul_nonneg ht.le (sub_nonneg.mpr hyb)
  have hw : Real.sin (b - θ) * (pr a x - pr a y) +
      Real.sin (θ - a) * (pr b x - pr b y) ≤ 0 := by
    nlinarith only [pr_comb a b θ x, pr_comb a b θ y, mul_le_mul_of_nonneg_left hxy hd.le]
  have hpa : pr a y = pr a x := by
    have hz : Real.sin (b - θ) * (pr a x - pr a y) = 0 := by linarith
    have hz' := (mul_eq_zero.mp hz).resolve_left hs.ne'
    linarith
  have hpb : pr b y = pr b x := by
    have hz : Real.sin (θ - a) * (pr b x - pr b y) = 0 := by linarith
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    linarith
  simp only [pr] at hpa hpb
  have hz0 : Real.sin (b - a) * (y 0 - x 0) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.sin b * hpa - Real.sin a * hpb
  have hz1 : Real.sin (b - a) * (y 1 - x 1) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.cos a * hpb - Real.cos b * hpa
  have h0 : y 0 = x 0 := sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hd.ne')
  have h1' : y 1 = x 1 := sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left hd.ne')
  ext i; fin_cases i
  · exact h0
  · exact h1'

private lemma normal_arc {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty)
    {θ₀ : ℝ} {x : Fin 2 → ℝ} (h : IsNormal K θ₀ x) :
    ∃ α β : ℝ, α ≤ θ₀ ∧ θ₀ ≤ β ∧ β - α < π ∧
      ∀ θ, IsNormal K θ x ↔ ∃ k : ℤ, α ≤ θ + 2 * π * k ∧ θ + 2 * π * k ≤ β := by
  have hc (y : Fin 2 → ℝ) : Continuous (fun t : ℝ => pr t y) := by
    unfold pr; fun_prop
  have hclosed : IsClosed {t : ℝ | IsNormal K t x} := by
    have he : {t : ℝ | IsNormal K t x} = ⋂ y ∈ K, {t : ℝ | pr t y ≤ pr t x} := by
      ext t; simp [IsNormal, h.1]
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le (hc y) (hc x)
  let A : Set ℝ := {t : ℝ | IsNormal K t x} ∩ Icc (θ₀ - π) (θ₀ + π)
  have hAc : IsCompact A := isCompact_Icc.inter_left hclosed
  have hzero : θ₀ ∈ A := ⟨h, by constructor <;> linarith [Real.pi_pos]⟩
  have hAne : A.Nonempty := ⟨θ₀, hzero⟩
  have hbelow : BddBelow A := ⟨θ₀ - π, fun t ht => ht.2.1⟩
  have habove : BddAbove A := ⟨θ₀ + π, fun t ht => ht.2.2⟩
  let α : ℝ := sInf A
  let β : ℝ := sSup A
  have ha : α ∈ A := hAc.sInf_mem hAne
  have hb : β ∈ A := hAc.sSup_mem hAne
  have ha0 : α ≤ θ₀ := csInf_le hbelow hzero
  have hb0 : θ₀ ≤ β := le_csSup habove hzero
  have hnlo : ¬ IsNormal K (θ₀ - π) x := fun hg =>
    not_isNormal_add_pi hKi hg (by simpa only [sub_add_cancel] using h)
  have hnhi : ¬ IsNormal K (θ₀ + π) x := not_isNormal_add_pi hKi h
  have halo : θ₀ - π < α := by
    by_contra hn
    have he : α = θ₀ - π := by linarith [ha.2.1]
    exact hnlo (he ▸ ha.1)
  have hbhi : β < θ₀ + π := by
    by_contra hn
    have he : β = θ₀ + π := by linarith [hb.2.2]
    exact hnhi (he ▸ hb.1)
  have hbetween : ∀ t : ℝ, α ≤ t → t ≤ β → IsNormal K t x := by
    intro t hat htb
    by_cases ht : t ≤ θ₀
    · exact isNormal_of_between ha.1 h hat ht (by linarith)
    · exact isNormal_of_between h hb.1 (le_of_not_ge ht) htb (by linarith)
  have hwidth : β - α < π := by
    by_contra hn
    exact not_isNormal_add_pi hKi ha.1 (hbetween (α + π) (by linarith [Real.pi_pos]) (by linarith))
  refine ⟨α, β, ha0, hb0, hwidth, fun θ => ?_⟩
  constructor
  · intro hθ
    let k : ℤ := ⌈(θ₀ - π - θ) / (2 * π)⌉
    have hpos : 0 < 2 * π := by positivity
    have hklo : (θ₀ - π - θ) / (2 * π) ≤ (k : ℝ) := Int.le_ceil _
    have hkhi : (k : ℝ) - 1 < (θ₀ - π - θ) / (2 * π) := by
      have ht := Int.ceil_lt_add_one ((θ₀ - π - θ) / (2 * π))
      dsimp [k]; linarith
    have hlo := (div_le_iff₀ hpos).mp hklo
    have hhi := (lt_div_iff₀ hpos).mp hkhi
    have hmem : θ + 2 * π * k ∈ A := ⟨(isNormal_add_two_pi_mul k).2 hθ, by nlinarith, by nlinarith⟩
    exact ⟨k, csInf_le hbelow hmem, le_csSup habove hmem⟩
  · rintro ⟨k, hklo, hkhi⟩
    exact (isNormal_add_two_pi_mul k).1 (hbetween _ hklo hkhi)

private lemma exists_normal_of_not_illuminates {K : Set (Fin 2 → ℝ)} (hK : IsConvexBody K)
    {x d : Fin 2 → ℝ} (hx : x ∈ K) (hd : d ≠ 0) (h : ¬ Illuminates K d x) :
    ∃ θ : ℝ, IsNormal K θ x ∧ 0 ≤ Real.cos θ * d 0 + Real.sin θ * d 1 := by
  have hxfr : x ∈ frontier K := by
    rw [hK.frontier_eq_sdiff]
    exact ⟨hx, fun hxint => h (illuminates_of_mem_interior hd hxint)⟩
  rw [illuminates_iff_normalCone hK hxfr hd] at h
  push Not at h
  obtain ⟨f, hf_mem, hf_ne, hfd⟩ := h
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have hcoords (v : Fin 2 → ℝ) : f v = f e₀ * v 0 + f e₁ * v 1 := by
    have hv : v = v 0 • e₀ + v 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    calc f v = f (v 0 • e₀ + v 1 • e₁) := congrArg f hv
      _ = f e₀ * v 0 + f e₁ * v 1 := by simp only [map_add, map_smul, smul_eq_mul]; ring
  let z : ℂ := ⟨f e₀, f e₁⟩
  have hz : z ≠ 0 := by
    intro hz
    have hp : f e₀ = 0 := congrArg Complex.re hz
    have hq : f e₁ = 0 := congrArg Complex.im hz
    apply hf_ne
    apply LinearMap.ext
    intro v
    simp only [LinearMap.zero_apply]
    rw [hcoords v, hp, hq]
    ring
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpr (v : Fin 2 → ℝ) : pr z.arg v = f v / ‖z‖ := by
    rw [pr, Complex.cos_arg hz, Complex.sin_arg, hcoords]
    change f e₀ / ‖z‖ * v 0 + f e₁ / ‖z‖ * v 1 = (f e₀ * v 0 + f e₁ * v 1) / ‖z‖
    ring
  refine ⟨z.arg, ⟨hx, fun y hy => ?_⟩, ?_⟩
  · rw [hpr, hpr]
    exact div_le_div_of_nonneg_right (hf_mem y hy) hn.le
  · change 0 ≤ pr z.arg d
    rw [hpr]
    exact div_nonneg hfd hn.le

private lemma apex_of_not_illuminated {K : Set (Fin 2 → ℝ)} (hK : IsConvexBody K)
    {p₁ p₂ p₃ : ℝ} (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h31 : p₃ < p₁ + π)
    {x : Fin 2 → ℝ} (hx : x ∈ K)
    (n1 : ¬ Illuminates K (dir (p₃ - π / 2)) x)
    (n2 : ¬ Illuminates K (dir (p₂ + π / 2)) x)
    (n3 : ¬ Illuminates K (dir (p₁ - π / 2)) x) :
    (IsNormal K p₁ x ∧ IsNormal K p₂ x) ∨ (IsNormal K p₃ x ∧ IsNormal K (p₁ + π) x) ∨
      (IsNormal K (p₂ + π) x ∧ IsNormal K (p₃ + π) x) := by
  obtain ⟨t₁, ht₁, hd₁⟩ := exists_normal_of_not_illuminates hK hx (dir_ne_zero _) n1
  obtain ⟨t₂, ht₂, hd₂⟩ := exists_normal_of_not_illuminates hK hx (dir_ne_zero _) n2
  obtain ⟨t₃, ht₃, hd₃⟩ := exists_normal_of_not_illuminates hK hx (dir_ne_zero _) n3
  simp only [dir_apply_zero, dir_apply_one, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hd₁ hd₃
  simp only [dir_apply_zero, dir_apply_one, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hd₂
  have hs₁ : 0 ≤ Real.sin (p₃ - t₁) := by rw [Real.sin_sub]; nlinarith only [hd₁]
  have hs₂ : 0 ≤ Real.sin (t₂ - p₂) := by rw [Real.sin_sub]; nlinarith only [hd₂]
  have hs₃ : 0 ≤ Real.sin (p₁ - t₃) := by rw [Real.sin_sub]; nlinarith only [hd₃]
  have hperiod : 0 < 2 * π := by positivity
  let k : ℤ := toIocDiv hperiod (p₂ - π) t₂
  let t : ℝ := t₂ - (k : ℝ) * (2 * π)
  have hk := sub_toIocDiv_zsmul_mem_Ioc hperiod (p₂ - π) t₂
  simp only [zsmul_eq_mul] at hk
  change p₂ - π < t ∧ t ≤ p₂ - π + 2 * π at hk
  have ht : IsNormal K t x := by
    have he : t = t₂ + 2 * π * ((-k : ℤ) : ℝ) := by dsimp [t]; push_cast; ring
    rw [he]; exact (isNormal_add_two_pi_mul (-k)).2 ht₂
  have hs : 0 ≤ Real.sin (t - p₂) := by
    have he : t - p₂ = (t₂ - p₂) - (k : ℝ) * (2 * π) := by dsimp [t]; ring
    rw [he, Real.sin_sub_int_mul_two_pi]; exact hs₂
  have hlow : p₂ ≤ t := by
    by_contra! hh
    have hn := Real.sin_neg_of_neg_of_neg_pi_lt
      (show t - p₂ < 0 by linarith) (show -π < t - p₂ by linarith [hk.1])
    linarith
  have hhigh : t ≤ p₂ + π := by linarith [hk.2]
  obtain ⟨a, b, hat, htb, hab, harc⟩ := normal_arc hK.2.2 ht
  have hn : ∀ u : ℝ, a ≤ u → u ≤ b → IsNormal K u x := fun u hau hub =>
    (harc u).2 ⟨0, by simpa using hau, by simpa using hub⟩
  have hside : ∀ p u : ℝ, 0 ≤ Real.sin (p - u) → u ≤ p ∨ p + π ≤ u := by
    intro p u hu
    by_cases h : u ≤ p
    · exact Or.inl h
    · right; by_contra! hh
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt
        (show p - u < 0 by linarith) (show -π < p - u by linarith)
      linarith
  obtain ⟨k₁, ha₁, hb₁⟩ := (harc t₁).1 ht₁
  obtain ⟨k₃, ha₃, hb₃⟩ := (harc t₃).1 ht₃
  have hs₁' : 0 ≤ Real.sin (p₃ - (t₁ + 2 * π * k₁)) := by
    rw [show p₃ - (t₁ + 2 * π * k₁) = (p₃ - t₁) - (k₁ : ℝ) * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]; exact hs₁
  have hs₃' : 0 ≤ Real.sin (p₁ - (t₃ + 2 * π * k₃)) := by
    rw [show p₁ - (t₃ + 2 * π * k₃) = (p₁ - t₃) - (k₃ : ℝ) * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]; exact hs₃
  rcases hside p₃ _ hs₁' with h₁ | h₁ <;> rcases hside p₁ _ hs₃' with h₃ | h₃
  · exact Or.inl ⟨hn p₁ (by linarith) (by linarith), hn p₂ (by linarith) (by linarith)⟩
  · exact Or.inr (Or.inl ⟨hn p₃ (by linarith) (by linarith), hn (p₁ + π) (by linarith) (by linarith)⟩)
  · exfalso; linarith
  · exact Or.inr (Or.inr ⟨hn (p₂ + π) (by linarith) (by linarith),
      hn (p₃ + π) (by linarith) (by linarith)⟩)

private lemma illuminates_of_triple {K : Set (Fin 2 → ℝ)} (hK : IsConvexBody K)
    {u y v : ℝ} (huy : u < y) (hyv : y < v) (huv : v - u < π)
    (hu : IsGap K u) (hv : IsGap K v) (hy : IsGap K (y + π)) :
    ∃ d : Fin 3 → Fin 2 → ℝ, ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  let p₁ : ℝ := u - (π + u - v) / 2
  let p₂ : ℝ := (u + y) / 2
  let p₃ : ℝ := (y + v) / 2
  have h1u : p₁ < u := by dsimp [p₁]; linarith
  have hu2 : u < p₂ := by dsimp [p₂]; linarith
  have h2y : p₂ < y := by dsimp [p₂]; linarith
  have hy3 : y < p₃ := by dsimp [p₃]; linarith
  have h3v : p₃ < v := by dsimp [p₃]; linarith
  have hv1 : v < p₁ + π := by dsimp [p₁]; linarith
  refine ⟨![dir (p₃ - π / 2), dir (p₂ + π / 2), dir (p₁ - π / 2)], fun x hx => ?_⟩
  by_contra h
  have n1 : ¬ Illuminates K (dir (p₃ - π / 2)) x := fun hn => h ⟨0, hn⟩
  have n2 : ¬ Illuminates K (dir (p₂ + π / 2)) x := fun hn => h ⟨1, hn⟩
  have n3 : ¬ Illuminates K (dir (p₁ - π / 2)) x := fun hn => h ⟨2, hn⟩
  rcases apex_of_not_illuminated hK (lt_trans h1u hu2) (lt_trans h2y hy3) (lt_trans h3v hv1)
    hx n1 n2 n3 with hnorm | hnorm | hnorm
  · exact hu ⟨x, p₁, p₂, h1u, hu2, by linarith, hnorm.1, hnorm.2⟩
  · exact hv ⟨x, p₃, p₁ + π, h3v, hv1, by linarith, hnorm.1, hnorm.2⟩
  · exact hy ⟨x, p₂ + π, p₃ + π, by linarith, by linarith, by linarith, hnorm.1, hnorm.2⟩

private lemma shift_zero {α β t : ℝ} {k : ℤ} (hwidth : β - α < π)
    (hlo : α - π < t) (hhi : t < β + π)
    (hklo : α ≤ t + 2 * π * k) (hkhi : t + 2 * π * k ≤ β) : k = 0 := by
  have hpos : 0 ≤ 2 * π := by positivity
  have hkl : -1 < k := by
    by_contra hn
    have hk : k ≤ -1 := le_of_not_gt hn
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_left hkr hpos
    linarith
  have hku : k < 1 := by
    by_contra hn
    have hk : 1 ≤ k := le_of_not_gt hn
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_left hkr hpos
    linarith
  omega

private lemma gap_ends {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty) {θ : ℝ}
    (h : ¬ IsGap K θ) :
    ∃ (u v : ℝ) (x : Fin 2 → ℝ), u < θ ∧ θ < v ∧ v - u < π ∧
      IsGap K u ∧ IsGap K v ∧ IsNormal K u x ∧ IsNormal K v x := by
  obtain ⟨x, a, b, ha, hb, hab, hNa, hNb⟩ := not_not.mp h
  obtain ⟨α, β, hαa, haβ, hwidth, hN⟩ := normal_arc hKi hNa
  obtain ⟨k, hklo, hkhi⟩ := (hN b).mp hNb
  have hk : k = 0 := shift_zero hwidth (by linarith [Real.pi_pos]) (by linarith) hklo hkhi
  subst k
  simp only [Int.cast_zero, mul_zero, add_zero] at hklo hkhi
  have hαβ : α ≤ β := le_trans hαa haβ
  have hNα : IsNormal K α x := (hN α).mpr ⟨0, by simpa using hαβ⟩
  have hNβ : IsNormal K β x := (hN β).mpr ⟨0, by simpa using hαβ⟩
  have hgapα : IsGap K α := by
    rintro ⟨y, c, d, hc, hd, hcd, hNc, hNd⟩
    have hxy : x = y := eq_of_isNormal_strict hNc hNd hc hd hcd hNα
    subst y
    obtain ⟨j, hjlo, hjhi⟩ := (hN c).mp hNc
    have hj : j = 0 := shift_zero hwidth (by linarith) (by linarith [Real.pi_pos]) hjlo hjhi
    subst j
    simp only [Int.cast_zero, mul_zero, add_zero] at hjlo
    linarith
  have hgapβ : IsGap K β := by
    rintro ⟨y, c, d, hc, hd, hcd, hNc, hNd⟩
    have hxy : x = y := eq_of_isNormal_strict hNc hNd hc hd hcd hNβ
    subst y
    obtain ⟨j, hjlo, hjhi⟩ := (hN d).mp hNd
    have hj : j = 0 := shift_zero hwidth (by linarith [Real.pi_pos]) (by linarith) hjlo hjhi
    subst j
    simp only [Int.cast_zero, mul_zero, add_zero] at hjhi
    linarith
  exact ⟨α, β, x, by linarith, by linarith, hwidth, hgapα, hgapβ, hNα, hNβ⟩

private lemma exists_gap_between {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty) (θ : ℝ) :
    ∃ s : ℝ, θ < s ∧ s < θ + π ∧ IsGap K s := by
  by_cases h : IsGap K (θ + π / 2)
  · exact ⟨θ + π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos], h⟩
  · obtain ⟨u, v, _, hu, hv, huv, hgu, hgv, _, _⟩ := gap_ends hKi h
    by_cases hv' : v < θ + π
    · exact ⟨v, by linarith [Real.pi_pos], hv', hgv⟩
    · exact ⟨u, by linarith, by linarith [Real.pi_pos], hgu⟩

private lemma isGap_add_pi_of_noTriple {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty)
    (hno : ¬ ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π))
    {θ : ℝ} (hθ : IsGap K θ) : IsGap K (θ + π) := by
  by_contra h
  obtain ⟨u, v, _, huy, hyv, huv, hu, hv, _, _⟩ := gap_ends hKi h
  apply hno
  refine ⟨u, θ + π, v, huy, hyv, huv, hu, hv, ?_⟩
  have hperiod : IsGap K (θ + 2 * π * (1 : ℤ)) :=
    (isGap_add_two_pi_mul (K := K) (θ := θ) 1).mpr hθ
  convert hperiod using 1; push_cast; ring

private lemma two_gaps_of_noTriple {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty)
    (hno : ¬ ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π)) :
    ∃ a b : ℝ, a < b ∧ b < a + π ∧ IsGap K a ∧ IsGap K b ∧
      (∀ θ, a < θ → θ < b → ¬ IsGap K θ) ∧ (∀ θ, b < θ → θ < a + π → ¬ IsGap K θ) := by
  obtain ⟨a, _, _, ha⟩ := exists_gap_between hKi 0
  obtain ⟨b, hab, hba, hb⟩ := exists_gap_between hKi a
  refine ⟨a, b, hab, hba, ha, hb, ?_, ?_⟩
  · intro θ haθ hθb hθ
    exact hno ⟨a, θ, b, haθ, hθb, by linarith, ha, hb, isGap_add_pi_of_noTriple hKi hno hθ⟩
  · intro θ hbθ hθa hθ
    exact hno ⟨b, θ, a + π, hbθ, hθa, by linarith, hb,
      isGap_add_pi_of_noTriple hKi hno ha, isGap_add_pi_of_noTriple hKi hno hθ⟩

private lemma corner_of_gaps {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty)
    {a b : ℝ} (hab : a < b) (_hba : b - a < π) (hnone : ∀ θ, a < θ → θ < b → ¬ IsGap K θ) :
    ∃ x : Fin 2 → ℝ, IsNormal K a x ∧ IsNormal K b x := by
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  obtain ⟨u, v, x, hum, hmv, huv, hu, hv, hux, hvx⟩ := gap_ends hKi (hnone ((a + b) / 2) ham hmb)
  have hua : u ≤ a := by
    by_contra h
    exact hnone u (lt_of_not_ge h) (lt_trans hum hmb) hu
  have hbv : b ≤ v := by
    by_contra h
    exact hnone v (lt_trans ham hmv) (lt_of_not_ge h) hv
  exact ⟨x, isNormal_of_between hux hvx hua (le_trans hab.le hbv) huv,
    isNormal_of_between hux hvx (le_trans hua hab.le) hbv huv⟩

private lemma eq_of_pr {a b : ℝ} (hab : a < b) (hba : b < a + π)
    {x y : Fin 2 → ℝ} (ha : pr a x = pr a y) (hb : pr b x = pr b y) : x = y := by
  have hs : Real.sin (b - a) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have he (θ : ℝ) : pr θ x = pr θ y := by
    apply mul_left_cancel₀ hs
    rw [pr_comb a b θ x, pr_comb a b θ y, ha, hb]
  ext i; fin_cases i
  · simpa [pr] using he 0
  · simpa [pr] using he (π / 2)

private lemma pr_strict {K : Set (Fin 2 → ℝ)} (hKi : (interior K).Nonempty)
    {θ : ℝ} {x y : Fin 2 → ℝ} (hx : IsNormal K θ x) (hy : IsNormal K (θ + π) y) :
    pr θ y < pr θ x := by
  by_contra hn
  have he : pr θ x = pr θ y := le_antisymm (le_of_not_gt hn) (hx.2 y hy.1)
  apply not_isNormal_add_pi hKi hx
  exact ⟨hx.1, fun z hz => by simpa only [pr_add_pi, he] using hy.2 z hz⟩

private lemma isParallelotope_of_corners {K : Set (Fin 2 → ℝ)} (hK : IsConvexBody K)
    {a b : ℝ} (hab : a < b) (hba : b < a + π) {x₁ x₂ x₃ x₄ : Fin 2 → ℝ}
    (h1a : IsNormal K a x₁) (h1b : IsNormal K b x₁) (h2b : IsNormal K b x₂)
    (h2a : IsNormal K (a + π) x₂) (h3a : IsNormal K (a + π) x₃) (h3b : IsNormal K (b + π) x₃)
    (h4b : IsNormal K (b + π) x₄) (h4a : IsNormal K a x₄) : IsParallelotope K := by
  have ha14 : pr a x₁ = pr a x₄ := le_antisymm (h4a.2 x₁ h1a.1) (h1a.2 x₄ h4a.1)
  have ha23 : pr a x₂ = pr a x₃ := by
    have h := h3a.2 x₂ h2a.1; have h' := h2a.2 x₃ h3a.1
    simp only [pr_add_pi] at h h'; linarith
  have hb12 : pr b x₁ = pr b x₂ := le_antisymm (h2b.2 x₁ h1b.1) (h1b.2 x₂ h2b.1)
  have hb34 : pr b x₃ = pr b x₄ := by
    have h := h4b.2 x₃ h3b.1; have h' := h3b.2 x₄ h4b.1
    simp only [pr_add_pi] at h h'; linarith
  have hA : 0 < pr a x₄ - pr a x₃ := sub_pos.mpr (pr_strict hK.2.2 h4a h3a)
  have hB : 0 < pr b x₂ - pr b x₃ := sub_pos.mpr (pr_strict hK.2.2 h2b h3b)
  have hcorner : x₁ = x₂ + x₄ - x₃ := by
    apply eq_of_pr hab hba
    · simp only [pr_add, pr_sub]; linarith
    · simp only [pr_add, pr_sub]; linarith
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun t => t 0 • (x₄ - x₃) + t 1 • (x₂ - x₃)
      map_add' := fun t₁ t₂ => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r t => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have ha := congrArg (pr a) ht
    have hb := congrArg (pr b) ht
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, pr_add, pr_smul, pr_sub, pr_zero,
      ha23, ← hb34] at ha hb
    have ht0 : t 0 = 0 :=
      (mul_eq_zero.mp (show t 0 * (pr a x₄ - pr a x₃) = 0 by linarith)).resolve_right hA.ne'
    have ht1 : t 1 = 0 :=
      (mul_eq_zero.mp (show t 1 * (pr b x₂ - pr b x₃) = 0 by linarith)).resolve_right hB.ne'
    ext i; fin_cases i
    · exact ht0
    · exact ht1
  have hLbij : Function.Bijective L :=
    ⟨hLinj, LinearMap.injective_iff_surjective.mp hLinj⟩
  let eL : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (LinearEquiv.ofBijective L hLbij).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x₃)
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  let eqv : (Fin (Module.finrank ℝ (Fin 2 → ℝ)) → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim.symm)).toAffineEquiv
  refine ⟨eqv.trans eL, ?_⟩
  ext y
  simp only [AffineEquiv.trans_apply, Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    let t : Fin 2 → ℝ := eqv u
    have ht0 : t 0 ∈ Icc (0 : ℝ) 1 := hu (finCongr hdim.symm 0)
    have ht1 : t 1 ∈ Icc (0 : ℝ) 1 := hu (finCongr hdim.symm 1)
    have hp := hK.1.add_smul_sub_mem h3a.1 h4a.1 ht0
    have hq := hK.1.add_smul_sub_mem h2a.1 h1a.1 ht0
    have hr := hK.1.add_smul_sub_mem hp hq ht1
    have he :
        x₃ + t 0 • (x₄ - x₃) +
          t 1 • (x₂ + t 0 • (x₁ - x₂) - (x₃ + t 0 • (x₄ - x₃))) = eL t := by
      change x₃ + t 0 • (x₄ - x₃) +
          t 1 • (x₂ + t 0 • (x₁ - x₂) - (x₃ + t 0 • (x₄ - x₃))) =
        (t 0 • (x₄ - x₃) + t 1 • (x₂ - x₃)) + x₃
      rw [hcorner]; module
    rw [he] at hr
    exact hr
  · intro hy
    have hay : pr a x₃ ≤ pr a y ∧ pr a y ≤ pr a x₄ := by
      have hlo := h3a.2 y hy; simp only [pr_add_pi] at hlo
      exact ⟨by linarith, h4a.2 y hy⟩
    have hby : pr b x₃ ≤ pr b y ∧ pr b y ≤ pr b x₂ := by
      have hlo := h3b.2 y hy; simp only [pr_add_pi] at hlo
      exact ⟨by linarith, h2b.2 y hy⟩
    let s : ℝ := (pr a y - pr a x₃) / (pr a x₄ - pr a x₃)
    let t : ℝ := (pr b y - pr b x₃) / (pr b x₂ - pr b x₃)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hay.1) hA.le, (div_le_one hA).mpr (by linarith [hay.2])⟩
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hby.1) hB.le, (div_le_one hB).mpr (by linarith [hby.2])⟩
    have hsval : s * (pr a x₄ - pr a x₃) = pr a y - pr a x₃ := div_mul_cancel₀ _ hA.ne'
    have htval : t * (pr b x₂ - pr b x₃) = pr b y - pr b x₃ := div_mul_cancel₀ _ hB.ne'
    refine ⟨eqv.symm ![s, t], fun i => ?_, ?_⟩
    · change (![s, t] : Fin 2 → ℝ) ((finCongr hdim.symm).symm i) ∈ Icc (0 : ℝ) 1
      generalize (finCongr hdim.symm).symm i = j
      fin_cases j
      · exact hs
      · exact ht
    · rw [eqv.apply_symm_apply]
      change (s • (x₄ - x₃) + t • (x₂ - x₃)) + x₃ = y
      apply eq_of_pr hab hba
      · simp only [pr_add, pr_sub, pr_smul, ha23]; linarith
      · simp only [pr_add, pr_sub, pr_smul, ← hb34]; linarith

private lemma isParallelotope_of_noTriple {K : Set (Fin 2 → ℝ)} (hK : IsConvexBody K)
    (hno : ¬ ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π)) :
    IsParallelotope K := by
  obtain ⟨a, b, hab, hba, ha, hb, hfirst, hsecond⟩ := two_gaps_of_noTriple hK.2.2 hno
  have hback : ∀ θ : ℝ, IsGap K θ → IsGap K (θ - π) := by
    intro θ hθ
    have hp : IsGap K (θ + π) := isGap_add_pi_of_noTriple hK.2.2 hno hθ
    have heq : θ - π = (θ + π) + 2 * π * ((-1 : ℤ) : ℝ) := by norm_num; ring
    rw [heq]; exact (isGap_add_two_pi_mul (-1)).mpr hp
  have hthird : ∀ θ : ℝ, a + π < θ → θ < b + π → ¬ IsGap K θ :=
    fun θ h1 h2 hgap => hfirst (θ - π) (by linarith) (by linarith) (hback θ hgap)
  have hfourth : ∀ θ : ℝ, b + π < θ → θ < a + 2 * π → ¬ IsGap K θ :=
    fun θ h1 h2 hgap => hsecond (θ - π) (by linarith) (by linarith) (hback θ hgap)
  obtain ⟨x₁, h1a, h1b⟩ := corner_of_gaps hK.2.2 hab (by linarith) hfirst
  obtain ⟨x₂, h2b, h2a⟩ := corner_of_gaps hK.2.2 hba (by linarith) hsecond
  obtain ⟨x₃, h3a, h3b⟩ := corner_of_gaps hK.2.2 (by linarith : a + π < b + π) (by linarith) hthird
  obtain ⟨x₄, h4b, h4end⟩ := corner_of_gaps hK.2.2 (by linarith : b + π < a + 2 * π)
    (by linarith) hfourth
  have h4a : IsNormal K a x₄ :=
    (isNormal_add_two_pi_mul (θ := a) 1).mp (by simpa only [Int.cast_one, mul_one] using h4end)
  exact isParallelotope_of_corners hK hab hba h1a h1b h2b h2a h3a h3b h4b h4a

/-- For any at most two vectors in `ℝ²`, there is a nonzero linear functional taking nonnegative
values on all of them. -/
private lemma exists_nonzero_nonneg_of_card_le_two (D : Finset (Fin 2 → ℝ)) (hD : D.card ≤ 2) :
    ∃ ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ v ∈ D, 0 ≤ ℓ v := by
  let mkL : ℝ → ℝ → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun a b =>
    { toFun := fun x => a * x 0 + b * x 1
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hmk_ne : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → mkL a b ≠ 0 := by
    intro a b hab h0
    rcases hab with ha | hb
    · have := congr_arg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f ![1, 0]) h0
      simp [mkL] at this; exact ha this
    · have := congr_arg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f ![0, 1]) h0
      simp [mkL] at this; exact hb this
  rcases Nat.le_succ_iff.mp hD with hle1 | h2
  · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
    · have hDe : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
      subst hDe
      exact ⟨mkL 1 0, hmk_ne 1 0 (Or.inl one_ne_zero), by simp⟩
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      by_cases hv : v = 0
      · subst hv
        exact ⟨mkL 1 0, hmk_ne 1 0 (Or.inl one_ne_zero), fun x hx => by
          rw [Finset.mem_singleton.mp hx]; simp [mkL]⟩
      · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hv; ext i; fin_cases i <;> [exact hall.1; exact hall.2]
        refine ⟨mkL (v 0) (v 1), hmk_ne (v 0) (v 1) hne, fun x hx => ?_⟩
        rw [Finset.mem_singleton.mp hx]
        change 0 ≤ v 0 * v 0 + v 1 * v 1
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    let Δ : ℝ := u 0 * v 1 - u 1 * v 0
    by_cases hΔ : Δ = 0
    · by_cases hu : u = 0
      · subst hu
        have hv : v ≠ 0 := huv.symm
        have hne : -v 1 ≠ 0 ∨ v 0 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hv; ext i; fin_cases i
          · simpa using hall.2
          · simp; linarith [hall.1]
        refine ⟨mkL (-v 1) (v 0), hmk_ne _ _ hne, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with hx' | hx'
        · rw [hx']; simp [mkL]
        · rw [Finset.mem_singleton.mp hx']; change 0 ≤ -v 1 * v 0 + v 0 * v 1; linarith
      · have hne : -u 1 ≠ 0 ∨ u 0 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hu; ext i; fin_cases i
          · simpa using hall.2
          · simp; linarith [hall.1]
        refine ⟨mkL (-u 1) (u 0), hmk_ne _ _ hne, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with hx' | hx'
        · rw [hx']; change 0 ≤ -u 1 * u 0 + u 0 * u 1; linarith
        · rw [Finset.mem_singleton.mp hx']; change 0 ≤ -u 1 * v 0 + u 0 * v 1
          dsimp [Δ] at hΔ; linarith
    · let a : ℝ := (v 1 - u 1) / Δ
      let b : ℝ := (u 0 - v 0) / Δ
      have hlu : mkL a b u = 1 := by
        change ((v 1 - u 1) / Δ) * u 0 + ((u 0 - v 0) / Δ) * u 1 = 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
        dsimp [Δ]; ring
      have hlv : mkL a b v = 1 := by
        change ((v 1 - u 1) / Δ) * v 0 + ((u 0 - v 0) / Δ) * v 1 = 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
        dsimp [Δ]; ring
      refine ⟨mkL a b, fun h0 => by
        have := congr_arg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ => f u) h0
        rw [hlu] at this; norm_num at this, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [hlu]; norm_num
      · rw [Finset.mem_singleton.mp hx, hlv]; norm_num

private lemma three_le_illuminationNumber {Q : Set (Fin 2 → ℝ)} (hQ : IsConvexBody Q) :
    3 ≤ illuminationNumber Q := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by simp
  obtain ⟨D, hDcard, hDill⟩ := exists_minLights_attained hdim hQ hQ.frontier_subset
  by_contra hlt
  have hle2 : D.card ≤ 2 := by unfold illuminationNumber at hlt; omega
  obtain ⟨ℓ, hℓ_ne, hℓ_nn⟩ := exists_nonzero_nonneg_of_card_le_two D hle2
  obtain ⟨x, hxQ, hxmax⟩ := hQ.2.1.exists_isMaxOn hQ.nonempty
    ℓ.continuous_of_finiteDimensional.continuousOn
  have hxfr : x ∈ frontier Q := by
    rw [hQ.frontier_eq_sdiff]
    refine ⟨hxQ, fun hxint => ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℝ, ℓ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hℓ_ne (LinearMap.ext hall)
    let w' : Fin 2 → ℝ := if 0 < ℓ w then w else -w
    have hw'_pos : 0 < ℓ w' := by
      dsimp [w']; split_ifs with h
      · exact h
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)
    have hw'_ne : w' ≠ 0 := fun h0 => hw'_pos.ne' (by rw [h0, map_zero])
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    let ε : ℝ := r / (2 * ‖w'‖)
    have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw'_ne))
    have hmem : x + ε • w' ∈ Q := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖w'‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hw'_ne]
      rw [this]; exact half_lt_self hr
    have hle : ℓ (x + ε • w') ≤ ℓ x := hxmax hmem
    rw [map_add, map_smul, smul_eq_mul] at hle
    have : 0 < ε * ℓ w' := mul_pos hε hw'_pos
    linarith
  obtain ⟨v, hvD, hvill⟩ := hDill x hxfr
  have hlt0 : ℓ v < 0 := (illuminates_iff_normalCone hQ hxfr hvill.1).mp hvill ℓ
    (fun y hy => hxmax hy) hℓ_ne
  linarith [hℓ_nn v hvD]

end PlanarHadwiger

@[expose] public section

/-- Every 2-dimensional compact convex body `Q ⊂ ℝ²` satisfies `3 ≤ I(Q) ≤ 4`,
with `I(Q) = 4 ↔ IsParallelotope Q`, and `I(Q) = 3` whenever `Q` is not a parallelogram. -/
theorem planar_hadwiger {Q : Set (Fin 2 → ℝ)} (hQ : IsConvexBody Q) :
    3 ≤ illuminationNumber Q ∧
    illuminationNumber Q ≤ 4 ∧
    (illuminationNumber Q = 4 ↔ IsParallelotope Q) ∧
    (¬ IsParallelotope Q → illuminationNumber Q = 3) := by
  have h3 : 3 ≤ illuminationNumber Q := PlanarHadwiger.three_le_illuminationNumber hQ
  have hnonpar : ¬ IsParallelotope Q → illuminationNumber Q = 3 := by
    intro hnp
    have hle3 : illuminationNumber Q ≤ 3 := by
      by_cases htr : ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧
          PlanarHadwiger.IsGap Q u ∧ PlanarHadwiger.IsGap Q v ∧
          PlanarHadwiger.IsGap Q (y + π)
      · obtain ⟨u, y, v, huy, hyv, huv, hu, hv, hy⟩ := htr
        obtain ⟨d, hd⟩ := PlanarHadwiger.illuminates_of_triple hQ huy hyv huv hu hv hy
        let D : Finset (Fin 2 → ℝ) := Finset.univ.image d
        have hDcard : D.card ≤ 3 := Finset.card_image_le.trans (by simp)
        refine (minLights_le_of_illuminatesSet (U := D) fun x hx => ?_).trans hDcard
        obtain ⟨i, hi⟩ := hd x (hQ.frontier_subset hx)
        exact ⟨d i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
      · exact absurd (PlanarHadwiger.isParallelotope_of_noTriple hQ htr) hnp
    omega
  have hpar : IsParallelotope Q → illuminationNumber Q = 4 := by
    intro hp
    have hdim : 1 ≤ Module.finrank ℝ (Fin 2 → ℝ) := by simp
    have h := hp.illuminationNumber hdim
    simpa using h
  refine ⟨h3, ?_, ⟨?_, hpar⟩, hnonpar⟩
  · by_cases hp : IsParallelotope Q
    · rw [hpar hp]
    · rw [hnonpar hp]; omega
  · intro h4
    by_contra hnp
    have := hnonpar hnp
    omega

/-- Every 2-dimensional compact convex body in any 2-dimensional real normed space satisfies
the ordinary Hadwiger assertion. -/
theorem planar_ordinaryHadwiger {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {Q : Set E} (hQ : IsConvexBody Q) :
    OrdinaryHadwiger Q := by
  let e : E ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    ((Module.finBasisOfFinrankEq ℝ E hdim).equivFun).toAffineEquiv
  rw [← ordinaryHadwiger_affineEquiv_iff e]
  have hQ' : IsConvexBody (e '' Q) := hQ.affineEquiv e
  obtain ⟨_, hle4, hiff4, _⟩ := planar_hadwiger hQ'
  unfold OrdinaryHadwiger
  have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  rw [hfin]
  exact ⟨hle4, hiff4⟩

end

end CubeIllumination
