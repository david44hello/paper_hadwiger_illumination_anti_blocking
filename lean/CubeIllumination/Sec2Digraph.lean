-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeIllumination.Basic

/-!
# Section 2 (Combinatorics & Realization): Directed Subset Covering, Table 1, and Realization

Proves the digraph subset-covering lemmas (Lemma 2.2(2)–(3)), the complete classification
of loopless digraphs on `Fin d` with `minDirSubsetCover R > 2^(d - 1)` (Table 1 of
Theorem 1.1, including sharp next values `3 * 2^(d - 2)` and `5 * 2^(d - 3)`), and the
`ℓ_∞`-contraction realization of every loopless digraph as a combinatorial `d`-cube in
normal form `(1)`.
-/

open Set Finset
open scoped BigOperators Classical

@[expose] public section

namespace CubeIllumination

private lemma adjOf_symm {d : ℕ} {R : Fin d → Fin d → Prop} {i j : Fin d}
    (h : adjOf R i j) : adjOf R j i :=
  h.symm

private lemma adjOf_irrefl {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) (i : Fin d) : ¬ adjOf R i i := by
  rintro (h | h) <;> exact hloop i h

private lemma adjOf_ne {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) {i j : Fin d} (h : adjOf R i j) : i ≠ j :=
  fun heq => adjOf_irrefl hloop i (heq ▸ h)

private lemma dirSubsetCovers_self {d : ℕ} (R : Fin d → Fin d → Prop) (S : Finset (Fin d)) :
    dirSubsetCovers R S S :=
  ⟨Finset.Subset.rfl, fun _ hi => by simp at hi⟩

private lemma minDirSubsetCover_nonempty {d : ℕ} (R : Fin d → Fin d → Prop) :
    {n : ℕ | ∃ F : Finset (Finset (Fin d)), F.card ≤ n ∧
      ∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers R T S}.Nonempty :=
  ⟨(Finset.univ : Finset (Finset (Fin d))).card, Finset.univ, le_rfl,
    fun S => ⟨S, Finset.mem_univ S, dirSubsetCovers_self R S⟩⟩

private lemma exists_minDirSubsetCover {d : ℕ} (R : Fin d → Fin d → Prop) :
    ∃ F : Finset (Finset (Fin d)), F.card ≤ minDirSubsetCover R ∧
      ∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers R T S :=
  Nat.sInf_mem (minDirSubsetCover_nonempty R)

private lemma minDirSubsetCover_le_of_cover {d : ℕ} {R : Fin d → Fin d → Prop}
    {F : Finset (Finset (Fin d))}
    (hF : ∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers R T S) :
    minDirSubsetCover R ≤ F.card :=
  Nat.sInf_le ⟨F, le_rfl, hF⟩

private lemma le_minDirSubsetCover {d : ℕ} {R : Fin d → Fin d → Prop} {k : ℕ}
    (hk : ∀ F : Finset (Finset (Fin d)),
      (∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers R T S) → k ≤ F.card) :
    k ≤ minDirSubsetCover R := by
  obtain ⟨F, hcard, hcov⟩ := exists_minDirSubsetCover R
  exact (hk F hcov).trans hcard

lemma eq_of_dirSubsetCovers_indep {d : ℕ} {R : Fin d → Fin d → Prop}
    {S T : Finset (Fin d)} (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ adjOf R i j)
    (hcov : dirSubsetCovers R T S) : T = S := by
  refine Finset.Subset.antisymm hcov.1 fun i hiS => ?_
  by_contra hiT
  obtain ⟨j, hjT, hij⟩ := hcov.2 i (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)
  exact hind i hiS j (hcov.1 hjT) (Or.inl hij)

/-- Lemma 2.2(1, monotonicity): deleting arrows from `R` can only increase `minDirSubsetCover`. -/
theorem minDirSubsetCover_anti {d : ℕ} {R₁ R₂ : Fin d → Fin d → Prop}
    (hsub : ∀ i j, R₁ i j → R₂ i j) :
    minDirSubsetCover R₂ ≤ minDirSubsetCover R₁ := by
  obtain ⟨F, hcard, hcov⟩ := exists_minDirSubsetCover R₁
  refine (minDirSubsetCover_le_of_cover (R := R₂) (F := F) ?_).trans hcard
  intro S
  obtain ⟨T, hTF, hTS, harrows⟩ := hcov S
  refine ⟨T, hTF, hTS, fun i hi => ?_⟩
  obtain ⟨j, hjT, hij⟩ := harrows i hi
  exact ⟨j, hjT, hsub i j hij⟩

/-- Lemma 2.2(2): every independent set `S` is covered only by `T = S`, so
`indepSetCount R ≤ minDirSubsetCover R`. -/
theorem indepSetCount_le_minDirSubsetCover {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) :
    indepSetCount R ≤ minDirSubsetCover R := by
  have _ := hloop
  refine le_minDirSubsetCover fun F hcov => ?_
  unfold indepSetCount
  refine Finset.card_le_card fun S hS => ?_
  have hind := (Finset.mem_filter.mp hS).2
  obtain ⟨T, hTF, hTS⟩ := hcov S
  rwa [← eq_of_dirSubsetCovers_indep hind hTS]

/-- Lemma 2.2(3): if `R` admits an acyclic orientation choosing one existing arrow per
undirected edge, then `minDirSubsetCover R = indepSetCount R`. -/
theorem minDirSubsetCover_eq_indepSetCount_of_acyclic {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) (hacyc : HasAcyclicOrientation R) :
    minDirSubsetCover R = indepSetCount R := by
  refine le_antisymm ?_ (indepSetCount_le_minDirSubsetCover hloop)
  obtain ⟨ord, hord⟩ := hacyc
  let F : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun S : Finset (Fin d) => ∀ i ∈ S, ∀ j ∈ S, ¬ adjOf R i j
  change minDirSubsetCover R ≤ F.card
  refine minDirSubsetCover_le_of_cover fun S => ?_
  suffices h : ∀ n (S : Finset (Fin d)), S.card = n →
      ∃ T : Finset (Fin d), (∀ i ∈ T, ∀ j ∈ T, ¬ adjOf R i j) ∧ dirSubsetCovers R T S by
    obtain ⟨T, hind, hcov⟩ := h S.card S rfl
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hind⟩, hcov⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    by_cases hS : S.Nonempty
    · obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S ord hS
      let S' := S.filter fun u => u ≠ v ∧ ¬ adjOf R u v
      have hS'sub : S' ⊆ S := Finset.filter_subset _ S
      have hvnS' : v ∉ S' := by simp [S']
      have hS'lt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, fun heq => hvnS' (by rw [heq]; exact hvS)⟩)
      obtain ⟨T', hT'ind, hT'sub, hT'cov⟩ := ih S'.card hS'lt S' rfl
      refine ⟨insert v T', ?_, ?_, ?_⟩
      · intro i hi j hj hadj
        rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact adjOf_irrefl hloop _ hadj
        · exact (Finset.mem_filter.mp (hT'sub hj')).2.2 (adjOf_symm hadj)
        · exact (Finset.mem_filter.mp (hT'sub hi')).2.2 hadj
        · exact hT'ind i hi' j hj' hadj
      · exact Finset.insert_subset hvS (hT'sub.trans hS'sub)
      · intro i hi
        rw [Finset.mem_sdiff] at hi
        obtain ⟨hiS, hiT⟩ := hi
        have hiv : i ≠ v := fun h => hiT (by rw [h]; exact Finset.mem_insert_self v T')
        have hiT' : i ∉ T' := fun h => hiT (Finset.mem_insert_of_mem h)
        by_cases hadj : adjOf R i v
        · refine ⟨v, Finset.mem_insert_self v T', hord i v hadj ?_⟩
          exact lt_of_le_of_ne (hvmax i hiS) fun heq => hiv (ord.injective heq)
        · have hiS' : i ∈ S' := Finset.mem_filter.mpr ⟨hiS, hiv, hadj⟩
          obtain ⟨j, hjT', hij⟩ := hT'cov i (Finset.mem_sdiff.mpr ⟨hiS', hiT'⟩)
          exact ⟨j, Finset.mem_insert_of_mem hjT', hij⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨∅, by simp, dirSubsetCovers_self R ∅⟩

/-! ### Helper lemmas for Table 1 digraph classification -/

private theorem hasAcyclicOrientation_of_rank {d : ℕ} {R : Fin d → Fin d → Prop}
    (rank : Fin d → ℕ)
    (hne : ∀ i j, adjOf R i j → rank i ≠ rank j)
    (hdir : ∀ i j, adjOf R i j → rank i < rank j → R i j) :
    HasAcyclicOrientation R := by
  let key : Fin d → ℕ := fun i => rank i * d + i.val
  have hkey_mono : ∀ {i j : Fin d}, rank i < rank j → key i < key j := by
    intro i j hlt
    have hi := i.isLt
    dsimp [key]
    nlinarith
  have hkey_inj : Function.Injective key := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    dsimp [key] at h
    have hreq : rank i = rank j := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt <;> nlinarith
    rw [hreq] at h
    exact Fin.ext (by omega)
  let cnt : Fin d → ℕ := fun i => (Finset.univ.filter fun k : Fin d => key k < key i).card
  have hcnt_lt : ∀ i : Fin d, cnt i < d := by
    intro i
    calc cnt i
        < (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
          have hi : i ∈ Finset.univ.filter fun k : Fin d => key k < key i := by
            rw [heq]; exact Finset.mem_univ i
          simp at hi
      _ = d := Fintype.card_fin d
  have hcnt_mono : ∀ {i j : Fin d}, key i < key j → cnt i < cnt j := by
    intro i j hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, lt_trans hk.2 hlt⟩
    · intro heq
      have hi : i ∈ Finset.univ.filter fun k : Fin d => key k < key j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [← heq] at hi
      simp at hi
  let f : Fin d → Fin d := fun i => ⟨cnt i, hcnt_lt i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    have hval : cnt i = cnt j := congrArg Fin.val hij
    rcases lt_or_gt_of_ne (fun h => hne' (hkey_inj h)) with hlt | hgt
    · exact ne_of_lt (hcnt_mono hlt) hval
    · exact ne_of_gt (hcnt_mono hgt) hval
  let ord : Fin d ≃ Fin d := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨ord, fun i j hadj hlt => hdir i j hadj ?_⟩
  rcases lt_or_gt_of_ne (hne i j hadj) with h | h
  · exact h
  · exfalso
    have h1 : cnt j < cnt i := hcnt_mono (hkey_mono h)
    have h2 : cnt i < cnt j := hlt
    omega

private noncomputable def indepSetsOn {d : ℕ} (R : Fin d → Fin d → Prop)
    (U : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  U.powerset.filter fun S => ∀ i ∈ S, ∀ j ∈ S, ¬ adjOf R i j

private lemma indepSetCount_eq_mul_pow {d : ℕ} (R : Fin d → Fin d → Prop)
    (U : Finset (Fin d)) (hU : ∀ i j, adjOf R i j → i ∈ U ∧ j ∈ U) :
    indepSetCount R = (indepSetsOn R U).card * 2 ^ (d - U.card) := by
  let I_all : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun S : Finset (Fin d) => ∀ i ∈ S, ∀ j ∈ S, ¬ adjOf R i j
  change I_all.card = (indepSetsOn R U).card * 2 ^ (d - U.card)
  let g : Finset (Fin d) × Finset (Fin d) → Finset (Fin d) := fun p => p.1 ∪ p.2
  have hg_img : (indepSetsOn R U ×ˢ Uᶜ.powerset).image g = I_all := by
    ext S
    simp only [Finset.mem_image, Finset.mem_product, indepSetsOn, I_all,
      Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨⟨A, B⟩, ⟨⟨hAU, hAind⟩, hBU⟩, rfl⟩ i hi j hj hadj
      have ⟨hiU, hjU⟩ := hU i j hadj
      have hiA : i ∈ A := by
        rcases Finset.mem_union.mp hi with h | h
        · exact h
        · exact absurd hiU (Finset.mem_compl.mp (hBU h))
      have hjA : j ∈ A := by
        rcases Finset.mem_union.mp hj with h | h
        · exact h
        · exact absurd hjU (Finset.mem_compl.mp (hBU h))
      exact hAind i hiA j hjA hadj
    · intro hSind
      refine ⟨(S ∩ U, S ∩ Uᶜ), ⟨⟨Finset.inter_subset_right, fun i hi j hj =>
        hSind i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1⟩,
        Finset.inter_subset_right⟩, ?_⟩
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
  have hg_inj : Set.InjOn g ((indepSetsOn R U ×ˢ Uᶜ.powerset : Finset _) : Set _) := by
    intro p hp q hq hpq
    have hpq' : p.1 ∪ p.2 = q.1 ∪ q.2 := hpq
    simp only [Finset.mem_coe, Finset.mem_product, indepSetsOn, Finset.mem_filter,
      Finset.mem_powerset] at hp hq
    ext x
    · constructor <;> intro hx
      · have hxU : x ∈ U := hp.1.1 hx
        have hmem : x ∈ q.1 ∪ q.2 := by rw [← hpq']; exact Finset.mem_union_left p.2 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact absurd hxU (Finset.mem_compl.mp (hq.2 h))
      · have hxU : x ∈ U := hq.1.1 hx
        have hmem : x ∈ p.1 ∪ p.2 := by rw [hpq']; exact Finset.mem_union_left q.2 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact absurd hxU (Finset.mem_compl.mp (hp.2 h))
    · constructor <;> intro hx
      · have hxnU : x ∉ U := Finset.mem_compl.mp (hp.2 hx)
        have hmem : x ∈ q.1 ∪ q.2 := by rw [← hpq']; exact Finset.mem_union_right p.1 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd (hq.1.1 h) hxnU
        · exact h
      · have hxnU : x ∉ U := Finset.mem_compl.mp (hq.2 hx)
        have hmem : x ∈ p.1 ∪ p.2 := by rw [hpq']; exact Finset.mem_union_right q.1 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd (hp.1.1 h) hxnU
        · exact h
  rw [← hg_img, Finset.card_image_of_injOn hg_inj, Finset.card_product,
    Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

private lemma indepSetsOn_disjoint_union_le {d : ℕ} (R : Fin d → Fin d → Prop)
    (U₁ U₂ : Finset (Fin d)) :
    (indepSetsOn R (U₁ ∪ U₂)).card ≤ (indepSetsOn R U₁).card * (indepSetsOn R U₂).card := by
  let g : Finset (Fin d) → Finset (Fin d) × Finset (Fin d) := fun S => (S ∩ U₁, S ∩ U₂)
  have hg_inj : Set.InjOn g ((indepSetsOn R (U₁ ∪ U₂) : Finset _) : Set _) := by
    intro S₁ hS₁ S₂ hS₂ h
    have h1 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
    have h2 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
    have hp1 : S₁ ∩ U₁ = S₂ ∩ U₁ := congrArg Prod.fst h
    have hp2 : S₁ ∩ U₂ = S₂ ∩ U₂ := congrArg Prod.snd h
    ext x
    constructor <;> intro hx
    · rcases Finset.mem_union.mp (h1 hx) with hx1 | hx2
      · exact (Finset.mem_inter.mp (hp1 ▸ Finset.mem_inter.mpr ⟨hx, hx1⟩)).1
      · exact (Finset.mem_inter.mp (hp2 ▸ Finset.mem_inter.mpr ⟨hx, hx2⟩)).1
    · rcases Finset.mem_union.mp (h2 hx) with hx1 | hx2
      · exact (Finset.mem_inter.mp (hp1.symm ▸ Finset.mem_inter.mpr ⟨hx, hx1⟩)).1
      · exact (Finset.mem_inter.mp (hp2.symm ▸ Finset.mem_inter.mpr ⟨hx, hx2⟩)).1
  calc (indepSetsOn R (U₁ ∪ U₂)).card
      = ((indepSetsOn R (U₁ ∪ U₂)).image g).card := (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ (indepSetsOn R U₁ ×ˢ indepSetsOn R U₂).card := by
        refine Finset.card_le_card ?_
        rintro p hp
        rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
        have hSind := (Finset.mem_filter.mp hS).2
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            fun i hi j hj => hSind i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            fun i hi j hj => hSind i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1⟩
    _ = (indepSetsOn R U₁).card * (indepSetsOn R U₂).card := Finset.card_product _ _

private lemma indepSetsOn_disjoint_union_eq {d : ℕ} (R : Fin d → Fin d → Prop)
    (U₁ U₂ : Finset (Fin d)) (hdisj : Disjoint U₁ U₂)
    (hcross : ∀ i ∈ U₁, ∀ j ∈ U₂, ¬ adjOf R i j) :
    (indepSetsOn R (U₁ ∪ U₂)).card = (indepSetsOn R U₁).card * (indepSetsOn R U₂).card := by
  refine le_antisymm (indepSetsOn_disjoint_union_le R U₁ U₂) ?_
  let g : Finset (Fin d) × Finset (Fin d) → Finset (Fin d) := fun p => p.1 ∪ p.2
  have hg_inj : Set.InjOn g ((indepSetsOn R U₁ ×ˢ indepSetsOn R U₂ : Finset _) : Set _) := by
    intro p hp q hq hpq
    have hpq' : p.1 ∪ p.2 = q.1 ∪ q.2 := hpq
    simp only [Finset.mem_coe, Finset.mem_product, indepSetsOn, Finset.mem_filter,
      Finset.mem_powerset] at hp hq
    ext x
    · constructor <;> intro hx
      · have hx1 : x ∈ U₁ := hp.1.1 hx
        have hmem : x ∈ q.1 ∪ q.2 := by rw [← hpq']; exact Finset.mem_union_left p.2 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact absurd (hq.2.1 h) (Finset.disjoint_left.mp hdisj hx1)
      · have hx1 : x ∈ U₁ := hq.1.1 hx
        have hmem : x ∈ p.1 ∪ p.2 := by rw [hpq']; exact Finset.mem_union_left q.2 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact absurd (hp.2.1 h) (Finset.disjoint_left.mp hdisj hx1)
    · constructor <;> intro hx
      · have hx2 : x ∈ U₂ := hp.2.1 hx
        have hmem : x ∈ q.1 ∪ q.2 := by rw [← hpq']; exact Finset.mem_union_right p.1 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd hx2 (Finset.disjoint_left.mp hdisj (hq.1.1 h))
        · exact h
      · have hx2 : x ∈ U₂ := hq.2.1 hx
        have hmem : x ∈ p.1 ∪ p.2 := by rw [hpq']; exact Finset.mem_union_right q.1 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd hx2 (Finset.disjoint_left.mp hdisj (hp.1.1 h))
        · exact h
  rw [← Finset.card_product, ← Finset.card_image_of_injOn hg_inj]
  refine Finset.card_le_card ?_
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨⟨A, B⟩, hAB, rfl⟩
  simp only [Finset.mem_product, indepSetsOn, Finset.mem_filter, Finset.mem_powerset] at hAB ⊢
  refine ⟨Finset.union_subset_union hAB.1.1 hAB.2.1, fun i hi j hj hadj => ?_⟩
  rcases Finset.mem_union.mp hi with hiA | hiB <;>
  rcases Finset.mem_union.mp hj with hjA | hjB
  · exact hAB.1.2 i hiA j hjA hadj
  · exact hcross i (hAB.1.1 hiA) j (hAB.2.1 hjB) hadj
  · exact hcross j (hAB.1.1 hjA) i (hAB.2.1 hiB) (adjOf_symm hadj)
  · exact hAB.2.2 i hiB j hjB hadj

private lemma indepSetsOn_pair_eq {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) {a b : Fin d} (hab : a ≠ b) (hadj : adjOf R a b) :
    (indepSetsOn R {a, b}).card = 3 := by
  have heq : indepSetsOn R {a, b} = {∅, {a}, {b}} := by
    ext S
    simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hind⟩
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · exact absurd hadj (hind a ha b hb)
      · right; left; ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => by rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
                            · rfl
                            · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hb,
               fun hx => hx ▸ ha⟩
      · right; right; ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => by rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
                            · exact absurd hx ha
                            · exact Finset.mem_singleton.mp hx',
               fun hx => hx ▸ hb⟩
      · left; ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact ha hx
        · exact hb (Finset.mem_singleton.mp hx' ▸ hx)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Finset.empty_subset _, by simp⟩
      · refine ⟨by simp, fun i hi j hj => ?_⟩
        rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
        exact adjOf_irrefl hloop a
      · refine ⟨by simp, fun i hi j hj => ?_⟩
        rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
        exact adjOf_irrefl hloop b
  rw [heq]
  have h1 : (∅ : Finset (Fin d)) ≠ {a} := (Finset.singleton_ne_empty a).symm
  have h2 : (∅ : Finset (Fin d)) ≠ {b} := (Finset.singleton_ne_empty b).symm
  have h3 : ({a} : Finset (Fin d)) ≠ {b} := fun h => hab (Finset.singleton_injective h)
  simp [h1, h2, h3]

private lemma indepSetsOn_P3_le {d : ℕ} {R : Fin d → Fin d → Prop}
    {a b c : Fin d} (hadj1 : adjOf R a b) (hadj2 : adjOf R b c) :
    (indepSetsOn R {a, b, c}).card ≤ 5 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := indepSetsOn R {a, b, c})
    (p := fun S => b ∈ S)
  have h1 : ((indepSetsOn R {a, b, c}).filter fun S => b ∈ S).card ≤ 1 := by
    calc ((indepSetsOn R {a, b, c}).filter fun S => b ∈ S).card
        ≤ ({{b}} : Finset (Finset (Fin d))).card := by
          refine Finset.card_le_card fun S hS => ?_
          rw [Finset.mem_filter] at hS
          obtain ⟨hSind, hbS⟩ := hS
          rw [indepSetsOn, Finset.mem_filter, Finset.mem_powerset] at hSind
          rw [Finset.mem_singleton]
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hx' := hSind.1 hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl | rfl
            · exact absurd hadj1 (hSind.2 _ hx _ hbS)
            · rfl
            · exact absurd hadj2 (hSind.2 _ hbS _ hx)
          · rintro rfl; exact hbS
      _ = 1 := Finset.card_singleton _
  have h2 : ((indepSetsOn R {a, b, c}).filter fun S => b ∉ S).card ≤ 4 := by
    calc ((indepSetsOn R {a, b, c}).filter fun S => b ∉ S).card
        ≤ (({a, c} : Finset (Fin d)).powerset).card := by
          refine Finset.card_le_card fun S hS => ?_
          rw [Finset.mem_filter] at hS
          have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS.1).1
          rw [Finset.mem_powerset]
          intro x hx
          have hx' := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl
          · left; rfl
          · exact absurd hx hS.2
          · right; rfl
      _ = 2 ^ ({a, c} : Finset (Fin d)).card := Finset.card_powerset _
      _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by
          calc ({a, c} : Finset (Fin d)).card ≤ ({c} : Finset (Fin d)).card + 1 :=
                Finset.card_insert_le _ _
            _ = 2 := by simp)
      _ = 4 := by norm_num
  omega

private lemma indepSetsOn_K3_le {d : ℕ} {R : Fin d → Fin d → Prop}
    {a b c : Fin d} (hab : adjOf R a b) (hbc : adjOf R b c) (hca : adjOf R c a) :
    (indepSetsOn R {a, b, c}).card ≤ 4 := by
  calc (indepSetsOn R {a, b, c}).card
      ≤ ({∅, {a}, {b}, {c}} : Finset (Finset (Fin d))).card := by
        refine Finset.card_le_card fun S hS => ?_
        rw [indepSetsOn, Finset.mem_filter, Finset.mem_powerset] at hS
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases ha : a ∈ S
        · right; left; ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ ha⟩
          have hx' := hS.1 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl
          · rfl
          · exact absurd hab (hS.2 _ ha _ hx)
          · exact absurd hca (hS.2 _ hx _ ha)
        · by_cases hb : b ∈ S
          · right; right; left; ext x
            simp only [Finset.mem_singleton]
            refine ⟨fun hx => ?_, fun hx => hx ▸ hb⟩
            have hx' := hS.1 hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl | rfl
            · exact absurd hx ha
            · rfl
            · exact absurd hbc (hS.2 _ hb _ hx)
          · by_cases hc : c ∈ S
            · right; right; right; ext x
              simp only [Finset.mem_singleton]
              refine ⟨fun hx => ?_, fun hx => hx ▸ hc⟩
              have hx' := hS.1 hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with rfl | rfl | rfl
              · exact absurd hx ha
              · exact absurd hx hb
              · rfl
            · left; ext x
              simp only [Finset.notMem_empty, iff_false]
              intro hx
              have hx' := hS.1 hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with rfl | rfl | rfl
              · exact ha hx
              · exact hb hx
              · exact hc hx
    _ ≤ 4 := by
        calc ({∅, {a}, {b}, {c}} : Finset (Finset (Fin d))).card
            ≤ ({{a}, {b}, {c}} : Finset (Finset (Fin d))).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({{b}, {c}} : Finset (Finset (Fin d))).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({{c}} : Finset (Finset (Fin d))).card + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp

private lemma indepSetsOn_P4_le {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) {a b c e : Fin d}
    (hce : c ≠ e) (hab : adjOf R a b) (hbc : adjOf R b c) (hce_adj : adjOf R c e) :
    (indepSetsOn R {a, b, c, e}).card ≤ 8 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := indepSetsOn R {a, b, c, e})
    (p := fun S => b ∈ S)
  have h1 : ((indepSetsOn R {a, b, c, e}).filter fun S => b ∈ S).card ≤ 2 := by
    calc ((indepSetsOn R {a, b, c, e}).filter fun S => b ∈ S).card
        ≤ ({{b}, {b, e}} : Finset (Finset (Fin d))).card := by
          refine Finset.card_le_card fun S hS => ?_
          rw [Finset.mem_filter] at hS
          obtain ⟨hSind, hbS⟩ := hS
          rw [indepSetsOn, Finset.mem_filter, Finset.mem_powerset] at hSind
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases he : e ∈ S
          · right; ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hx => ?_, ?_⟩
            · have hx' := hSind.1 hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with rfl | rfl | rfl | rfl
              · exact absurd hab (hSind.2 _ hx _ hbS)
              · left; rfl
              · exact absurd hbc (hSind.2 _ hbS _ hx)
              · right; rfl
            · rintro (rfl | rfl) <;> assumption
          · left; ext x
            simp only [Finset.mem_singleton]
            refine ⟨fun hx => ?_, fun hx => hx ▸ hbS⟩
            have hx' := hSind.1 hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl | rfl | rfl
            · exact absurd hab (hSind.2 _ hx _ hbS)
            · rfl
            · exact absurd hbc (hSind.2 _ hbS _ hx)
            · exact absurd hx he
      _ ≤ 2 := by
          calc ({{b}, {b, e}} : Finset (Finset (Fin d))).card
              ≤ ({{b, e}} : Finset (Finset (Fin d))).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp
  have h2 : ((indepSetsOn R {a, b, c, e}).filter fun S => b ∉ S).card ≤ 6 := by
    calc ((indepSetsOn R {a, b, c, e}).filter fun S => b ∉ S).card
        ≤ (indepSetsOn R ({a} ∪ {c, e})).card := by
          refine Finset.card_le_card fun S hS => ?_
          rw [Finset.mem_filter] at hS
          obtain ⟨hSind, hbnS⟩ := hS
          rw [indepSetsOn, Finset.mem_filter, Finset.mem_powerset] at hSind ⊢
          refine ⟨fun x hx => ?_, hSind.2⟩
          have hx' := hSind.1 hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx' ⊢
          rcases hx' with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hx hbnS
          · right; left; rfl
          · right; right; rfl
      _ ≤ (indepSetsOn R {a}).card * (indepSetsOn R {c, e}).card :=
          indepSetsOn_disjoint_union_le R {a} {c, e}
      _ ≤ 2 * 3 := by
          rw [indepSetsOn_pair_eq hloop hce hce_adj]
          gcongr
          calc (indepSetsOn R {a}).card ≤ ({a} : Finset (Fin d)).powerset.card :=
                Finset.card_filter_le _ _
            _ = 2 := by simp
      _ = 6 := by norm_num
  omega

private lemma no_P4 {d : ℕ} {R : Fin d → Fin d → Prop} (hloop : ∀ i, ¬ R i i)
    {a b c e : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (h1 : adjOf R a b) (h2 : adjOf R b c) (h3 : adjOf R c e) :
    minDirSubsetCover R ≤ 2 ^ (d - 1) := by
  let R' : Fin d → Fin d → Prop := fun i j =>
    R i j ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
             (i = b ∧ j = c) ∨ (i = c ∧ j = b) ∨
             (i = c ∧ j = e) ∨ (i = e ∧ j = c))
  have hsub : ∀ i j, R' i j → R i j := fun _ _ h => h.1
  have hloop' : ∀ i, ¬ R' i i := fun i h => hloop i h.1
  have h1' : adjOf R' a b := by
    rcases h1 with h | h
    · exact Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have h2' : adjOf R' b c := by
    rcases h2 with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have h3' : adjOf R' c e := by
    rcases h3 with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let rc : ℕ := if R b c then 20 else 5
  let rank : Fin d → ℕ := fun x =>
    if x = b then 10
    else if x = a then (if R a b then 9 else 11)
    else if x = c then rc
    else if x = e then (if R c e then rc + 1 else rc - 1)
    else 0
  have hrb : rank b = 10 := by simp [rank]
  have hra : rank a = if R a b then 9 else 11 := by simp [rank, hab]
  have hrc : rank c = rc := by simp [rank, hbc.symm, hac.symm]
  have hre : rank e = if R c e then rc + 1 else rc - 1 := by
    simp [rank, hbe.symm, hae.symm, hce.symm]
  have hadj_cases : ∀ {i j}, adjOf R' i j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
      (i = b ∧ j = c) ∨ (i = c ∧ j = b) ∨ (i = c ∧ j = e) ∨ (i = e ∧ j = c) := by
    intro i j hadj
    rcases hadj with h | h
    · exact h.2
    · rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hacyc : HasAcyclicOrientation R' := by
    refine hasAcyclicOrientation_of_rank rank ?_ ?_
    · intro i j hadj
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj, hra, hrb]; split_ifs <;> omega
      · rw [hi, hj, hrb, hra]; split_ifs <;> omega
      · rw [hi, hj, hrb, hrc]; dsimp [rc]; split_ifs <;> omega
      · rw [hi, hj, hrc, hrb]; dsimp [rc]; split_ifs <;> omega
      · rw [hi, hj, hrc, hre]; dsimp [rc]; split_ifs <;> omega
      · rw [hi, hj, hre, hrc]; dsimp [rc]; split_ifs <;> omega
    · intro i j hadj hlt
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj] at hlt ⊢; rw [hra, hrb] at hlt
        by_cases h : R a b
        · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrb, hra] at hlt
        by_cases h : R a b
        · simp [h] at hlt
        · exact ⟨h1.resolve_left h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [hi, hj] at hlt ⊢; rw [hrb, hrc] at hlt
        by_cases h : R b c
        · exact ⟨h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · simp [rc, h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrc, hrb] at hlt
        by_cases h : R b c
        · simp [rc, h] at hlt
        · exact ⟨h2.resolve_left h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · rw [hi, hj] at hlt ⊢; rw [hrc, hre] at hlt
        by_cases h : R c e
        · exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        · simp only [if_neg h] at hlt; omega
      · rw [hi, hj] at hlt ⊢; rw [hre, hrc] at hlt
        by_cases h : R c e
        · simp only [if_pos h] at hlt; omega
        · exact ⟨h3.resolve_left h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let U : Finset (Fin d) := {a, b, c, e}
  have hUcard : U.card = 4 := by simp [U, hab, hac, hae, hbc, hbe, hce]
  have hd4 : 4 ≤ d := hUcard ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin d)
  have hU : ∀ i j, adjOf R' i j → i ∈ U ∧ j ∈ U := by
    intro i j hadj
    rcases hadj with h | h <;>
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [U]
  calc minDirSubsetCover R
      ≤ minDirSubsetCover R' := minDirSubsetCover_anti hsub
    _ = indepSetCount R' := minDirSubsetCover_eq_indepSetCount_of_acyclic hloop' hacyc
    _ = (indepSetsOn R' U).card * 2 ^ (d - U.card) := indepSetCount_eq_mul_pow R' U hU
    _ ≤ 8 * 2 ^ (d - 4) := by
        rw [hUcard]
        gcongr
        exact indepSetsOn_P4_le hloop' hce h1' h2' h3'
    _ = 2 ^ (d - 1) := by
        have hpow : d - 1 = 3 + (d - 4) := by omega
        rw [hpow, pow_add]
        norm_num

private lemma no_3K2 {d : ℕ} {R : Fin d → Fin d → Prop} (hloop : ∀ i, ¬ R i i)
    {a b c e u v : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hau : a ≠ u) (hav : a ≠ v)
    (hbc : b ≠ c) (hbe : b ≠ e) (hbu : b ≠ u) (hbv : b ≠ v)
    (hce : c ≠ e) (hcu : c ≠ u) (hcv : c ≠ v)
    (heu : e ≠ u) (hev : e ≠ v) (huv : u ≠ v)
    (h1 : adjOf R a b) (h2 : adjOf R c e) (h3 : adjOf R u v) :
    minDirSubsetCover R ≤ 2 ^ (d - 1) := by
  let R' : Fin d → Fin d → Prop := fun i j =>
    R i j ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
             (i = c ∧ j = e) ∨ (i = e ∧ j = c) ∨
             (i = u ∧ j = v) ∨ (i = v ∧ j = u))
  have hsub : ∀ i j, R' i j → R i j := fun _ _ h => h.1
  have hloop' : ∀ i, ¬ R' i i := fun i h => hloop i h.1
  have h1' : adjOf R' a b := by
    rcases h1 with h | h
    · exact Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have h2' : adjOf R' c e := by
    rcases h2 with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have h3' : adjOf R' u v := by
    rcases h3 with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let rank : Fin d → ℕ := fun x =>
    if x = a then (if R a b then 0 else 1)
    else if x = b then (if R a b then 1 else 0)
    else if x = c then (if R c e then 0 else 1)
    else if x = e then (if R c e then 1 else 0)
    else if x = u then (if R u v then 0 else 1)
    else if x = v then (if R u v then 1 else 0)
    else 0
  have hra : rank a = if R a b then 0 else 1 := by simp [rank]
  have hrb : rank b = if R a b then 1 else 0 := by simp [rank, hab.symm]
  have hrc : rank c = if R c e then 0 else 1 := by simp [rank, hac.symm, hbc.symm]
  have hre : rank e = if R c e then 1 else 0 := by simp [rank, hae.symm, hbe.symm, hce.symm]
  have hru : rank u = if R u v then 0 else 1 := by
    simp [rank, hau.symm, hbu.symm, hcu.symm, heu.symm]
  have hrv : rank v = if R u v then 1 else 0 := by
    simp [rank, hav.symm, hbv.symm, hcv.symm, hev.symm, huv.symm]
  have hadj_cases : ∀ {i j}, adjOf R' i j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
      (i = c ∧ j = e) ∨ (i = e ∧ j = c) ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro i j hadj
    rcases hadj with h | h
    · exact h.2
    · rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hacyc : HasAcyclicOrientation R' := by
    refine hasAcyclicOrientation_of_rank rank ?_ ?_
    · intro i j hadj
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj, hra, hrb]; split_ifs <;> omega
      · rw [hi, hj, hrb, hra]; split_ifs <;> omega
      · rw [hi, hj, hrc, hre]; split_ifs <;> omega
      · rw [hi, hj, hre, hrc]; split_ifs <;> omega
      · rw [hi, hj, hru, hrv]; split_ifs <;> omega
      · rw [hi, hj, hrv, hru]; split_ifs <;> omega
    · intro i j hadj hlt
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj] at hlt ⊢; rw [hra, hrb] at hlt
        by_cases h : R a b
        · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrb, hra] at hlt
        by_cases h : R a b
        · simp [h] at hlt
        · exact ⟨h1.resolve_left h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [hi, hj] at hlt ⊢; rw [hrc, hre] at hlt
        by_cases h : R c e
        · exact ⟨h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hre, hrc] at hlt
        by_cases h : R c e
        · simp [h] at hlt
        · exact ⟨h2.resolve_left h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · rw [hi, hj] at hlt ⊢; rw [hru, hrv] at hlt
        by_cases h : R u v
        · exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrv, hru] at hlt
        by_cases h : R u v
        · simp [h] at hlt
        · exact ⟨h3.resolve_left h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let U : Finset (Fin d) := ({a, b} ∪ {c, e}) ∪ {u, v}
  have hUeq : U = {a, b, c, e, u, v} := by
    ext x; simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hUcard : U.card = 6 := by
    rw [hUeq]
    simp [hab, hac, hae, hau, hav, hbc, hbe, hbu, hbv, hce, hcu, hcv, heu, hev, huv]
  have hd6 : 6 ≤ d := hUcard ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin d)
  have hU : ∀ i j, adjOf R' i j → i ∈ U ∧ j ∈ U := by
    intro i j hadj
    rcases hadj with h | h <;>
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [U]
  have hindU : (indepSetsOn R' U).card ≤ 27 := by
    calc (indepSetsOn R' U).card
        ≤ (indepSetsOn R' ({a, b} ∪ {c, e})).card * (indepSetsOn R' {u, v}).card :=
          indepSetsOn_disjoint_union_le R' _ _
      _ ≤ ((indepSetsOn R' {a, b}).card * (indepSetsOn R' {c, e}).card) *
            (indepSetsOn R' {u, v}).card := by
          gcongr; exact indepSetsOn_disjoint_union_le R' _ _
      _ = 3 * 3 * 3 := by
          rw [indepSetsOn_pair_eq hloop' hab h1', indepSetsOn_pair_eq hloop' hce h2',
              indepSetsOn_pair_eq hloop' huv h3']
      _ = 27 := by norm_num
  calc minDirSubsetCover R
      ≤ minDirSubsetCover R' := minDirSubsetCover_anti hsub
    _ = indepSetCount R' := minDirSubsetCover_eq_indepSetCount_of_acyclic hloop' hacyc
    _ = (indepSetsOn R' U).card * 2 ^ (d - U.card) := indepSetCount_eq_mul_pow R' U hU
    _ ≤ 27 * 2 ^ (d - 6) := by rw [hUcard]; gcongr
    _ ≤ 32 * 2 ^ (d - 6) := by gcongr; norm_num
    _ = 2 ^ (d - 1) := by
        have hpow : d - 1 = 5 + (d - 6) := by omega
        rw [hpow, pow_add]
        norm_num

private lemma no_P3_plus_K2 {d : ℕ} {R : Fin d → Fin d → Prop} (hloop : ∀ i, ¬ R i i)
    {a b c u v : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hav : a ≠ v)
    (hbc : b ≠ c) (hbu : b ≠ u) (hbv : b ≠ v)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v)
    (h1 : adjOf R a b) (h2 : adjOf R b c) (h3 : adjOf R u v) :
    minDirSubsetCover R ≤ 2 ^ (d - 1) := by
  let R' : Fin d → Fin d → Prop := fun i j =>
    R i j ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
             (i = b ∧ j = c) ∨ (i = c ∧ j = b) ∨
             (i = u ∧ j = v) ∨ (i = v ∧ j = u))
  have hsub : ∀ i j, R' i j → R i j := fun _ _ h => h.1
  have hloop' : ∀ i, ¬ R' i i := fun i h => hloop i h.1
  have h1' : adjOf R' a b := by
    rcases h1 with h | h
    · exact Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have h2' : adjOf R' b c := by
    rcases h2 with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have h3' : adjOf R' u v := by
    rcases h3 with h | h
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let rank : Fin d → ℕ := fun x =>
    if x = b then 10
    else if x = a then (if R a b then 9 else 11)
    else if x = c then (if R b c then 11 else 9)
    else if x = u then (if R u v then 0 else 1)
    else if x = v then (if R u v then 1 else 0)
    else 0
  have hrb : rank b = 10 := by simp [rank]
  have hra : rank a = if R a b then 9 else 11 := by simp [rank, hab]
  have hrc : rank c = if R b c then 11 else 9 := by simp [rank, hbc.symm, hac.symm]
  have hru : rank u = if R u v then 0 else 1 := by simp [rank, hbu.symm, hau.symm, hcu.symm]
  have hrv : rank v = if R u v then 1 else 0 := by
    simp [rank, hbv.symm, hav.symm, hcv.symm, huv.symm]
  have hadj_cases : ∀ {i j}, adjOf R' i j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
      (i = b ∧ j = c) ∨ (i = c ∧ j = b) ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro i j hadj
    rcases hadj with h | h
    · exact h.2
    · rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hacyc : HasAcyclicOrientation R' := by
    refine hasAcyclicOrientation_of_rank rank ?_ ?_
    · intro i j hadj
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj, hra, hrb]; split_ifs <;> omega
      · rw [hi, hj, hrb, hra]; split_ifs <;> omega
      · rw [hi, hj, hrb, hrc]; split_ifs <;> omega
      · rw [hi, hj, hrc, hrb]; split_ifs <;> omega
      · rw [hi, hj, hru, hrv]; split_ifs <;> omega
      · rw [hi, hj, hrv, hru]; split_ifs <;> omega
    · intro i j hadj hlt
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj] at hlt ⊢; rw [hra, hrb] at hlt
        by_cases h : R a b
        · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrb, hra] at hlt
        by_cases h : R a b
        · simp [h] at hlt
        · exact ⟨h1.resolve_left h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [hi, hj] at hlt ⊢; rw [hrb, hrc] at hlt
        by_cases h : R b c
        · exact ⟨h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrc, hrb] at hlt
        by_cases h : R b c
        · simp [h] at hlt
        · exact ⟨h2.resolve_left h, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · rw [hi, hj] at hlt ⊢; rw [hru, hrv] at hlt
        by_cases h : R u v
        · exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hrv, hru] at hlt
        by_cases h : R u v
        · simp [h] at hlt
        · exact ⟨h3.resolve_left h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let U : Finset (Fin d) := {a, b, c} ∪ {u, v}
  have hUeq : U = {a, b, c, u, v} := by
    ext x; simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hUcard : U.card = 5 := by
    rw [hUeq]
    simp [hab, hac, hau, hav, hbc, hbu, hbv, hcu, hcv, huv]
  have hd5 : 5 ≤ d := hUcard ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin d)
  have hU : ∀ i j, adjOf R' i j → i ∈ U ∧ j ∈ U := by
    intro i j hadj
    rcases hadj with h | h <;>
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [U]
  have hindU : (indepSetsOn R' U).card ≤ 15 := by
    calc (indepSetsOn R' U).card
        ≤ (indepSetsOn R' {a, b, c}).card * (indepSetsOn R' {u, v}).card :=
          indepSetsOn_disjoint_union_le R' _ _
      _ ≤ 5 * 3 := by
          rw [indepSetsOn_pair_eq hloop' huv h3']
          gcongr
          exact indepSetsOn_P3_le h1' h2'
      _ = 15 := by norm_num
  calc minDirSubsetCover R
      ≤ minDirSubsetCover R' := minDirSubsetCover_anti hsub
    _ = indepSetCount R' := minDirSubsetCover_eq_indepSetCount_of_acyclic hloop' hacyc
    _ = (indepSetsOn R' U).card * 2 ^ (d - U.card) := indepSetCount_eq_mul_pow R' U hU
    _ ≤ 15 * 2 ^ (d - 5) := by rw [hUcard]; gcongr
    _ ≤ 16 * 2 ^ (d - 5) := by gcongr; norm_num
    _ = 2 ^ (d - 1) := by
        have hpow : d - 1 = 4 + (d - 5) := by omega
        rw [hpow, pow_add]
        norm_num

private lemma no_sink_K3 {d : ℕ} {R : Fin d → Fin d → Prop} (hloop : ∀ i, ¬ R i i)
    {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : R x z) (h2 : R y z) (h3 : adjOf R x y) :
    minDirSubsetCover R ≤ 2 ^ (d - 1) := by
  let R' : Fin d → Fin d → Prop := fun i j =>
    R i j ∧ ((i = x ∧ j = y) ∨ (i = y ∧ j = x) ∨
             (i = x ∧ j = z) ∨ (i = z ∧ j = x) ∨
             (i = y ∧ j = z) ∨ (i = z ∧ j = y))
  have hsub : ∀ i j, R' i j → R i j := fun _ _ h => h.1
  have hloop' : ∀ i, ¬ R' i i := fun i h => hloop i h.1
  have hxy' : adjOf R' x y := by
    rcases h3 with h | h
    · exact Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hxz' : adjOf R' x z := Or.inl ⟨h1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hyz' : adjOf R' y z := Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  let rank : Fin d → ℕ := fun w =>
    if w = z then 2
    else if w = x then (if R x y then 0 else 1)
    else if w = y then (if R x y then 1 else 0)
    else 0
  have hrz : rank z = 2 := by simp [rank]
  have hrx : rank x = if R x y then 0 else 1 := by simp [rank, hxz]
  have hry : rank y = if R x y then 1 else 0 := by simp [rank, hyz, hxy.symm]
  have hadj_cases : ∀ {i j}, adjOf R' i j →
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) ∨
      (i = x ∧ j = z) ∨ (i = z ∧ j = x) ∨ (i = y ∧ j = z) ∨ (i = z ∧ j = y) := by
    intro i j hadj
    rcases hadj with h | h
    · exact h.2
    · rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hacyc : HasAcyclicOrientation R' := by
    refine hasAcyclicOrientation_of_rank rank ?_ ?_
    · intro i j hadj
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj, hrx, hry]; split_ifs <;> omega
      · rw [hi, hj, hry, hrx]; split_ifs <;> omega
      · rw [hi, hj, hrx, hrz]; split_ifs <;> omega
      · rw [hi, hj, hrz, hrx]; split_ifs <;> omega
      · rw [hi, hj, hry, hrz]; split_ifs <;> omega
      · rw [hi, hj, hrz, hry]; split_ifs <;> omega
    · intro i j hadj hlt
      rcases hadj_cases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj] at hlt ⊢; rw [hrx, hry] at hlt
        by_cases h : R x y
        · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
        · simp [h] at hlt
      · rw [hi, hj] at hlt ⊢; rw [hry, hrx] at hlt
        by_cases h : R x y
        · simp [h] at hlt
        · exact ⟨h3.resolve_left h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [hi, hj]; exact ⟨h1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · rw [hi, hj] at hlt; rw [hrz, hrx] at hlt; split_ifs at hlt <;> omega
      · rw [hi, hj]; exact ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      · rw [hi, hj] at hlt; rw [hrz, hry] at hlt; split_ifs at hlt <;> omega
  let U : Finset (Fin d) := {x, y, z}
  have hUcard : U.card = 3 := by simp [U, hxy, hxz, hyz]
  have hd3 : 3 ≤ d := hUcard ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin d)
  have hU : ∀ i j, adjOf R' i j → i ∈ U ∧ j ∈ U := by
    intro i j hadj
    rcases hadj with h | h <;>
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [U]
  calc minDirSubsetCover R
      ≤ minDirSubsetCover R' := minDirSubsetCover_anti hsub
    _ = indepSetCount R' := minDirSubsetCover_eq_indepSetCount_of_acyclic hloop' hacyc
    _ = (indepSetsOn R' U).card * 2 ^ (d - U.card) := indepSetCount_eq_mul_pow R' U hU
    _ ≤ 4 * 2 ^ (d - 3) := by
        rw [hUcard]
        gcongr
        exact indepSetsOn_K3_le hxy' hyz' (adjOf_symm hxz')
    _ = 2 ^ (d - 1) := by
        have hpow : d - 1 = 2 + (d - 3) := by omega
        rw [hpow, pow_add]
        norm_num

private lemma minDirSubsetCover_eq_table1Count {d : ℕ} {R : Fin d → Fin d → Prop}
    (hloop : ∀ i, ¬ R i i) (fam : Table1Family) (hm : MatchesTable1 R fam) :
    minDirSubsetCover R = table1Count d fam := by
  cases fam with
  | none =>
    simp only [MatchesTable1, table1Count] at hm ⊢
    have hacyc : HasAcyclicOrientation R :=
      hasAcyclicOrientation_of_rank (fun _ => 0)
        (fun i j hadj => by rcases hadj with h | h <;> exact absurd h (hm _ _))
        (fun i j hadj _ => by rcases hadj with h | h <;> exact absurd h (hm _ _))
    rw [minDirSubsetCover_eq_indepSetCount_of_acyclic hloop hacyc]
    have hU : ∀ i j, adjOf R i j → i ∈ (∅ : Finset (Fin d)) ∧ j ∈ (∅ : Finset (Fin d)) :=
      fun i j hadj => by rcases hadj with h | h <;> exact absurd h (hm _ _)
    rw [indepSetCount_eq_mul_pow R ∅ hU]
    have h0 : (indepSetsOn R ∅).card = 1 := by
      have : indepSetsOn R ∅ = {∅} := by
        ext S
        simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        simp
      rw [this, Finset.card_singleton]
    rw [h0, Finset.card_empty, Nat.sub_zero, one_mul]
  | star s =>
    rcases hm with ⟨hs1, u, L, huL, hLcard, hadj_iff⟩
    simp only [table1Count]
    let rank : Fin d → ℕ := fun x =>
      if x = u then 1 else if R x u then 0 else 2
    have hacyc : HasAcyclicOrientation R := by
      refine hasAcyclicOrientation_of_rank rank ?_ ?_
      · intro i j hadj
        rcases (hadj_iff i j).mp hadj with ⟨hi, hjL⟩ | ⟨hj, hiL⟩
        · rw [hi]
          have hju : j ≠ u := fun h => huL (h ▸ hjL)
          dsimp [rank]
          simp only [if_pos rfl, if_neg hju]
          by_cases hjuR : R j u
          · simp only [if_pos hjuR]; norm_num
          · simp only [if_neg hjuR]; norm_num
        · rw [hj]
          have hiu : i ≠ u := fun h => huL (h ▸ hiL)
          dsimp [rank]
          simp only [if_neg hiu, if_pos rfl]
          by_cases hiuR : R i u
          · simp only [if_pos hiuR]; norm_num
          · simp only [if_neg hiuR]; norm_num
      · intro i j hadj hlt
        rcases (hadj_iff i j).mp hadj with ⟨hi, hjL⟩ | ⟨hj, hiL⟩
        · rw [hi] at hadj hlt ⊢
          have hju : j ≠ u := fun h => huL (h ▸ hjL)
          dsimp [rank] at hlt
          simp only [if_pos rfl, if_neg hju] at hlt
          by_cases hjuR : R j u
          · simp [hjuR] at hlt
          · exact hadj.resolve_right hjuR
        · rw [hj] at hlt ⊢
          have hiu : i ≠ u := fun h => huL (h ▸ hiL)
          dsimp [rank] at hlt
          simp only [if_neg hiu, if_pos rfl] at hlt
          by_cases hiuR : R i u
          · exact hiuR
          · simp [hiuR] at hlt
    rw [minDirSubsetCover_eq_indepSetCount_of_acyclic hloop hacyc]
    let U : Finset (Fin d) := insert u L
    have hUcard : U.card = s + 1 := by
      rw [Finset.card_insert_of_notMem huL, hLcard]
    have hs_le : s + 1 ≤ d :=
      hUcard ▸ (Finset.card_le_univ U).trans_eq (Fintype.card_fin d)
    have hU : ∀ i j, adjOf R i j → i ∈ U ∧ j ∈ U := by
      intro i j hadj
      rcases (hadj_iff i j).mp hadj with ⟨hi, hjL⟩ | ⟨hj, hiL⟩
      · rw [hi]; exact ⟨Finset.mem_insert_self u L, Finset.mem_insert_of_mem hjL⟩
      · rw [hj]; exact ⟨Finset.mem_insert_of_mem hiL, Finset.mem_insert_self u L⟩
    rw [indepSetCount_eq_mul_pow R U hU, hUcard]
    have hindU : indepSetsOn R U = insert {u} L.powerset := by
      ext S
      simp only [indepSetsOn, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert]
      constructor
      · rintro ⟨hSU, hSind⟩
        by_cases huS : u ∈ S
        · left; ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ huS⟩
          rcases Finset.mem_insert.mp (hSU hx) with rfl | hxL
          · rfl
          · exact absurd ((hadj_iff u x).mpr (Or.inl ⟨rfl, hxL⟩)) (hSind u huS x hx)
        · right; intro x hx
          rcases Finset.mem_insert.mp (hSU hx) with rfl | hxL
          · exact absurd hx huS
          · exact hxL
      · rintro (rfl | hSL)
        · refine ⟨by simp [U], fun i hi j hj => ?_⟩
          rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
          exact adjOf_irrefl hloop u
        · refine ⟨hSL.trans (Finset.subset_insert u L), fun i hi j hj hadj => ?_⟩
          rcases (hadj_iff i j).mp hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact huL (hSL hi)
          · exact huL (hSL hj)
    have hu_not_pow : ({u} : Finset (Fin d)) ∉ L.powerset := by
      simp [Finset.mem_powerset, huL]
    rw [hindU, Finset.card_insert_of_notMem hu_not_pow, Finset.card_powerset, hLcard]
    rw [add_mul, one_mul, ← pow_add]
    have hexp : s + (d - (s + 1)) = d - 1 := by omega
    rw [hexp, add_comm]
  | dirCycle3 =>
    rcases hm with ⟨a, b, c, hab, hbc, hca, hR⟩
    simp only [table1Count]
    let U : Finset (Fin d) := {a, b, c}
    have hUcard : U.card = 3 := by simp [U, hab, hca.symm, hbc]
    refine le_antisymm ?_ ?_
    · let F_U : Finset (Finset (Fin d)) := {∅, {a}, {b}, {c}, {a, b, c}}
      have hFUcard : F_U.card ≤ 5 := by
        calc F_U.card
            ≤ ({{a}, {b}, {c}, {a, b, c}} : Finset (Finset (Fin d))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ({{b}, {c}, {a, b, c}} : Finset (Finset (Fin d))).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({{c}, {a, b, c}} : Finset (Finset (Fin d))).card + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({{a, b, c}} : Finset (Finset (Fin d))).card + 1 + 1 + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ = 5 := by simp
      have hFUcov : ∀ S ⊆ U, ∃ T ∈ F_U, dirSubsetCovers R T S := by
        intro S hSU
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
        · have hSeq : S = {a, b, c} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hx => ?_, ?_⟩
            · have := hSU hx; simpa [U] using this
            · rintro (rfl | rfl | rfl) <;> assumption
          exact ⟨{a, b, c}, by simp [F_U], hSeq ▸ dirSubsetCovers_self R {a, b, c}⟩
        · refine ⟨{b}, by simp [F_U], Finset.singleton_subset_iff.mpr hb, fun i hi => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
          have hiU := hSU hi.1
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
          rcases hiU with rfl | rfl | rfl
          · exact ⟨b, Finset.mem_singleton_self b, (hR _ b).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact absurd rfl hi.2
          · exact absurd hi.1 hc
        · refine ⟨{a}, by simp [F_U], Finset.singleton_subset_iff.mpr ha, fun i hi => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
          have hiU := hSU hi.1
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
          rcases hiU with rfl | rfl | rfl
          · exact absurd rfl hi.2
          · exact absurd hi.1 hb
          · exact ⟨a, Finset.mem_singleton_self a, (hR _ a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        · have hSeq : S = {a} := by
            ext x; simp only [Finset.mem_singleton]
            refine ⟨fun hx => ?_, fun hx => hx ▸ ha⟩
            have hiU := hSU hx
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
            rcases hiU with rfl | rfl | rfl
            · rfl
            · exact absurd hx hb
            · exact absurd hx hc
          exact ⟨{a}, by simp [F_U], hSeq ▸ dirSubsetCovers_self R {a}⟩
        · refine ⟨{c}, by simp [F_U], Finset.singleton_subset_iff.mpr hc, fun i hi => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
          have hiU := hSU hi.1
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
          rcases hiU with rfl | rfl | rfl
          · exact absurd hi.1 ha
          · exact ⟨c, Finset.mem_singleton_self c, (hR _ c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · exact absurd rfl hi.2
        · have hSeq : S = {b} := by
            ext x; simp only [Finset.mem_singleton]
            refine ⟨fun hx => ?_, fun hx => hx ▸ hb⟩
            have hiU := hSU hx
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
            rcases hiU with rfl | rfl | rfl
            · exact absurd hx ha
            · rfl
            · exact absurd hx hc
          exact ⟨{b}, by simp [F_U], hSeq ▸ dirSubsetCovers_self R {b}⟩
        · have hSeq : S = {c} := by
            ext x; simp only [Finset.mem_singleton]
            refine ⟨fun hx => ?_, fun hx => hx ▸ hc⟩
            have hiU := hSU hx
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
            rcases hiU with rfl | rfl | rfl
            · exact absurd hx ha
            · exact absurd hx hb
            · rfl
          exact ⟨{c}, by simp [F_U], hSeq ▸ dirSubsetCovers_self R {c}⟩
        · have hSeq : S = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx
            have hiU := hSU hx
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hiU
            rcases hiU with rfl | rfl | rfl
            · exact ha hx
            · exact hb hx
            · exact hc hx
          exact ⟨∅, by simp [F_U], hSeq ▸ dirSubsetCovers_self R ∅⟩
      let F := (F_U ×ˢ Uᶜ.powerset).image fun p => p.1 ∪ p.2
      have hFcov : ∀ S : Finset (Fin d), ∃ T ∈ F, dirSubsetCovers R T S := by
        intro S
        obtain ⟨T₁, hT₁F, hT₁sub, hT₁arr⟩ := hFUcov (S ∩ U) Finset.inter_subset_right
        refine ⟨T₁ ∪ (S ∩ Uᶜ), Finset.mem_image.mpr ⟨(T₁, S ∩ Uᶜ),
          Finset.mem_product.mpr ⟨hT₁F, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, rfl⟩,
          ?_, ?_⟩
        · exact Finset.union_subset (hT₁sub.trans Finset.inter_subset_left) Finset.inter_subset_left
        · intro i hi
          rw [Finset.mem_sdiff] at hi
          have hiU : i ∈ U := by
            by_contra hniU
            exact hi.2 (Finset.mem_union_right T₁ (Finset.mem_inter.mpr ⟨hi.1, Finset.mem_compl.mpr hniU⟩))
          have hiT₁ : i ∉ T₁ := fun h => hi.2 (Finset.mem_union_left _ h)
          obtain ⟨j, hjT₁, hij⟩ := hT₁arr i (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hi.1, hiU⟩, hiT₁⟩)
          exact ⟨j, Finset.mem_union_left _ hjT₁, hij⟩
      calc minDirSubsetCover R
          ≤ F.card := minDirSubsetCover_le_of_cover hFcov
        _ ≤ (F_U ×ˢ Uᶜ.powerset).card := Finset.card_image_le
        _ = F_U.card * 2 ^ (d - 3) := by
            rw [Finset.card_product, Finset.card_powerset, Finset.card_compl,
              Fintype.card_fin, hUcard]
        _ ≤ 5 * 2 ^ (d - 3) := by gcongr
    · refine le_minDirSubsetCover fun F hFcov => ?_
      have hfiber : ∀ B ∈ Uᶜ.powerset, 5 ≤ (F.filter fun T => T ∩ Uᶜ = B).card := by
        intro B hB
        have hBUc : B ⊆ Uᶜ := Finset.mem_powerset.mp hB
        have haB : a ∉ B := fun h => (Finset.mem_compl.mp (hBUc h)) (by simp [U])
        have hbB : b ∉ B := fun h => (Finset.mem_compl.mp (hBUc h)) (by simp [U])
        have hcB : c ∉ B := fun h => (Finset.mem_compl.mp (hBUc h)) (by simp [U])
        have hmem_ind : ∀ S : Finset (Fin d), (∀ i ∈ S, ∀ j ∈ S, ¬ adjOf R i j) → S ∈ F := by
          intro S hSind
          obtain ⟨T, hTF, hTS⟩ := hFcov S
          rwa [← eq_of_dirSubsetCovers_indep hSind hTS]
        have hno_edge_out : ∀ i, i ∉ U → ∀ j, ¬ R i j := by
          intro i hi j hij
          rw [hR] at hij
          rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hi (by simp [U])
        have hno_edge_in : ∀ i j, j ∉ U → ¬ R i j := by
          intro i j hj hij
          rw [hR] at hij
          rcases hij with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hj (by simp [U])
        have hBind : ∀ i ∈ B, ∀ j ∈ B, ¬ adjOf R i j := fun i hi j _ hadj => by
          have hiU : i ∉ U := Finset.mem_compl.mp (hBUc hi)
          rcases hadj with h | h
          · exact hno_edge_out i hiU j h
          · exact hno_edge_in j i hiU h
        have hsing_ind : ∀ x ∈ U, ∀ i ∈ insert x B, ∀ j ∈ insert x B, ¬ adjOf R i j := by
          intro x _ i hi j hj hadj
          rcases Finset.mem_insert.mp hi with rfl | hiB <;>
          rcases Finset.mem_insert.mp hj with rfl | hjB
          · exact adjOf_irrefl hloop _ hadj
          · have hjU : j ∉ U := Finset.mem_compl.mp (hBUc hjB)
            rcases hadj with h | h
            · exact hno_edge_in _ j hjU h
            · exact hno_edge_out j hjU _ h
          · have hiU : i ∉ U := Finset.mem_compl.mp (hBUc hiB)
            rcases hadj with h | h
            · exact hno_edge_out i hiU _ h
            · exact hno_edge_in _ i hiU h
          · exact hBind i hiB j hjB hadj
        have hB_F : B ∈ F := hmem_ind B hBind
        have haB_F : insert a B ∈ F := hmem_ind _ (hsing_ind a (by simp [U]))
        have hbB_F : insert b B ∈ F := hmem_ind _ (hsing_ind b (by simp [U]))
        have hcB_F : insert c B ∈ F := hmem_ind _ (hsing_ind c (by simp [U]))
        have hB_inter : B ∩ Uᶜ = B := Finset.inter_eq_left.mpr hBUc
        have hsing_inter : ∀ x ∈ U, insert x B ∩ Uᶜ = B := by
          intro x hxU
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]
          constructor
          · rintro ⟨rfl | hyB, hynU⟩
            · exact absurd hxU hynU
            · exact hyB
          · intro hyB
            exact ⟨Or.inr hyB, Finset.mem_compl.mp (hBUc hyB)⟩
        obtain ⟨T, hTF, hTsub, hTarr⟩ := hFcov (U ∪ B)
        have hBT : B ⊆ T := by
          intro x hxB
          by_contra hxT
          obtain ⟨j, _, hxj⟩ := hTarr x (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right U hxB, hxT⟩)
          exact hno_edge_out x (Finset.mem_compl.mp (hBUc hxB)) j hxj
        have hT_inter : T ∩ Uᶜ = B := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_compl]
          constructor
          · rintro ⟨hxT, hxnU⟩
            rcases Finset.mem_union.mp (hTsub hxT) with hxU | hxB
            · exact absurd hxU hxnU
            · exact hxB
          · intro hxB
            exact ⟨hBT hxB, Finset.mem_compl.mp (hBUc hxB)⟩
        have hT_ne_B : T ≠ B := by
          intro h
          rw [h] at hTarr
          obtain ⟨j, hjB, haj⟩ := hTarr a (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B (by simp [U]), haB⟩)
          exact hno_edge_in a j (Finset.mem_compl.mp (hBUc hjB)) haj
        have hT_ne_aB : T ≠ insert a B := by
          intro h
          subst h
          have hb_n : b ∉ insert a B := by simp [hab.symm, hbB]
          obtain ⟨j, hj, hbj⟩ := hTarr b (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B (by simp [U]), hb_n⟩)
          rcases Finset.mem_insert.mp hj with rfl | hjB
          · rw [hR] at hbj
            rcases hbj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hab h1.symm
            · exact hca h2.symm
            · exact hbc h1
          · exact hno_edge_in b j (Finset.mem_compl.mp (hBUc hjB)) hbj
        have hT_ne_bB : T ≠ insert b B := by
          intro h
          subst h
          have hc_n : c ∉ insert b B := by simp [hbc.symm, hcB]
          obtain ⟨j, hj, hcj⟩ := hTarr c (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B (by simp [U]), hc_n⟩)
          rcases Finset.mem_insert.mp hj with rfl | hjB
          · rw [hR] at hcj
            rcases hcj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hca h1
            · exact hbc h1.symm
            · exact hab h2.symm
          · exact hno_edge_in c j (Finset.mem_compl.mp (hBUc hjB)) hcj
        have hT_ne_cB : T ≠ insert c B := by
          intro h
          subst h
          have ha_n : a ∉ insert c B := by simp [hca.symm, haB]
          obtain ⟨j, hj, haj⟩ := hTarr a (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B (by simp [U]), ha_n⟩)
          rcases Finset.mem_insert.mp hj with rfl | hjB
          · rw [hR] at haj
            rcases haj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hbc h2.symm
            · exact hab h1
            · exact hca h1.symm
          · exact hno_edge_in a j (Finset.mem_compl.mp (hBUc hjB)) haj
        have hne1 : B ≠ insert a B := fun h => haB (h ▸ Finset.mem_insert_self a B)
        have hne2 : B ≠ insert b B := fun h => hbB (h ▸ Finset.mem_insert_self b B)
        have hne3 : B ≠ insert c B := fun h => hcB (h ▸ Finset.mem_insert_self c B)
        have hne4 : insert a B ≠ insert b B := fun h => by
          have : a ∈ insert b B := h ▸ Finset.mem_insert_self a B
          rcases Finset.mem_insert.mp this with h1 | h1
          · exact hab h1
          · exact haB h1
        have hne5 : insert a B ≠ insert c B := fun h => by
          have : a ∈ insert c B := h ▸ Finset.mem_insert_self a B
          rcases Finset.mem_insert.mp this with h1 | h1
          · exact hca h1.symm
          · exact haB h1
        have hne6 : insert b B ≠ insert c B := fun h => by
          have : b ∈ insert c B := h ▸ Finset.mem_insert_self b B
          rcases Finset.mem_insert.mp this with h1 | h1
          · exact hbc h1
          · exact hbB h1
        let S5 : Finset (Finset (Fin d)) := {B, insert a B, insert b B, insert c B, T}
        have hS5_card : S5.card = 5 := by
          simp [S5, hne1, hne2, hne3, hne4, hne5, hne6,
            hT_ne_B.symm, hT_ne_aB.symm, hT_ne_bB.symm, hT_ne_cB.symm]
        rw [← hS5_card]
        refine Finset.card_le_card fun X hX => ?_
        simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hX
        rw [Finset.mem_filter]
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hB_F, hB_inter⟩
        · exact ⟨haB_F, hsing_inter a (by simp [U])⟩
        · exact ⟨hbB_F, hsing_inter b (by simp [U])⟩
        · exact ⟨hcB_F, hsing_inter c (by simp [U])⟩
        · exact ⟨hTF, hT_inter⟩
      calc 5 * 2 ^ (d - 3)
          = ∑ _B ∈ Uᶜ.powerset, 5 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset, Finset.card_compl,
                Fintype.card_fin, hUcard, mul_comm]
        _ ≤ ∑ B ∈ Uᶜ.powerset, (F.filter fun T => T ∩ Uᶜ = B).card := Finset.sum_le_sum hfiber
        _ = (Uᶜ.powerset.biUnion fun B => F.filter fun T => T ∩ Uᶜ = B).card := by
              rw [Finset.card_biUnion]
              intro B₁ _ B₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro T h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ F.card := Finset.card_le_card fun T hT => by
              rcases Finset.mem_biUnion.mp hT with ⟨_, _, hTF⟩
              exact (Finset.mem_filter.mp hTF).1
  | twoDisjointEdges =>
    rcases hm with ⟨a, b, u, v, hab, hau, hav, hbu, hbv, huv, hadj_iff⟩
    simp only [table1Count]
    let rank : Fin d → ℕ := fun x =>
      if x = a then (if R a b then 0 else 1)
      else if x = b then (if R a b then 1 else 0)
      else if x = u then (if R u v then 0 else 1)
      else if x = v then (if R u v then 1 else 0)
      else 0
    have hra : rank a = if R a b then 0 else 1 := by simp [rank]
    have hrb : rank b = if R a b then 1 else 0 := by simp [rank, hab.symm]
    have hru : rank u = if R u v then 0 else 1 := by simp [rank, hau.symm, hbu.symm]
    have hrv : rank v = if R u v then 1 else 0 := by simp [rank, hav.symm, hbv.symm, huv.symm]
    have hacyc : HasAcyclicOrientation R := by
      refine hasAcyclicOrientation_of_rank rank ?_ ?_
      · intro i j hadj
        rcases (hadj_iff i j).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hra, hrb]; split_ifs <;> omega
        · rw [hrb, hra]; split_ifs <;> omega
        · rw [hru, hrv]; split_ifs <;> omega
        · rw [hrv, hru]; split_ifs <;> omega
      · intro i j hadj hlt
        rcases (hadj_iff i j).mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · rw [hi, hj] at hlt ⊢; rw [hra, hrb] at hlt
          by_cases h : R a b
          · exact h
          · simp [h] at hlt
        · rw [hi, hj] at hadj hlt ⊢; rw [hrb, hra] at hlt
          by_cases h : R a b
          · simp [h] at hlt
          · exact hadj.resolve_right h
        · rw [hi, hj] at hlt ⊢; rw [hru, hrv] at hlt
          by_cases h : R u v
          · exact h
          · simp [h] at hlt
        · rw [hi, hj] at hadj hlt ⊢; rw [hrv, hru] at hlt
          by_cases h : R u v
          · simp [h] at hlt
          · exact hadj.resolve_right h
    rw [minDirSubsetCover_eq_indepSetCount_of_acyclic hloop hacyc]
    let U : Finset (Fin d) := {a, b} ∪ {u, v}
    have hUeq : U = {a, b, u, v} := by
      ext x; simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    have hUcard : U.card = 4 := by rw [hUeq]; simp [hab, hau, hav, hbu, hbv, huv]
    have hU : ∀ i j, adjOf R i j → i ∈ U ∧ j ∈ U := by
      intro i j hadj
      rcases (hadj_iff i j).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [U]
    have hdisj : Disjoint ({a, b} : Finset (Fin d)) {u, v} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hau h
      · exact hav h
      · exact hbu h
      · exact hbv h
    have hcross : ∀ i ∈ ({a, b} : Finset (Fin d)), ∀ j ∈ ({u, v} : Finset (Fin d)), ¬ adjOf R i j := by
      intro i hi j hj hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rw [hadj_iff] at hadj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbu h2.symm
      · exact hab h1
      · exact hau h1
      · exact hav h1
      · exact hbv h2.symm
      · exact hab h1
      · exact hau h1
      · exact hav h1
      · exact hab h1.symm
      · exact hau h2.symm
      · exact hbu h1
      · exact hbv h1
      · exact hab h1.symm
      · exact hav h2.symm
      · exact hbu h1
      · exact hbv h1
    rw [indepSetCount_eq_mul_pow R U hU, hUcard,
      indepSetsOn_disjoint_union_eq R {a, b} {u, v} hdisj hcross,
      indepSetsOn_pair_eq hloop hab ((hadj_iff a b).mpr (Or.inl ⟨rfl, rfl⟩)),
      indepSetsOn_pair_eq hloop huv ((hadj_iff u v).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]

/-- Exact directed-graph subset-covering classification for Table 1 (Theorem 1.1):
for `d ≥ 2` and any loopless digraph `R` on `Fin d`,
`minDirSubsetCover R > 2^(d - 1)` if and only if `R` belongs to one of the four families
in Table 1, and in each such family `minDirSubsetCover R = table1Count d fam`. -/
theorem digraph_table1_classification {d : ℕ} (hd : 2 ≤ d)
    {R : Fin d → Fin d → Prop} (hloop : ∀ i, ¬ R i i) :
    (2 ^ (d - 1) < minDirSubsetCover R ↔ ∃ fam : Table1Family, MatchesTable1 R fam) ∧
    (∀ fam : Table1Family, MatchesTable1 R fam → minDirSubsetCover R = table1Count d fam) := by
  have hcount : ∀ fam : Table1Family, MatchesTable1 R fam → minDirSubsetCover R = table1Count d fam :=
    fun fam hm => minDirSubsetCover_eq_table1Count hloop fam hm
  refine ⟨⟨?_, ?_⟩, hcount⟩
  · intro hgt
    have hnotle : ¬ minDirSubsetCover R ≤ 2 ^ (d - 1) := not_le.mpr hgt
    by_cases hempty : ∀ i j, ¬ R i j
    · exact ⟨.none, hempty⟩
    · push_neg at hempty
      obtain ⟨a, b, habR⟩ := hempty
      have hab_adj : adjOf R a b := Or.inl habR
      have hab_ne : a ≠ b := adjOf_ne hloop hab_adj
      by_cases htri : ∃ x y z : Fin d, adjOf R x y ∧ adjOf R y z ∧ adjOf R z x
      · obtain ⟨x, y, z, hxy_adj, hyz_adj, hzx_adj⟩ := htri
        have hxy : x ≠ y := adjOf_ne hloop hxy_adj
        have hyz : y ≠ z := adjOf_ne hloop hyz_adj
        have hzx : z ≠ x := adjOf_ne hloop hzx_adj
        have hall_in : ∀ p q, adjOf R p q →
            (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z) := by
          intro p q hpq
          have hpq_ne : p ≠ q := adjOf_ne hloop hpq
          by_contra hnot
          have h1 : ¬ (p = x ∨ p = y ∨ p = z) ∨ ¬ (q = x ∨ q = y ∨ q = z) := by tauto
          -- Check whether either endpoint lies in {x, y, z}
          by_cases hp : p = x ∨ p = y ∨ p = z
          · have hq : ¬ (q = x ∨ q = y ∨ q = z) := by tauto
            push_neg at hq
            rcases hp with rfl | rfl | rfl
            · exact hnotle (no_P4 hloop hq.1 hq.2.1 hq.2.2 hxy hzx.symm hyz
                (adjOf_symm hpq) hxy_adj hyz_adj)
            · exact hnotle (no_P4 hloop hq.2.1 hq.1 hq.2.2 hxy.symm hyz hzx.symm
                (adjOf_symm hpq) (adjOf_symm hxy_adj) (adjOf_symm hzx_adj))
            · exact hnotle (no_P4 hloop hq.2.2 hq.1 hq.2.1 hzx hyz.symm hxy
                (adjOf_symm hpq) hzx_adj hxy_adj)
          · by_cases hq : q = x ∨ q = y ∨ q = z
            · push_neg at hp
              rcases hq with rfl | rfl | rfl
              · exact hnotle (no_P4 hloop hp.1 hp.2.1 hp.2.2 hxy hzx.symm hyz
                  hpq hxy_adj hyz_adj)
              · exact hnotle (no_P4 hloop hp.2.1 hp.1 hp.2.2 hxy.symm hyz hzx.symm
                  hpq (adjOf_symm hxy_adj) (adjOf_symm hzx_adj))
              · exact hnotle (no_P4 hloop hp.2.2 hp.1 hp.2.1 hzx hyz.symm hxy
                  hpq hzx_adj hxy_adj)
            · push_neg at hp hq
              exact hnotle (no_P3_plus_K2 hloop hxy hzx.symm hp.1.symm hq.1.symm
                hyz hp.2.1.symm hq.2.1.symm hp.2.2.symm hq.2.2.symm hpq_ne
                hxy_adj hyz_adj hpq)
        -- No vertex in {x, y, z} can receive arrows from both others
        have hno_sink_z : ¬ (R x z ∧ R y z) := fun ⟨h1, h2⟩ =>
          hnotle (no_sink_K3 hloop hxy hzx.symm hyz h1 h2 hxy_adj)
        have hno_sink_y : ¬ (R x y ∧ R z y) := fun ⟨h1, h2⟩ =>
          hnotle (no_sink_K3 hloop hzx.symm hxy hyz.symm h1 h2 (adjOf_symm hzx_adj))
        have hno_sink_x : ¬ (R y x ∧ R z x) := fun ⟨h1, h2⟩ =>
          hnotle (no_sink_K3 hloop hyz hxy.symm hzx h1 h2 hyz_adj)
        by_cases hRxy : R x y
        · have hnRzy : ¬ R z y := fun h => hno_sink_y ⟨hRxy, h⟩
          have hRyz : R y z := hyz_adj.resolve_right hnRzy
          have hnRxz : ¬ R x z := fun h => hno_sink_z ⟨h, hRyz⟩
          have hRzx : R z x := hzx_adj.resolve_right hnRxz
          have hnRyx : ¬ R y x := fun h => hno_sink_x ⟨h, hRzx⟩
          refine ⟨.dirCycle3, x, y, z, hxy, hyz, hzx, fun i j => ⟨fun hij => ?_, ?_⟩⟩
          · obtain ⟨hi, hj⟩ := hall_in i j (Or.inl hij)
            rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
            · exact absurd hij (hloop _)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hij hnRxz
            · exact absurd hij hnRyx
            · exact absurd hij (hloop _)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd hij hnRzy
            · exact absurd hij (hloop _)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
        · have hRyx : R y x := hxy_adj.resolve_left hRxy
          have hnRzx : ¬ R z x := fun h => hno_sink_x ⟨hRyx, h⟩
          have hRxz : R x z := hzx_adj.resolve_left hnRzx
          have hnRyz : ¬ R y z := fun h => hno_sink_z ⟨hRxz, h⟩
          have hRzy : R z y := hyz_adj.resolve_left hnRyz
          refine ⟨.dirCycle3, y, x, z, hxy.symm, hzx.symm, hyz.symm, fun i j => ⟨fun hij => ?_, ?_⟩⟩
          · obtain ⟨hi, hj⟩ := hall_in i j (Or.inl hij)
            rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
            · exact absurd hij (hloop _)
            · exact absurd hij hRxy
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd hij (hloop _)
            · exact absurd hij hnRyz
            · exact absurd hij hnRzx
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd hij (hloop _)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
      · push_neg at htri
        by_cases hdisj : ∃ u v : Fin d, adjOf R u v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b
        · obtain ⟨u, v, huv_adj, hua, hub, hva, hvb⟩ := hdisj
          have huv_ne : u ≠ v := adjOf_ne hloop huv_adj
          refine ⟨.twoDisjointEdges, a, b, u, v, hab_ne, hua.symm, hva.symm, hub.symm, hvb.symm,
            huv_ne, fun p q => ⟨fun hpq => ?_, ?_⟩⟩
          · have hpq_ne : p ≠ q := adjOf_ne hloop hpq
            by_cases hp : p = a ∨ p = b ∨ p = u ∨ p = v
            · by_cases hq : q = a ∨ q = b ∨ q = u ∨ q = v
              · rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
                · exact absurd hpq (adjOf_irrefl hloop _)
                · exact Or.inl ⟨rfl, rfl⟩
                · exact absurd (no_P4 hloop hab_ne.symm hub.symm hvb.symm hua.symm hva.symm huv_ne
                    (adjOf_symm hab_adj) hpq huv_adj) hnotle
                · exact absurd (no_P4 hloop hab_ne.symm hvb.symm hub.symm hva.symm hua.symm huv_ne.symm
                    (adjOf_symm hab_adj) hpq (adjOf_symm huv_adj)) hnotle
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact absurd hpq (adjOf_irrefl hloop _)
                · exact absurd (no_P4 hloop hab_ne hua.symm hva.symm hub.symm hvb.symm huv_ne
                    hab_adj hpq huv_adj) hnotle
                · exact absurd (no_P4 hloop hab_ne hva.symm hua.symm hvb.symm hub.symm huv_ne.symm
                    hab_adj hpq (adjOf_symm huv_adj)) hnotle
                · exact absurd (no_P4 hloop hab_ne.symm hub.symm hvb.symm hua.symm hva.symm huv_ne
                    (adjOf_symm hab_adj) (adjOf_symm hpq) huv_adj) hnotle
                · exact absurd (no_P4 hloop hab_ne hua.symm hva.symm hub.symm hvb.symm huv_ne
                    hab_adj (adjOf_symm hpq) huv_adj) hnotle
                · exact absurd hpq (adjOf_irrefl hloop _)
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact absurd (no_P4 hloop hab_ne.symm hvb.symm hub.symm hva.symm hua.symm huv_ne.symm
                    (adjOf_symm hab_adj) (adjOf_symm hpq) (adjOf_symm huv_adj)) hnotle
                · exact absurd (no_P4 hloop hab_ne hva.symm hua.symm hvb.symm hub.symm huv_ne.symm
                    hab_adj (adjOf_symm hpq) (adjOf_symm huv_adj)) hnotle
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                · exact absurd hpq (adjOf_irrefl hloop _)
              · push_neg at hq
                rcases hp with rfl | rfl | rfl | rfl
                · exact absurd (no_P3_plus_K2 hloop hab_ne.symm hq.2.1.symm hub.symm hvb.symm
                    hq.1.symm hua.symm hva.symm hq.2.2.1 hq.2.2.2 huv_ne
                    (adjOf_symm hab_adj) hpq huv_adj) hnotle
                · exact absurd (no_P3_plus_K2 hloop hab_ne hq.1.symm hua.symm hva.symm
                    hq.2.1.symm hub.symm hvb.symm hq.2.2.1 hq.2.2.2 huv_ne
                    hab_adj hpq huv_adj) hnotle
                · exact absurd (no_P3_plus_K2 hloop huv_ne.symm hq.2.2.2.symm hva hvb
                    hq.2.2.1.symm hua hub hq.1 hq.2.1 hab_ne
                    (adjOf_symm huv_adj) hpq hab_adj) hnotle
                · exact absurd (no_P3_plus_K2 hloop huv_ne hq.2.2.1.symm hua hub
                    hq.2.2.2.symm hva hvb hq.1 hq.2.1 hab_ne
                    huv_adj hpq hab_adj) hnotle
            · push_neg at hp
              by_cases hq : q = a ∨ q = b ∨ q = u ∨ q = v
              · rcases hq with rfl | rfl | rfl | rfl
                · exact absurd (no_P3_plus_K2 hloop hab_ne.symm hp.2.1.symm hub.symm hvb.symm
                    hp.1.symm hua.symm hva.symm hp.2.2.1 hp.2.2.2 huv_ne
                    (adjOf_symm hab_adj) (adjOf_symm hpq) huv_adj) hnotle
                · exact absurd (no_P3_plus_K2 hloop hab_ne hp.1.symm hua.symm hva.symm
                    hp.2.1.symm hub.symm hvb.symm hp.2.2.1 hp.2.2.2 huv_ne
                    hab_adj (adjOf_symm hpq) huv_adj) hnotle
                · exact absurd (no_P3_plus_K2 hloop huv_ne.symm hp.2.2.2.symm hva hvb
                    hp.2.2.1.symm hua hub hp.1 hp.2.1 hab_ne
                    (adjOf_symm huv_adj) (adjOf_symm hpq) hab_adj) hnotle
                · exact absurd (no_P3_plus_K2 hloop huv_ne hp.2.2.1.symm hua hub
                    hp.2.2.2.symm hva hvb hp.1 hp.2.1 hab_ne
                    huv_adj (adjOf_symm hpq) hab_adj) hnotle
              · push_neg at hq
                exact absurd (no_3K2 hloop hab_ne hua.symm hva.symm hp.1.symm hq.1.symm
                  hub.symm hvb.symm hp.2.1.symm hq.2.1.symm huv_ne hp.2.2.1.symm hq.2.2.1.symm
                  hp.2.2.2.symm hq.2.2.2.symm hpq_ne hab_adj huv_adj hpq) hnotle
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hab_adj
            · exact adjOf_symm hab_adj
            · exact huv_adj
            · exact adjOf_symm huv_adj
        · push_neg at hdisj
          -- Every edge meets {a, b}
          have hnot_both : ¬ ((∃ x, adjOf R a x ∧ x ≠ b) ∧ (∃ y, adjOf R b y ∧ y ≠ a)) := by
            rintro ⟨⟨x, hax, hxb⟩, ⟨y, hby, hya⟩⟩
            have hxa : x ≠ a := (adjOf_ne hloop hax).symm
            have hyb : y ≠ b := (adjOf_ne hloop hby).symm
            have hxy : x ≠ y := fun h => htri a b x hab_adj (by rw [h]; exact hby) (adjOf_symm hax)
            exact hnotle (no_P4 hloop hxa hxb hxy hab_ne hya.symm hyb.symm
              (adjOf_symm hax) hab_adj hby)
          by_cases hb_other : ∃ y, adjOf R b y ∧ y ≠ a
          · have ha_none : ∀ x, adjOf R a x → x = b := by
              intro x hax
              by_contra hxb
              exact hnot_both ⟨⟨x, hax, hxb⟩, hb_other⟩
            let L : Finset (Fin d) := Finset.univ.filter fun x => adjOf R b x
            have hbL : b ∉ L := by simp [L, adjOf_irrefl hloop b]
            have haL : a ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ a, adjOf_symm hab_adj⟩
            refine ⟨.star L.card, Finset.card_pos.mpr ⟨a, haL⟩, b, L, hbL, rfl, fun i j => ?_⟩
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hij
              by_cases hib : i = b
              · exact Or.inl ⟨hib, hib ▸ hij⟩
              · by_cases hjb : j = b
                · exact Or.inr ⟨hjb, adjOf_symm (hjb ▸ hij)⟩
                · by_cases hia : i = a
                  · exact absurd (ha_none j (hia ▸ hij)) hjb
                  · by_cases hja : j = a
                    · exact absurd (ha_none i (adjOf_symm (hja ▸ hij))) hib
                    · exact absurd (hdisj i j hij hia hib hja) hjb
            · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact h
              · exact adjOf_symm h
          · push_neg at hb_other
            let L : Finset (Fin d) := Finset.univ.filter fun x => adjOf R a x
            have haL : a ∉ L := by simp [L, adjOf_irrefl hloop a]
            have hbL : b ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab_adj⟩
            refine ⟨.star L.card, Finset.card_pos.mpr ⟨b, hbL⟩, a, L, haL, rfl, fun i j => ?_⟩
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hij
              by_cases hia : i = a
              · exact Or.inl ⟨hia, hia ▸ hij⟩
              · by_cases hja : j = a
                · exact Or.inr ⟨hja, adjOf_symm (hja ▸ hij)⟩
                · by_cases hib : i = b
                  · exact absurd (hb_other j (hib ▸ hij)) hja
                  · by_cases hjb : j = b
                    · exact absurd (hb_other i (adjOf_symm (hjb ▸ hij))) hia
                    · exact absurd (hdisj i j hij hia hib hja) hjb
            · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact h
              · exact adjOf_symm h
  · rintro ⟨fam, hm⟩
    rw [hcount fam hm]
    cases fam with
    | none =>
      simp only [table1Count]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    | star s =>
      simp only [table1Count]
      have hpos : 0 < 2 ^ (d - (s + 1)) := Nat.pos_of_ne_zero (by positivity)
      omega
    | dirCycle3 =>
      rcases hm with ⟨a, b, c, hab, hbc, hca, _⟩
      have hcard : ({a, b, c} : Finset (Fin d)).card = 3 := by simp [hab, hca.symm, hbc]
      have hd3 : 3 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
      simp only [table1Count]
      have hpow : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
        have h : d - 1 = 2 + (d - 3) := by omega
        rw [h, pow_add]; norm_num
      rw [hpow]
      have hpos : 0 < 2 ^ (d - 3) := Nat.pos_of_ne_zero (by positivity)
      omega
    | twoDisjointEdges =>
      rcases hm with ⟨a, b, u, v, hab, hau, hav, hbu, hbv, huv, _⟩
      have hcard : ({a, b, u, v} : Finset (Fin d)).card = 4 := by
        simp [hab, hau, hav, hbu, hbv, huv]
      have hd4 : 4 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
      simp only [table1Count]
      have hpow : 2 ^ (d - 1) = 8 * 2 ^ (d - 4) := by
        have h : d - 1 = 3 + (d - 4) := by omega
        rw [h, pow_add]; norm_num
      rw [hpow]
      have hpos : 0 < 2 ^ (d - 4) := Nat.pos_of_ne_zero (by positivity)
      omega

/-- Sharp next values in Table 1:
- Apart from no-edge graphs (`2^d`), the largest value is `3 * 2^(d - 2)`, attained iff `R`
  is a single edge (`star 1`).
- For `d ≥ 3`, apart from `none` and `star 1`, the largest value is `5 * 2^(d - 3)`, attained
  by `star 2` and `dirCycle3`. -/
theorem digraph_table1_sharp_values {d : ℕ} (hd : 2 ≤ d)
    {R : Fin d → Fin d → Prop} (hloop : ∀ i, ¬ R i i) :
    (¬ MatchesTable1 R .none → minDirSubsetCover R ≤ 3 * 2 ^ (d - 2)) ∧
    (minDirSubsetCover R = 3 * 2 ^ (d - 2) ↔ MatchesTable1 R (.star 1)) ∧
    (3 ≤ d → ¬ MatchesTable1 R .none → ¬ MatchesTable1 R (.star 1) →
      minDirSubsetCover R ≤ 5 * 2 ^ (d - 3)) := by
  obtain ⟨hiff, hcount⟩ := digraph_table1_classification hd hloop
  have h2_d1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    have h : d - 1 = 1 + (d - 2) := by omega
    rw [h, pow_add]; norm_num
  have h2_d : 2 ^ d = 4 * 2 ^ (d - 2) := by
    have h : d = 2 + (d - 2) := by omega
    rw [h, pow_add]; norm_num
  have hpos2 : 0 < 2 ^ (d - 2) := Nat.pos_of_ne_zero (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro hnotnone
    by_cases hle : minDirSubsetCover R ≤ 2 ^ (d - 1)
    · omega
    · obtain ⟨fam, hm⟩ := hiff.mp (lt_of_not_ge hle)
      rw [hcount fam hm]
      cases fam with
      | none => exact absurd hm hnotnone
      | star s =>
        rcases hm with ⟨hs1, _⟩
        simp only [table1Count]
        have hpow : 2 ^ (d - (s + 1)) ≤ 2 ^ (d - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      | dirCycle3 =>
        rcases hm with ⟨a, b, c, hab, hbc, hca, _⟩
        have hcard : ({a, b, c} : Finset (Fin d)).card = 3 := by simp [hab, hca.symm, hbc]
        have hd3 : 3 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
        simp only [table1Count]
        have h23 : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
          have h : d - 2 = 1 + (d - 3) := by omega
          rw [h, pow_add]; norm_num
        omega
      | twoDisjointEdges =>
        rcases hm with ⟨a, b, u, v, hab, hau, hav, hbu, hbv, huv, _⟩
        have hcard : ({a, b, u, v} : Finset (Fin d)).card = 4 := by
          simp [hab, hau, hav, hbu, hbv, huv]
        have hd4 : 4 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
        simp only [table1Count]
        have h24 : 2 ^ (d - 2) = 4 * 2 ^ (d - 4) := by
          have h : d - 2 = 2 + (d - 4) := by omega
          rw [h, pow_add]; norm_num
        omega
  · constructor
    · intro heq
      have hgt : 2 ^ (d - 1) < minDirSubsetCover R := by omega
      obtain ⟨fam, hm⟩ := hiff.mp hgt
      rw [hcount fam hm] at heq
      cases fam with
      | none =>
        simp only [table1Count] at heq
        omega
      | star s =>
        rcases hm with ⟨hs1, u, L, huL, hLcard, hadj_iff⟩
        simp only [table1Count] at heq
        have hUcard : (insert u L).card = s + 1 := by
          rw [Finset.card_insert_of_notMem huL, hLcard]
        have hs_le : s + 1 ≤ d :=
          hUcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
        have hpow_eq : 2 ^ (d - (s + 1)) = 2 ^ (d - 2) := by omega
        have hexp_eq : d - (s + 1) = d - 2 := Nat.pow_right_injective (by norm_num) hpow_eq
        have hs_eq : s = 1 := by omega
        subst hs_eq
        exact ⟨le_rfl, u, L, huL, hLcard, hadj_iff⟩
      | dirCycle3 =>
        rcases hm with ⟨a, b, c, hab, hbc, hca, _⟩
        have hcard : ({a, b, c} : Finset (Fin d)).card = 3 := by simp [hab, hca.symm, hbc]
        have hd3 : 3 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
        simp only [table1Count] at heq
        have h23 : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
          have h : d - 2 = 1 + (d - 3) := by omega
          rw [h, pow_add]; norm_num
        have hpos3 : 0 < 2 ^ (d - 3) := Nat.pos_of_ne_zero (by positivity)
        omega
      | twoDisjointEdges =>
        rcases hm with ⟨a, b, u, v, hab, hau, hav, hbu, hbv, huv, _⟩
        have hcard : ({a, b, u, v} : Finset (Fin d)).card = 4 := by
          simp [hab, hau, hav, hbu, hbv, huv]
        have hd4 : 4 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
        simp only [table1Count] at heq
        have h24 : 2 ^ (d - 2) = 4 * 2 ^ (d - 4) := by
          have h : d - 2 = 2 + (d - 4) := by omega
          rw [h, pow_add]; norm_num
        have hpos4 : 0 < 2 ^ (d - 4) := Nat.pos_of_ne_zero (by positivity)
        omega
    · intro hm
      rw [hcount (.star 1) hm]
      simp only [table1Count, Nat.reduceAdd]
      omega
  · intro hd3 hnotnone hnotstar1
    have h13 : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
      have h : d - 1 = 2 + (d - 3) := by omega
      rw [h, pow_add]; norm_num
    by_cases hle : minDirSubsetCover R ≤ 2 ^ (d - 1)
    · omega
    · obtain ⟨fam, hm⟩ := hiff.mp (lt_of_not_ge hle)
      rw [hcount fam hm]
      cases fam with
      | none => exact absurd hm hnotnone
      | star s =>
        have hs_ne1 : s ≠ 1 := fun h => hnotstar1 (h ▸ hm)
        rcases hm with ⟨hs1, _⟩
        have hs2 : 2 ≤ s := by omega
        simp only [table1Count]
        have hpow : 2 ^ (d - (s + 1)) ≤ 2 ^ (d - 3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      | dirCycle3 =>
        simp only [table1Count]; exact le_rfl
      | twoDisjointEdges =>
        rcases hm with ⟨a, b, u, v, hab, hau, hav, hbu, hbv, huv, _⟩
        have hcard : ({a, b, u, v} : Finset (Fin d)).card = 4 := by
          simp [hab, hau, hav, hbu, hbv, huv]
        have hd4 : 4 ≤ d := hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
        simp only [table1Count]
        have h34 : 2 ^ (d - 3) = 2 * 2 ^ (d - 4) := by
          have h : d - 3 = 1 + (d - 4) := by omega
          rw [h, pow_add]; norm_num
        omega

/-! ### Helper lemmas for combinatorial cube realization -/

private def upperLin {d : ℕ} (c : Fin d → Fin d → ℝ) (i : Fin d) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i + ∑ j ∈ Finset.univ.erase i, c i j * x j
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

private def upperSlack {d : ℕ} (c : Fin d → Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  1 - upperLin c i x

private def mkAffine {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := L x + b
  linear := L
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    ring

private lemma affineMap_apply_eq {d : ℕ} (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    φ x = φ.linear x + φ 0 := by
  simpa [vadd_eq_add] using φ.map_vadd (0 : Fin d → ℝ) x

private lemma affineMap_convex_comb {d : ℕ} (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {a b : ℝ} (hab : a + b = 1) (x y : Fin d → ℝ) :
    φ (a • x + b • y) = a * φ x + b * φ y := by
  rw [affineMap_apply_eq, affineMap_apply_eq φ x, affineMap_apply_eq φ y,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc a * φ.linear x + b * φ.linear y + φ 0
      = a * φ.linear x + b * φ.linear y + (a + b) * φ 0 := by rw [hab, one_mul]
    _ = a * (φ.linear x + φ 0) + b * (φ.linear y + φ 0) := by ring

private lemma continuous_add_fun {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x + g x) := by
  have h := hf.add hg
  first
  | exact h
  | have heq : (fun x => f x + g x) = f + g := by
      funext x
      simp only [Pi.add_apply]
    rw [heq]
    exact h

private lemma continuous_mul_fun {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) := by
  have h := hf.mul hg
  first
  | exact h
  | have heq : (fun x => f x * g x) = f * g := by
      funext x
      simp only [Pi.mul_apply]
    rw [heq]
    exact h

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  revert hf
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ))
  | @insert a s ha ih =>
    intro hf
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact continuous_add_fun h1 h2

private lemma continuous_affineMap_fin {d : ℕ} (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Continuous φ := by
  have h : (φ : (Fin d → ℝ) → ℝ) = fun x =>
      (∑ j : Fin d, x j * φ.linear (Pi.single j 1)) + φ 0 := by
    ext x
    have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by
      ext k
      rw [Finset.sum_apply]
      simp [Pi.single_apply, mul_ite]
    rw [affineMap_apply_eq]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [h]
  have hsum : Continuous (fun x : Fin d → ℝ => ∑ j : Fin d, x j * φ.linear (Pi.single j 1)) :=
    continuous_finset_sum' Finset.univ (fun j (x : Fin d → ℝ) => x j * φ.linear (Pi.single j 1))
      fun j _ => continuous_mul_fun
        (continuous_apply j : Continuous fun x : Fin d → ℝ => x j) continuous_const
  exact continuous_add_fun hsum continuous_const

private def cornerOp {d : ℕ} (c : Fin d → Fin d → ℝ) (S : Finset (Fin d)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := if i ∈ S then upperLin c i x else x i
  map_add' x y := by
    ext i
    by_cases hi : i ∈ S
    · simp [hi, map_add]
    · simp [hi]
  map_smul' r x := by
    ext i
    by_cases hi : i ∈ S
    · simp [hi, map_smul]
    · simp [hi]

private lemma cornerOp_injective {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4)
    (S : Finset (Fin d)) :
    Function.Injective (cornerOp c S) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |x i|)
    Finset.univ_nonempty
  have hK : |x i₀| = 0 := by
    have h0 : cornerOp c S x i₀ = 0 := congrFun hx i₀
    by_cases hi₀ : i₀ ∈ S
    · simp only [cornerOp, LinearMap.coe_mk, AddHom.coe_mk, hi₀, ↓reduceIte, upperLin] at h0
      have hxe : x i₀ = - ∑ j ∈ Finset.univ.erase i₀, c i₀ j * x j := by linarith
      have hle : |x i₀| ≤ (1 / 4 : ℝ) * |x i₀| := by
        calc |x i₀|
            = |∑ j ∈ Finset.univ.erase i₀, c i₀ j * x j| := by rw [hxe, abs_neg]
          _ ≤ ∑ j ∈ Finset.univ.erase i₀, |c i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i₀, c i₀ j * |x j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hc_nonneg i₀ j)]
          _ ≤ ∑ j ∈ Finset.univ.erase i₀, c i₀ j * |x i₀| :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hi₀max j (Finset.mem_univ j)) (hc_nonneg i₀ j)
          _ = (∑ j ∈ Finset.univ.erase i₀, c i₀ j) * |x i₀| := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / 4 : ℝ) * |x i₀| :=
              mul_le_mul_of_nonneg_right (hc_row i₀) (abs_nonneg _)
      have hnn : 0 ≤ |x i₀| := abs_nonneg _
      linarith
    · simp only [cornerOp, LinearMap.coe_mk, AddHom.coe_mk, hi₀, ↓reduceIte] at h0
      simp [h0]
  ext i
  have hi : |x i| ≤ 0 := hK ▸ hi₀max i (Finset.mem_univ i)
  exact abs_nonpos_iff.mp hi

private lemma cornerOp_surjective {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4)
    (S : Finset (Fin d)) :
    Function.Surjective (cornerOp c S) :=
  LinearMap.injective_iff_surjective.mp (cornerOp_injective hd c hc_nonneg hc_row S)

private noncomputable def cubeVert {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4)
    (S : Finset (Fin d)) : Fin d → ℝ :=
  Classical.choose (cornerOp_surjective hd c hc_nonneg hc_row S (indicatorVec S))

private lemma cubeVert_spec {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4)
    (S : Finset (Fin d)) :
    cornerOp c S (cubeVert hd c hc_nonneg hc_row S) = indicatorVec S :=
  Classical.choose_spec (cornerOp_surjective hd c hc_nonneg hc_row S (indicatorVec S))

private lemma cubeVert_props {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4)
    (S : Finset (Fin d)) :
    cubeVert hd c hc_nonneg hc_row S ∈ cubeNormalBody c ∧
    (∀ i, i ∈ S → 2 / 3 ≤ cubeVert hd c hc_nonneg hc_row S i ∧
      upperSlack c i (cubeVert hd c hc_nonneg hc_row S) = 0) ∧
    (∀ i, i ∉ S → cubeVert hd c hc_nonneg hc_row S i = 0 ∧
      2 / 3 ≤ upperSlack c i (cubeVert hd c hc_nonneg hc_row S)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set v := cubeVert hd c hc_nonneg hc_row S
  have hv_eq : cornerOp c S v = indicatorVec S := cubeVert_spec hd c hc_nonneg hc_row S
  have hv_out : ∀ i, i ∉ S → v i = 0 := by
    intro i hi
    have h := congrFun hv_eq i
    simpa [cornerOp, indicatorVec, hi] using h
  have hv_in : ∀ i, i ∈ S → upperLin c i v = 1 := by
    intro i hi
    have h := congrFun hv_eq i
    simpa [cornerOp, indicatorVec, hi] using h
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |v i|)
    Finset.univ_nonempty
  have hK : |v i₀| ≤ 4 / 3 := by
    by_cases hi₀ : i₀ ∈ S
    · have h1 : v i₀ + ∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j = 1 := hv_in i₀ hi₀
      have hve : v i₀ = 1 - ∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j := by linarith
      have hsum : |∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j| ≤ (1 / 4 : ℝ) * |v i₀| := by
        calc |∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j|
            ≤ ∑ j ∈ Finset.univ.erase i₀, |c i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i₀, c i₀ j * |v j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hc_nonneg i₀ j)]
          _ ≤ ∑ j ∈ Finset.univ.erase i₀, c i₀ j * |v i₀| :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hi₀max j (Finset.mem_univ j)) (hc_nonneg i₀ j)
          _ = (∑ j ∈ Finset.univ.erase i₀, c i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / 4 : ℝ) * |v i₀| :=
              mul_le_mul_of_nonneg_right (hc_row i₀) (abs_nonneg _)
      have habs : |v i₀| ≤ 1 + |∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j| := by
        rw [hve]
        calc |1 - ∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j|
            ≤ |1| + |∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j| := abs_sub _ _
          _ = 1 + |∑ j ∈ Finset.univ.erase i₀, c i₀ j * v j| := by norm_num
      linarith
    · rw [hv_out i₀ hi₀, abs_zero]
      norm_num
  have hsum_le : ∀ i, |∑ j ∈ Finset.univ.erase i, c i j * v j| ≤ 1 / 3 := by
    intro i
    calc |∑ j ∈ Finset.univ.erase i, c i j * v j|
        ≤ ∑ j ∈ Finset.univ.erase i, |c i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, c i j * |v j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hc_nonneg i j)]
      _ ≤ ∑ j ∈ Finset.univ.erase i, c i j * (4 / 3) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((hi₀max j (Finset.mem_univ j)).trans hK) (hc_nonneg i j)
      _ = (∑ j ∈ Finset.univ.erase i, c i j) * (4 / 3) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_right (hc_row i) (by norm_num)
      _ = 1 / 3 := by norm_num
  have hin : ∀ i, i ∈ S → 2 / 3 ≤ v i ∧ upperSlack c i v = 0 := by
    intro i hi
    have h1 := hv_in i hi
    have h2 : ∑ j ∈ Finset.univ.erase i, c i j * v j ≤ 1 / 3 :=
      (le_abs_self _).trans (hsum_le i)
    refine ⟨?_, ?_⟩
    · dsimp [upperLin] at h1; linarith
    · dsimp [upperSlack]; linarith
  have hout : ∀ i, i ∉ S → v i = 0 ∧ 2 / 3 ≤ upperSlack c i v := by
    intro i hi
    have h0 := hv_out i hi
    have h2 : ∑ j ∈ Finset.univ.erase i, c i j * v j ≤ 1 / 3 :=
      (le_abs_self _).trans (hsum_le i)
    refine ⟨h0, ?_⟩
    dsimp [upperSlack, upperLin]
    linarith
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, hin, hout⟩
  · by_cases hi : i ∈ S
    · linarith [(hin i hi).1]
    · rw [(hout i hi).1]
  · by_cases hi : i ∈ S
    · have := (hin i hi).2; dsimp [upperSlack, upperLin] at this; linarith
    · have := (hout i hi).2; dsimp [upperSlack, upperLin] at this; linarith

private lemma cubeNormalBody_subset_unitCube {d : ℕ} (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j) :
    cubeNormalBody c ⊆ unitCube d := by
  intro x hx i
  refine ⟨hx.1 i, ?_⟩
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, c i j * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc_nonneg i j) (hx.1 j)
  linarith [hx.2 i]

private lemma cubeNormalBody_isClosed {d : ℕ} (c : Fin d → Fin d → ℝ) :
    IsClosed (cubeNormalBody c) := by
  have h1 : IsClosed {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
    simpa [Set.setOf_forall] using isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)
  have hcont : ∀ i : Fin d,
      Continuous (fun x : Fin d → ℝ => x i + ∑ j ∈ Finset.univ.erase i, c i j * x j) := by
    intro i
    have hsum : Continuous (fun x : Fin d → ℝ => ∑ j ∈ Finset.univ.erase i, c i j * x j) :=
      continuous_finset_sum' (Finset.univ.erase i) (fun j (x : Fin d → ℝ) => c i j * x j)
        fun j _ => continuous_mul_fun continuous_const
          (continuous_apply j : Continuous fun x : Fin d → ℝ => x j)
    exact continuous_add_fun (continuous_apply i : Continuous fun x : Fin d → ℝ => x i) hsum
  have h2 : IsClosed {x : Fin d → ℝ | ∀ i, x i + ∑ j ∈ Finset.univ.erase i, c i j * x j ≤ 1} := by
    simpa [Set.setOf_forall] using isClosed_iInter fun i =>
      isClosed_le (hcont i) continuous_const
  exact h1.inter h2

private lemma cubeNormalBody_convex {d : ℕ} (c : Fin d → Fin d → ℝ) :
    Convex ℝ (cubeNormalBody c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · have hlin : upperLin c i (a • x + b • y) = a * upperLin c i x + b * upperLin c i y := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change upperLin c i (a • x + b • y) ≤ 1
    rw [hlin]
    calc a * upperLin c i x + b * upperLin c i y
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
            (mul_le_mul_of_nonneg_left (hy.2 i) hb)
      _ = 1 := by linarith

private lemma cubeNormalBody_isConvexBody {d : ℕ} (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) :
    IsConvexBody (cubeNormalBody c) := by
  refine ⟨cubeNormalBody_convex c,
    (unitCube_isConvexBody d).isCompact.of_isClosed_subset
      (cubeNormalBody_isClosed c) (cubeNormalBody_subset_unitCube c hc_nonneg), ?_⟩
  let U : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Ioo (0 : ℝ) (1 / 2)
  have hUopen : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hUP : U ⊆ cubeNormalBody c := by
    intro x hx
    refine ⟨fun i => le_of_lt (hx i (Set.mem_univ i)).1, fun i => ?_⟩
    have hxi : x i ≤ 1 / 2 := le_of_lt (hx i (Set.mem_univ i)).2
    have hsum : ∑ j ∈ Finset.univ.erase i, c i j * x j ≤ (1 / 4 : ℝ) * (1 / 2) := by
      calc ∑ j ∈ Finset.univ.erase i, c i j * x j
          ≤ ∑ j ∈ Finset.univ.erase i, c i j * (1 / 2) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (le_of_lt (hx j (Set.mem_univ j)).2) (hc_nonneg i j)
        _ = (∑ j ∈ Finset.univ.erase i, c i j) * (1 / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 4 : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_right (hc_row i) (by norm_num)
    linarith
  refine ⟨fun _ => (1 : ℝ) / 4,
    mem_interior.mpr ⟨U, hUP, hUopen, fun _ _ => ⟨by norm_num, by norm_num⟩⟩⟩

private lemma cubeNormalBody_extremePoints_subset_range {d : ℕ} (hd : 2 ≤ d)
    (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) :
    (cubeNormalBody c).extremePoints ℝ ⊆ Set.range (cubeVert hd c hc_nonneg hc_row) := by
  intro x hx
  have hxP : x ∈ cubeNormalBody c := hx.1
  let U : Finset (Fin d) := Finset.univ.filter fun i => upperSlack c i x = 0
  let Z : Finset (Fin d) := Finset.univ.filter fun i => x i = 0
  have hdisj : Disjoint Z U := by
    rw [Finset.disjoint_left]
    intro i hiZ hiU
    have hxi0 : x i = 0 := (Finset.mem_filter.mp hiZ).2
    have hup0 : upperSlack c i x = 0 := (Finset.mem_filter.mp hiU).2
    have hsub := cubeNormalBody_subset_unitCube c hc_nonneg hxP
    have hsum : ∑ j ∈ Finset.univ.erase i, c i j * x j ≤ 1 / 4 := by
      calc ∑ j ∈ Finset.univ.erase i, c i j * x j
          ≤ ∑ j ∈ Finset.univ.erase i, c i j * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hsub j).2 (hc_nonneg i j)
        _ = ∑ j ∈ Finset.univ.erase i, c i j := by simp
        _ ≤ 1 / 4 := hc_row i
    dsimp [upperSlack, upperLin] at hup0
    linarith
  have hall : ∀ i : Fin d, i ∈ Z ∨ i ∈ U := by
    intro i₀
    by_contra hneither
    push_neg at hneither
    obtain ⟨hi₀Z, hi₀U⟩ := hneither
    obtain ⟨w, hw⟩ := cornerOp_surjective hd c hc_nonneg hc_row U (Pi.single i₀ (1 : ℝ))
    have hw_ne : w ≠ 0 := by
      intro h0
      have := congrFun (h0 ▸ hw) i₀
      simp [Pi.single_apply] at this
    have hwZ : ∀ i ∈ Z, w i = 0 := by
      intro i hiZ
      have hiU : i ∉ U := Finset.disjoint_left.mp hdisj hiZ
      have hne : i ≠ i₀ := fun h => hi₀Z (h ▸ hiZ)
      have h := congrFun hw i
      simpa [cornerOp, hiU, Pi.single_apply, hne] using h
    have hwU : ∀ i ∈ U, upperLin c i w = 0 := by
      intro i hiU
      have hne : i ≠ i₀ := fun h => hi₀U (h ▸ hiU)
      have h := congrFun hw i
      simpa [cornerOp, hiU, Pi.single_apply, hne] using h
    let B : ℝ := (∑ i ∈ Zᶜ, |w i| / x i) + (∑ i ∈ Uᶜ, |upperLin c i w| / upperSlack c i x) + 1
    have hB_pos : 0 < B := by
      have h1 : 0 ≤ ∑ i ∈ Zᶜ, |w i| / x i := Finset.sum_nonneg fun i hi =>
        div_nonneg (abs_nonneg _) (hxP.1 i)
      have h2 : 0 ≤ ∑ i ∈ Uᶜ, |upperLin c i w| / upperSlack c i x := Finset.sum_nonneg fun i _ =>
        div_nonneg (abs_nonneg _) (by dsimp [upperSlack, upperLin]; linarith [hxP.2 i])
      linarith
    let ε : ℝ := 1 / B
    have hε_pos : 0 < ε := div_pos one_pos hB_pos
    have hstep : ∀ s : ℝ, |s| = 1 → x + (s * ε) • w ∈ cubeNormalBody c := by
      intro s hs
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hiZ : i ∈ Z
        · rw [hwZ i hiZ, (Finset.mem_filter.mp hiZ).2]; ring_nf; exact le_rfl
        · have hxi_pos : 0 < x i := lt_of_le_of_ne (hxP.1 i) (Ne.symm fun h =>
            hiZ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          have hterm : |w i| / x i ≤ B := by
            have hle1 : |w i| / x i ≤ ∑ j ∈ Zᶜ, |w j| / x j :=
              Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hxP.1 j))
                (Finset.mem_compl.mpr hiZ)
            have hle2 : 0 ≤ ∑ j ∈ Uᶜ, |upperLin c j w| / upperSlack c j x :=
              Finset.sum_nonneg fun j _ =>
                div_nonneg (abs_nonneg _) (by dsimp [upperSlack, upperLin]; linarith [hxP.2 j])
            dsimp [B]; linarith
          have hmul : ε * |w i| ≤ x i := by
            dsimp [ε]
            rw [one_div, inv_mul_le_iff₀ hB_pos]
            exact (div_le_iff₀ hxi_pos).mp hterm
          have hbound : |s * ε * w i| ≤ x i := by
            rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε_pos]
            exact hmul
          linarith [(neg_abs_le (s * ε * w i))]
      · change upperLin c i (x + (s * ε) • w) ≤ 1
        rw [map_add, map_smul, smul_eq_mul]
        by_cases hiU : i ∈ U
        · rw [hwU i hiU, mul_zero, add_zero]; exact hxP.2 i
        · have hup_pos : 0 < upperSlack c i x := lt_of_le_of_ne
            (by dsimp [upperSlack, upperLin]; linarith [hxP.2 i])
            (Ne.symm fun h => hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          have hterm : |upperLin c i w| / upperSlack c i x ≤ B := by
            have hle1 : 0 ≤ ∑ j ∈ Zᶜ, |w j| / x j :=
              Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hxP.1 j)
            have hle2 : |upperLin c i w| / upperSlack c i x ≤
                ∑ j ∈ Uᶜ, |upperLin c j w| / upperSlack c j x :=
              Finset.single_le_sum (f := fun j => |upperLin c j w| / upperSlack c j x)
                (fun j _ => div_nonneg (abs_nonneg (upperLin c j w))
                  (by dsimp [upperSlack, upperLin]; linarith [hxP.2 j]))
                (Finset.mem_compl.mpr hiU)
            dsimp [B]; linarith
          have hmul : ε * |upperLin c i w| ≤ upperSlack c i x := by
            dsimp [ε]
            rw [one_div, inv_mul_le_iff₀ hB_pos]
            exact (div_le_iff₀ hup_pos).mp hterm
          have hbound : |s * ε * upperLin c i w| ≤ upperSlack c i x := by
            rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε_pos]
            exact hmul
          have hle := (le_abs_self (s * ε * upperLin c i w)).trans hbound
          dsimp [upperSlack] at hle
          linarith
    have hy1 : x + ε • w ∈ cubeNormalBody c := by
      simpa using hstep 1 (by norm_num)
    have hy2 : x + (-ε) • w ∈ cubeNormalBody c := by
      simpa using hstep (-1) (by norm_num)
    have hmid : x ∈ openSegment ℝ (x + ε • w) (x + (-ε) • w) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; simp; ring
    have heq : x + ε • w = x := hx.2 hy1 hy2 hmid
    have hzero : ε • w = 0 := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    exact hw_ne ((smul_eq_zero.mp hzero).resolve_left (ne_of_gt hε_pos))
  refine ⟨U, ?_⟩
  apply cornerOp_injective hd c hc_nonneg hc_row U
  rw [cubeVert_spec]
  ext i
  by_cases hiU : i ∈ U
  · have hup0 : upperSlack c i x = 0 := (Finset.mem_filter.mp hiU).2
    dsimp [upperSlack] at hup0
    simp only [cornerOp, LinearMap.coe_mk, AddHom.coe_mk, indicatorVec, hiU, ↓reduceIte]
    linarith
  · have hiZ : i ∈ Z := (hall i).resolve_right hiU
    have hxi0 : x i = 0 := (Finset.mem_filter.mp hiZ).2
    simp only [cornerOp, LinearMap.coe_mk, AddHom.coe_mk, indicatorVec, hiU, ↓reduceIte]
    exact hxi0.symm

private lemma cubeNormalBody_eq_convexHull_range {d : ℕ} (hd : 2 ≤ d)
    (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) :
    cubeNormalBody c = convexHull ℝ (Set.range (cubeVert hd c hc_nonneg hc_row)) := by
  set v := cubeVert hd c hc_nonneg hc_row
  have hcb := cubeNormalBody_isConvexBody c hc_nonneg hc_row
  have hrange_eq : Set.range v = ((Finset.univ.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext x; simp
  have hconv_closed : IsClosed (convexHull ℝ (Set.range v)) := by
    rw [hrange_eq]
    exact (IsPolytope.isCompact ⟨Finset.univ.image v, rfl⟩).isClosed
  refine le_antisymm ?_ (convexHull_min (by rintro _ ⟨S, rfl⟩; exact (cubeVert_props hd c hc_nonneg hc_row S).1) hcb.convex)
  rw [← closure_convexHull_extremePoints hcb.isCompact hcb.convex]
  exact closure_minimal
    (convexHull_mono (cubeNormalBody_extremePoints_subset_range hd c hc_nonneg hc_row))
    hconv_closed

private def IsSubcube {d : ℕ} (A : Set (Finset (Fin d))) : Prop :=
  A = ∅ ∨ ∃ S₀ S₁ : Finset (Fin d), S₀ ⊆ S₁ ∧ A = {S | S₀ ⊆ S ∧ S ⊆ S₁}

private def subcubeFace {d : ℕ} (c : Fin d → Fin d → ℝ) (S₀ S₁ : Finset (Fin d)) :
    Set (Fin d → ℝ) :=
  {x ∈ cubeNormalBody c | (∀ i ∉ S₁, x i = 0) ∧ (∀ i ∈ S₀, upperSlack c i x = 0)}

private noncomputable def faceOfSubcube {d : ℕ} (c : Fin d → Fin d → ℝ)
    (A : Set (Finset (Fin d))) : Set (Fin d → ℝ) :=
  if A = ∅ then ∅
  else {x ∈ cubeNormalBody c |
    (∀ i, (∀ S ∈ A, i ∉ S) → x i = 0) ∧ (∀ i, (∀ S ∈ A, i ∈ S) → upperSlack c i x = 0)}

private lemma faceOfSubcube_subcube {d : ℕ} (c : Fin d → Fin d → ℝ)
    {S₀ S₁ : Finset (Fin d)} (h01 : S₀ ⊆ S₁) :
    faceOfSubcube c {S | S₀ ⊆ S ∧ S ⊆ S₁} = subcubeFace c S₀ S₁ := by
  have hne : ({S : Finset (Fin d) | S₀ ⊆ S ∧ S ⊆ S₁} : Set (Finset (Fin d))) ≠ ∅ := by
    intro h
    have : S₀ ∈ ({S : Finset (Fin d) | S₀ ⊆ S ∧ S ⊆ S₁} : Set (Finset (Fin d))) :=
      ⟨Finset.Subset.rfl, h01⟩
    rw [h] at this
    exact this
  simp only [faceOfSubcube, hne, ↓reduceIte, subcubeFace]
  ext x
  simp only [Set.mem_setOf_eq]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h i hiS₁
      exact h i fun S hS hiS => hiS₁ (hS.2 hiS)
    · intro h i hiA
      exact h i (hiA S₁ ⟨h01, Finset.Subset.rfl⟩)
  · constructor
    · intro h i hiS₀
      exact h i fun S hS => hS.1 hiS₀
    · intro h i hiA
      exact h i (hiA S₀ ⟨Finset.Subset.rfl, h01⟩)

private lemma isExposedFace_empty {d : ℕ} (K : Set (Fin d → ℝ)) : IsExposedFace K ∅ := by
  refine ⟨Set.empty_subset K, AffineMap.const ℝ (Fin d → ℝ) (1 : ℝ),
    fun _ _ => by norm_num, ?_⟩
  ext x; simp

private lemma isExposedFace_subcubeFace {d : ℕ} (c : Fin d → Fin d → ℝ)
    (S₀ S₁ : Finset (Fin d)) :
    IsExposedFace (cubeNormalBody c) (subcubeFace c S₀ S₁) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x =>
        ∑ i ∈ S₁ᶜ, x i - ∑ i ∈ S₀, upperLin c i x
      map_add' := fun x y => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul,
          Finset.mul_sum, mul_sub] }
  let φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := mkAffine L (S₀.card : ℝ)
  have hφ : ∀ x, φ x = ∑ i ∈ S₁ᶜ, x i + ∑ i ∈ S₀, upperSlack c i x := by
    intro x
    change (∑ i ∈ S₁ᶜ, x i - ∑ i ∈ S₀, upperLin c i x) + (S₀.card : ℝ) =
      ∑ i ∈ S₁ᶜ, x i + ∑ i ∈ S₀, (1 - upperLin c i x)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  refine ⟨fun _ hx => hx.1, φ, fun x hx => ?_, ?_⟩
  · rw [hφ]
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => hx.1 i)
      (Finset.sum_nonneg fun i _ => by dsimp [upperSlack, upperLin]; linarith [hx.2 i])
  · ext x
    simp only [subcubeFace, Set.mem_setOf_eq]
    refine and_congr_right fun hx => ?_
    rw [hφ]
    have h1 : 0 ≤ ∑ i ∈ S₁ᶜ, x i := Finset.sum_nonneg fun i _ => hx.1 i
    have h2 : 0 ≤ ∑ i ∈ S₀, upperSlack c i x :=
      Finset.sum_nonneg fun i _ => by dsimp [upperSlack, upperLin]; linarith [hx.2 i]
    constructor
    · rintro ⟨hlow, hup⟩
      have hs1 : ∑ i ∈ S₁ᶜ, x i = 0 :=
        Finset.sum_eq_zero fun i hi => hlow i (Finset.mem_compl.mp hi)
      have hs2 : ∑ i ∈ S₀, upperSlack c i x = 0 :=
        Finset.sum_eq_zero fun i hi => hup i hi
      linarith
    · intro hsum
      have hs1 : ∑ i ∈ S₁ᶜ, x i = 0 := by linarith
      have hs2 : ∑ i ∈ S₀, upperSlack c i x = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx.1 i)] at hs1
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by dsimp [upperSlack, upperLin]; linarith [hx.2 i])] at hs2
      exact ⟨fun i hi => hs1 i (Finset.mem_compl.mpr hi), hs2⟩

private lemma isExposedFace_isClosed_convex {d : ℕ} (c : Fin d → Fin d → ℝ)
    {F : Set (Fin d → ℝ)} (hF : IsExposedFace (cubeNormalBody c) F) :
    IsClosed F ∧ Convex ℝ F := by
  obtain ⟨_, φ, _, rfl⟩ := hF
  refine ⟨(cubeNormalBody_isClosed c).inter
    (isClosed_eq (continuous_affineMap_fin φ) continuous_const), ?_⟩
  intro x hx y hy a b ha hb hab
  refine ⟨cubeNormalBody_convex c hx.1 hy.1 ha hb hab, ?_⟩
  rw [affineMap_convex_comb φ hab x y, hx.2, hy.2]
  ring

private lemma exposedFace_extremePoints_subset {d : ℕ} {K F : Set (Fin d → ℝ)}
    (hF : IsExposedFace K F) :
    F.extremePoints ℝ ⊆ K.extremePoints ℝ := by
  obtain ⟨hFK, φ, hφnn, hFeq⟩ := hF
  intro x hx
  have hxF : x ∈ F := hx.1
  have hφx : φ x = 0 := (hFeq ▸ hxF).2
  refine ⟨hFK hxF, fun y hy z hz hxyz => ?_⟩
  rcases hxyz with ⟨a, b, ha, hb, hab, heq⟩
  have hcomb : a * φ y + b * φ z = 0 := by
    rw [← affineMap_convex_comb φ hab y z, heq, hφx]
  have hy0 : φ y = 0 := by nlinarith [hφnn y hy, hφnn z hz]
  have hz0 : φ z = 0 := by nlinarith [hφnn y hy, hφnn z hz]
  exact hx.2 (hFeq.symm ▸ ⟨hy, hy0⟩) (hFeq.symm ▸ ⟨hz, hz0⟩) ⟨a, b, ha, hb, hab, heq⟩

private lemma exposedFace_eq_empty_or_subcubeFace {d : ℕ} (hd : 2 ≤ d)
    (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4)
    {F : Set (Fin d → ℝ)} (hF : IsExposedFace (cubeNormalBody c) F) :
    F = ∅ ∨ ∃ S₀ S₁ : Finset (Fin d), S₀ ⊆ S₁ ∧ F = subcubeFace c S₀ S₁ := by
  by_cases hFemp : F = ∅
  · exact Or.inl hFemp
  right
  obtain ⟨x_wit, hx_wit⟩ := Set.nonempty_iff_ne_empty.mpr hFemp
  set v := cubeVert hd c hc_nonneg hc_row
  obtain ⟨hFP, φ, hφnn, hFeq⟩ := hF
  let A_fin : Finset (Finset (Fin d)) := Finset.univ.filter fun S => v S ∈ F
  have hA_ne : A_fin.Nonempty := by
    by_contra hAemp
    rw [Finset.not_nonempty_iff_eq_empty] at hAemp
    have hpos : ∀ S : Finset (Fin d), 0 < φ (v S) := by
      intro S
      have hvP := (cubeVert_props hd c hc_nonneg hc_row S).1
      refine lt_of_le_of_ne (hφnn _ hvP) (Ne.symm fun h0 => ?_)
      have hmem : S ∈ A_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hFeq.symm ▸ ⟨hvP, h0⟩⟩
      rw [hAemp] at hmem
      exact Finset.notMem_empty S hmem
    obtain ⟨S_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun S => φ (v S))
      Finset.univ_nonempty
    set m := φ (v S_min)
    have hm_pos : 0 < m := hpos S_min
    have hconv_half : Convex ℝ {y : Fin d → ℝ | m ≤ φ y} := by
      intro x hx y hy a b ha hb hab
      have hx' : m ≤ φ x := hx
      have hy' : m ≤ φ y := hy
      change m ≤ φ (a • x + b • y)
      rw [affineMap_convex_comb φ hab x y]
      nlinarith
    have hsub_half : cubeNormalBody c ⊆ {y : Fin d → ℝ | m ≤ φ y} := by
      rw [cubeNormalBody_eq_convexHull_range hd c hc_nonneg hc_row]
      exact convexHull_min (by rintro _ ⟨S, rfl⟩; exact hmin S (Finset.mem_univ S)) hconv_half
    have hle : m ≤ φ x_wit := hsub_half (hFP hx_wit)
    have h0 : φ x_wit = 0 := (hFeq ▸ hx_wit).2
    linarith
  let S₀ : Finset (Fin d) := Finset.univ.filter fun i => ∀ S ∈ A_fin, i ∈ S
  let S₁ : Finset (Fin d) := Finset.univ.filter fun i => ∃ S ∈ A_fin, i ∈ S
  have h01 : S₀ ⊆ S₁ := by
    obtain ⟨S_w, hS_w⟩ := hA_ne
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, S_w, hS_w, (Finset.mem_filter.mp hi).2 S_w hS_w⟩
  refine ⟨S₀, S₁, h01, Set.Subset.antisymm ?_ ?_⟩
  · -- F ⊆ subcubeFace c S₀ S₁
    have hF_cl_conv := isExposedFace_isClosed_convex c ⟨hFP, φ, hφnn, hFeq⟩
    have hF_comp : IsCompact F :=
      (cubeNormalBody_isConvexBody c hc_nonneg hc_row).isCompact.of_isClosed_subset hF_cl_conv.1 hFP
    have hsub_cl_conv := isExposedFace_isClosed_convex c (isExposedFace_subcubeFace c S₀ S₁)
    rw [← closure_convexHull_extremePoints hF_comp hF_cl_conv.2]
    refine closure_minimal (convexHull_min ?_ hsub_cl_conv.2) hsub_cl_conv.1
    intro x hx
    have hxextP : x ∈ (cubeNormalBody c).extremePoints ℝ :=
      exposedFace_extremePoints_subset ⟨hFP, φ, hφnn, hFeq⟩ hx
    obtain ⟨S, rfl⟩ := cubeNormalBody_extremePoints_subset_range hd c hc_nonneg hc_row hxextP
    have hSA : S ∈ A_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hx.1⟩
    have hvP := cubeVert_props hd c hc_nonneg hc_row S
    refine ⟨hvP.1, fun i hiS₁ => ?_, fun i hiS₀ => ?_⟩
    · have hiS : i ∉ S := fun hi => hiS₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, S, hSA, hi⟩)
      exact (hvP.2.2 i hiS).1
    · have hiS : i ∈ S := (Finset.mem_filter.mp hiS₀).2 S hSA
      exact (hvP.2.1 i hiS).2
  · -- subcubeFace c S₀ S₁ ⊆ F
    have hA_card_pos : (0 : ℝ) < (A_fin.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
    let x_avg : Fin d → ℝ := ((A_fin.card : ℝ)⁻¹) • ∑ S ∈ A_fin, v S
    have hx_avg_i : ∀ i, x_avg i = (A_fin.card : ℝ)⁻¹ * ∑ S ∈ A_fin, v S i := by
      intro i; simp [x_avg, Finset.sum_apply]
    have hx_avg_up : ∀ i, upperSlack c i x_avg =
        (A_fin.card : ℝ)⁻¹ * ∑ S ∈ A_fin, upperSlack c i (v S) := by
      intro i
      dsimp only [upperSlack, x_avg]
      rw [map_smul, map_sum, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, mul_sub, inv_mul_cancel₀ (ne_of_gt hA_card_pos)]
    have hx_avg_φ : φ x_avg = 0 := by
      rw [affineMap_apply_eq]
      dsimp only [x_avg]
      rw [map_smul, map_sum, smul_eq_mul]
      have hsum : ∑ S ∈ A_fin, φ.linear (v S) = - (A_fin.card : ℝ) * φ 0 := by
        have h0 : ∑ S ∈ A_fin, (φ.linear (v S) + φ 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [← affineMap_apply_eq]
          exact (hFeq ▸ (Finset.mem_filter.mp hS).2).2
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h0
        linarith
      rw [hsum]
      calc (A_fin.card : ℝ)⁻¹ * (-(A_fin.card : ℝ) * φ 0) + φ 0
          = -((A_fin.card : ℝ)⁻¹ * (A_fin.card : ℝ)) * φ 0 + φ 0 := by ring
        _ = 0 := by rw [inv_mul_cancel₀ (ne_of_gt hA_card_pos)]; ring
    have hx_avg_low_pos : ∀ i ∈ S₁, 0 < x_avg i := by
      intro i hi
      obtain ⟨S_w, hSwA, hiSw⟩ := (Finset.mem_filter.mp hi).2
      rw [hx_avg_i]
      refine mul_pos (inv_pos.mpr hA_card_pos) ?_
      have hpos_w : 0 < v S_w i := by
        linarith [((cubeVert_props hd c hc_nonneg hc_row S_w).2.1 i hiSw).1]
      have hle : v S_w i ≤ ∑ S ∈ A_fin, v S i :=
        Finset.single_le_sum (fun S _ => (cubeVert_props hd c hc_nonneg hc_row S).1.1 i) hSwA
      linarith
    have hx_avg_low_zero : ∀ i ∉ S₁, x_avg i = 0 := by
      intro i hi
      rw [hx_avg_i]
      have hsum : ∑ S ∈ A_fin, v S i = 0 := Finset.sum_eq_zero fun S hSA => by
        have hiS : i ∉ S := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, S, hSA, h⟩)
        exact ((cubeVert_props hd c hc_nonneg hc_row S).2.2 i hiS).1
      rw [hsum, mul_zero]
    have hx_avg_up_pos : ∀ i ∉ S₀, 0 < upperSlack c i x_avg := by
      intro i hi
      have hex : ∃ S ∈ A_fin, i ∉ S := by
        by_contra hall
        push_neg at hall
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩)
      obtain ⟨S_w, hSwA, hiSw⟩ := hex
      rw [hx_avg_up]
      refine mul_pos (inv_pos.mpr hA_card_pos) ?_
      have hpos_w : 0 < upperSlack c i (v S_w) := by
        linarith [((cubeVert_props hd c hc_nonneg hc_row S_w).2.2 i hiSw).2]
      have hle : upperSlack c i (v S_w) ≤ ∑ S ∈ A_fin, upperSlack c i (v S) :=
        Finset.single_le_sum (f := fun S => upperSlack c i (v S)) (fun S _ => by
          dsimp [upperSlack, upperLin]
          linarith [(cubeVert_props hd c hc_nonneg hc_row S).1.2 i]) hSwA
      linarith
    have hx_avg_up_zero : ∀ i ∈ S₀, upperSlack c i x_avg = 0 := by
      intro i hi
      rw [hx_avg_up]
      have hsum : ∑ S ∈ A_fin, upperSlack c i (v S) = 0 := Finset.sum_eq_zero fun S hSA =>
        ((cubeVert_props hd c hc_nonneg hc_row S).2.1 i ((Finset.mem_filter.mp hi).2 S hSA)).2
      rw [hsum, mul_zero]
    intro y hy
    have hyP : y ∈ cubeNormalBody c := hy.1
    have hy_low : ∀ i ∉ S₁, y i = 0 := hy.2.1
    have hy_up : ∀ i ∈ S₀, upperSlack c i y = 0 := hy.2.2
    let w : Fin d → ℝ := x_avg - y
    let B : ℝ := (∑ i ∈ S₁, |w i| / x_avg i) +
      (∑ i ∈ S₀ᶜ, |upperLin c i w| / upperSlack c i x_avg) + 1
    have hB_pos : 0 < B := by
      have h1 : 0 ≤ ∑ i ∈ S₁, |w i| / x_avg i :=
        Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _) (le_of_lt (hx_avg_low_pos i hi))
      have h2 : 0 ≤ ∑ i ∈ S₀ᶜ, |upperLin c i w| / upperSlack c i x_avg :=
        Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _)
          (le_of_lt (hx_avg_up_pos i (Finset.mem_compl.mp hi)))
      linarith
    let ε : ℝ := 1 / B
    have hε_pos : 0 < ε := div_pos one_pos hB_pos
    let z : Fin d → ℝ := x_avg + ε • w
    have hzP : z ∈ cubeNormalBody c := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ S₁
        · have hterm : |w i| / x_avg i ≤ B := by
            have h1 : |w i| / x_avg i ≤ ∑ j ∈ S₁, |w j| / x_avg j :=
              Finset.single_le_sum
                (fun j hj => div_nonneg (abs_nonneg _) (le_of_lt (hx_avg_low_pos j hj))) hi
            have h2 : 0 ≤ ∑ j ∈ S₀ᶜ, |upperLin c j w| / upperSlack c j x_avg :=
              Finset.sum_nonneg fun j hj => div_nonneg (abs_nonneg _)
                (le_of_lt (hx_avg_up_pos j (Finset.mem_compl.mp hj)))
            dsimp [B]; linarith
          have hmul : ε * |w i| ≤ x_avg i := by
            dsimp [ε]
            rw [one_div, inv_mul_le_iff₀ hB_pos]
            exact (div_le_iff₀ (hx_avg_low_pos i hi)).mp hterm
          have hbound : |ε * w i| ≤ x_avg i := by
            rw [abs_mul, abs_of_pos hε_pos]; exact hmul
          linarith [neg_abs_le (ε * w i)]
        · have hwi : w i = 0 := by simp [w, hx_avg_low_zero i hi, hy_low i hi]
          rw [hx_avg_low_zero i hi, hwi, mul_zero, add_zero]
      · change upperLin c i (x_avg + ε • w) ≤ 1
        rw [map_add (upperLin c i) x_avg (ε • w), map_smul (upperLin c i) ε w, smul_eq_mul]
        by_cases hi : i ∈ S₀
        · have hu1 := hx_avg_up_zero i hi
          have hu2 := hy_up i hi
          have hwu : upperLin c i w = 0 := by
            dsimp [w]; rw [map_sub]; dsimp [upperSlack] at hu1 hu2; linarith
          rw [hwu, mul_zero, add_zero]
          dsimp [upperSlack] at hu1; linarith
        · have hterm : |upperLin c i w| / upperSlack c i x_avg ≤ B := by
            have h1 : 0 ≤ ∑ j ∈ S₁, |w j| / x_avg j :=
              Finset.sum_nonneg fun j hj => div_nonneg (abs_nonneg _) (le_of_lt (hx_avg_low_pos j hj))
            have h2 : |upperLin c i w| / upperSlack c i x_avg ≤
                ∑ j ∈ S₀ᶜ, |upperLin c j w| / upperSlack c j x_avg :=
              Finset.single_le_sum (f := fun j => |upperLin c j w| / upperSlack c j x_avg)
                (fun j hj => div_nonneg (abs_nonneg (upperLin c j w))
                  (le_of_lt (hx_avg_up_pos j (Finset.mem_compl.mp hj)))) (Finset.mem_compl.mpr hi)
            dsimp [B]; linarith
          have hmul : ε * |upperLin c i w| ≤ upperSlack c i x_avg := by
            dsimp [ε]
            rw [one_div, inv_mul_le_iff₀ hB_pos]
            exact (div_le_iff₀ (hx_avg_up_pos i hi)).mp hterm
          have hbound : |ε * upperLin c i w| ≤ upperSlack c i x_avg := by
            rw [abs_mul, abs_of_pos hε_pos]; exact hmul
          have hle := (le_abs_self (ε * upperLin c i w)).trans hbound
          dsimp [upperSlack] at hle
          linarith
    have hφz : φ z = - (ε * φ y) := by
      have h1 : φ z = φ.linear x_avg + ε * (φ.linear x_avg - φ.linear y) + φ 0 := by
        rw [affineMap_apply_eq]
        change φ.linear (x_avg + ε • (x_avg - y)) + φ 0 = _
        rw [map_add φ.linear x_avg (ε • (x_avg - y)), map_smul φ.linear ε (x_avg - y),
          map_sub φ.linear x_avg y, smul_eq_mul]
      have h2 : φ.linear x_avg = - φ 0 := by linarith [affineMap_apply_eq φ x_avg, hx_avg_φ]
      have h3 : φ.linear y = φ y - φ 0 := by linarith [affineMap_apply_eq φ y]
      rw [h1, h2, h3]
      ring
    have hφy0 : φ y = 0 := by
      have h1 := hφnn z hzP
      have h2 := hφnn y hyP
      nlinarith
    exact hFeq.symm ▸ ⟨hyP, hφy0⟩

private noncomputable def exposedFaceOrderIso {d : ℕ} (hd : 2 ≤ d)
    (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) :
    {F : Set (Fin d → ℝ) // IsExposedFace (cubeNormalBody c) F} ≃o
      {A : Set (Finset (Fin d)) // IsSubcube A} := by
  set v := cubeVert hd c hc_nonneg hc_row
  have hv_mem_subcube : ∀ (S₀ S₁ : Finset (Fin d)) (S : Finset (Fin d)),
      v S ∈ subcubeFace c S₀ S₁ ↔ S₀ ⊆ S ∧ S ⊆ S₁ := by
    intro S₀ S₁ S
    have hvp : v S ∈ cubeNormalBody c ∧
        (∀ i, i ∈ S → 2 / 3 ≤ v S i ∧ upperSlack c i (v S) = 0) ∧
        (∀ i, i ∉ S → v S i = 0 ∧ 2 / 3 ≤ upperSlack c i (v S)) :=
      cubeVert_props hd c hc_nonneg hc_row S
    constructor
    · rintro ⟨_, hlow, hup⟩
      refine ⟨fun i hiS₀ => ?_, fun i hiS => ?_⟩
      · by_contra hiS
        have h1 := (hvp.2.2 i hiS).2
        have h2 := hup i hiS₀
        linarith
      · by_contra hiS₁
        have h1 := (hvp.2.1 i hiS).1
        have h2 := hlow i hiS₁
        linarith
    · rintro ⟨h0S, hS1⟩
      exact ⟨hvp.1, fun i hiS₁ => (hvp.2.2 i fun hiS => hiS₁ (hS1 hiS)).1,
        fun i hiS₀ => (hvp.2.1 i (h0S hiS₀)).2⟩
  refine
    { toFun := fun ⟨F, hF⟩ => ⟨{S : Finset (Fin d) | v S ∈ F}, by
        rcases exposedFace_eq_empty_or_subcubeFace hd c hc_nonneg hc_row hF with rfl | ⟨S₀, S₁, h01, rfl⟩
        · exact Or.inl (by ext S; simp)
        · exact Or.inr ⟨S₀, S₁, h01, by ext S; exact hv_mem_subcube S₀ S₁ S⟩⟩
      invFun := fun ⟨A, hA⟩ => ⟨faceOfSubcube c A, by
        rcases hA with rfl | ⟨S₀, S₁, h01, rfl⟩
        · simp only [faceOfSubcube, ↓reduceIte]; exact isExposedFace_empty _
        · rw [faceOfSubcube_subcube c h01]; exact isExposedFace_subcubeFace c S₀ S₁⟩
      left_inv := fun ⟨F, hF⟩ => by
        apply Subtype.ext
        rcases exposedFace_eq_empty_or_subcubeFace hd c hc_nonneg hc_row hF with rfl | ⟨S₀, S₁, h01, rfl⟩
        · have hemp : ({S : Finset (Fin d) | v S ∈ (∅ : Set (Fin d → ℝ))} : Set _) = ∅ := by
            ext S; simp
          simp [faceOfSubcube, hemp]
        · have hset : {S : Finset (Fin d) | v S ∈ subcubeFace c S₀ S₁} = {S | S₀ ⊆ S ∧ S ⊆ S₁} := by
            ext S; exact hv_mem_subcube S₀ S₁ S
          dsimp
          rw [hset, faceOfSubcube_subcube c h01]
      right_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext
        rcases hA with rfl | ⟨S₀, S₁, h01, rfl⟩
        · simp [faceOfSubcube]
        · dsimp
          rw [faceOfSubcube_subcube c h01]
          ext S
          exact hv_mem_subcube S₀ S₁ S
      map_rel_iff' := fun {F₁ F₂} => by
        change ({S : Finset (Fin d) | v S ∈ F₁.1} ⊆ {S : Finset (Fin d) | v S ∈ F₂.1}) ↔
          F₁.1 ⊆ F₂.1
        constructor
        · intro hsub
          have h1_cl_conv := isExposedFace_isClosed_convex c F₁.2
          have h2_cl_conv := isExposedFace_isClosed_convex c F₂.2
          have h1_comp : IsCompact F₁.1 :=
            (cubeNormalBody_isConvexBody c hc_nonneg hc_row).isCompact.of_isClosed_subset
              h1_cl_conv.1 F₁.2.1
          rw [← closure_convexHull_extremePoints h1_comp h1_cl_conv.2]
          refine closure_minimal (convexHull_min ?_ h2_cl_conv.2) h2_cl_conv.1
          intro x hx
          obtain ⟨S, rfl⟩ := cubeNormalBody_extremePoints_subset_range hd c hc_nonneg hc_row
            (exposedFace_extremePoints_subset F₁.2 hx)
          exact hsub hx.1
        · intro hsub S hS
          exact hsub hS }

private lemma cubeNormalBody_affineDim {d : ℕ} (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) :
    affineDim (cubeNormalBody c) = d := by
  have h0 : (0 : Fin d → ℝ) ∈ cubeNormalBody c := by
    refine ⟨fun _ => le_rfl, fun i => ?_⟩
    simp
  have hsingle : ∀ j : Fin d, ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) ∈ cubeNormalBody c := by
    intro j
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> norm_num
    · have hle : ∀ k : Fin d, ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) k ≤ 1 / 4 := by
        intro k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> norm_num
      have hsum : ∑ k ∈ Finset.univ.erase i, c i k * ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) k ≤
          (1 / 4 : ℝ) * (1 / 4) := by
        calc ∑ k ∈ Finset.univ.erase i, c i k * ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) k
            ≤ ∑ k ∈ Finset.univ.erase i, c i k * (1 / 4) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle k) (hc_nonneg i k)
          _ = (∑ k ∈ Finset.univ.erase i, c i k) * (1 / 4) := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 / 4 : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_right (hc_row i) (by norm_num)
      linarith [hle i]
  have htop : vectorSpan ℝ (cubeNormalBody c) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : ℝ) := by
      ext k; rw [Finset.sum_apply]; simp [Pi.single_apply, mul_ite]
    rw [hw]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hmem : ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) -ᵥ (0 : Fin d → ℝ) ∈
        vectorSpan ℝ (cubeNormalBody c) := vsub_mem_vectorSpan ℝ (hsingle j) h0
    rw [vsub_eq_sub, sub_zero] at hmem
    have hscaled := Submodule.smul_mem _ (4 : ℝ) hmem
    rwa [smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul] at hscaled
  dsimp [affineDim]
  rw [htop]
  rw [(Submodule.topEquiv (R := ℝ) (M := Fin d → ℝ)).finrank_eq, Module.finrank_fin_fun]

private lemma cubeLowerFacet_isFacet {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) (i : Fin d) :
    IsFacet (cubeNormalBody c) (cubeLowerFacet c i) := by
  have heq : cubeLowerFacet c i = subcubeFace c ∅ (Finset.univ.erase i) := by
    ext x
    simp [cubeLowerFacet, subcubeFace]
  have h0 : (0 : Fin d → ℝ) ∈ cubeLowerFacet c i := by
    refine ⟨⟨fun _ => le_rfl, fun _ => by simp⟩, rfl⟩
  have hne : cubeLowerFacet c i ≠ cubeNormalBody c := by
    intro h
    have hv := cubeVert_props hd c hc_nonneg hc_row {i}
    have hmem : cubeVert hd c hc_nonneg hc_row {i} ∈ cubeLowerFacet c i := by rw [h]; exact hv.1
    have hpos := (hv.2.1 i (Finset.mem_singleton_self i)).1
    have hzero : cubeVert hd c hc_nonneg hc_row {i} i = 0 := hmem.2
    linarith
  have hker : vectorSpan ℝ (cubeLowerFacet c i) = LinearMap.ker (LinearMap.proj i) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [vsub_eq_sub]
      simp [hx.2, hy.2]
    · intro w hw
      rw [LinearMap.mem_ker] at hw
      have hwi : w i = 0 := hw
      have hw_sum : w = ∑ j ∈ Finset.univ.erase i, w j • Pi.single j (1 : ℝ) := by
        ext k
        rw [Finset.sum_apply]
        by_cases hki : k = i
        · rw [hki, hwi, Finset.sum_eq_zero]
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [Pi.single_apply, hji, hji.symm]
        · rw [Finset.sum_eq_single k]
          · simp [Pi.single_apply]
          · intro j _ hjk
            simp [Pi.single_apply, hjk, hjk.symm]
          · intro hk
            exact absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk
      rw [hw_sum]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsingle : ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) ∈ cubeLowerFacet c i := by
        refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> norm_num
        · have hle : ∀ m : Fin d, ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) m ≤ 1 / 4 := by
            intro m
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            split_ifs <;> norm_num
          have hsum : ∑ m ∈ Finset.univ.erase k, c k m * ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) m ≤
              (1 / 4 : ℝ) * (1 / 4) := by
            calc ∑ m ∈ Finset.univ.erase k, c k m * ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) m
                ≤ ∑ m ∈ Finset.univ.erase k, c k m * (1 / 4) :=
                  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hle m) (hc_nonneg k m)
              _ = (∑ m ∈ Finset.univ.erase k, c k m) * (1 / 4) := (Finset.sum_mul _ _ _).symm
              _ ≤ (1 / 4 : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_right (hc_row k) (by norm_num)
          linarith [hle k]
        · simp [Pi.single_apply, hji, hji.symm]
      have hmem : ((1 / 4 : ℝ) • Pi.single j (1 : ℝ)) -ᵥ (0 : Fin d → ℝ) ∈
          vectorSpan ℝ (cubeLowerFacet c i) := vsub_mem_vectorSpan ℝ hsingle h0
      rw [vsub_eq_sub, sub_zero] at hmem
      have hscaled := Submodule.smul_mem _ (4 : ℝ) hmem
      rwa [smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul] at hscaled
  have hsurj : Function.Surjective (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) :=
    fun r => ⟨r • Pi.single i (1 : ℝ), by simp [Pi.single_apply]⟩
  have hrange : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
  rw [hrange, (Submodule.topEquiv (R := ℝ) (M := ℝ)).finrank_eq, Module.finrank_self,
    Module.finrank_fin_fun] at hrank
  refine ⟨by rw [heq]; exact isExposedFace_subcubeFace c ∅ (Finset.univ.erase i), ⟨0, h0⟩, hne, ?_⟩
  rw [cubeNormalBody_affineDim c hc_nonneg hc_row]
  dsimp [affineDim]
  rw [hker]
  omega

private lemma cubeUpperFacet_isFacet {d : ℕ} (hd : 2 ≤ d) (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) (i : Fin d) :
    IsFacet (cubeNormalBody c) (cubeUpperFacet c i) := by
  have heq : cubeUpperFacet c i = subcubeFace c {i} Finset.univ := by
    ext x
    constructor
    · rintro ⟨hx, hup⟩
      refine ⟨hx, fun j hj => absurd (Finset.mem_univ j) hj, fun j hj => ?_⟩
      rw [Finset.mem_singleton.mp hj]
      dsimp [upperSlack, upperLin]
      linarith
    · rintro ⟨hx, _, hup⟩
      refine ⟨hx, ?_⟩
      have h0 := hup i (Finset.mem_singleton_self i)
      dsimp [upperSlack, upperLin] at h0
      linarith
  let x₀ : Fin d → ℝ := fun j =>
    if j = i then 1 - ∑ k ∈ Finset.univ.erase i, c i k * (1 / 4 : ℝ) else 1 / 4
  have hx₀_ge : ∀ j, (1 / 4 : ℝ) ≤ x₀ j := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [x₀, ↓reduceIte]
      have hsum : ∑ k ∈ Finset.univ.erase j, c j k * (1 / 4 : ℝ) ≤ (1 / 4) * (1 / 4) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hc_row j) (by norm_num)
      linarith
    · simp [x₀, hji]
  have hx₀_le : ∀ j, x₀ j ≤ 1 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [x₀, ↓reduceIte]
      have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase j, c j k * (1 / 4 : ℝ) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc_nonneg j k) (by norm_num)
      linarith
    · simp only [x₀, hji, ↓reduceIte]; norm_num
  have hx₀_Ui : upperLin c i x₀ = 1 := by
    dsimp [upperLin]
    have hsum : ∑ k ∈ Finset.univ.erase i, c i k * x₀ k =
        ∑ k ∈ Finset.univ.erase i, c i k * (1 / 4 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [x₀, hki]
    rw [hsum]
    simp only [x₀, ↓reduceIte]
    ring
  have hx₀_Uj : ∀ j, j ≠ i → upperLin c j x₀ ≤ 1 / 2 := by
    intro j hji
    dsimp [upperLin]
    have hxj : x₀ j = 1 / 4 := by simp [x₀, hji]
    have hsum : ∑ k ∈ Finset.univ.erase j, c j k * x₀ k ≤ 1 / 4 := by
      calc ∑ k ∈ Finset.univ.erase j, c j k * x₀ k
          ≤ ∑ k ∈ Finset.univ.erase j, c j k * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx₀_le k) (hc_nonneg j k)
        _ = ∑ k ∈ Finset.univ.erase j, c j k := by simp
        _ ≤ 1 / 4 := hc_row j
    linarith
  have hx₀_mem : x₀ ∈ cubeUpperFacet c i := by
    refine ⟨⟨fun j => by linarith [hx₀_ge j], fun j => ?_⟩, hx₀_Ui⟩
    by_cases hji : j = i
    · subst hji; exact le_of_eq hx₀_Ui
    · change upperLin c j x₀ ≤ 1
      linarith [hx₀_Uj j hji]
  have hne : cubeUpperFacet c i ≠ cubeNormalBody c := by
    intro h
    have h0 : (0 : Fin d → ℝ) ∈ cubeNormalBody c := ⟨fun _ => le_rfl, fun _ => by simp⟩
    have h0' : (0 : Fin d → ℝ) ∈ cubeUpperFacet c i := by rw [h]; exact h0
    have := h0'.2
    simp at this
  have hker : vectorSpan ℝ (cubeUpperFacet c i) = LinearMap.ker (upperLin c i) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [vsub_eq_sub, map_sub]
      change upperLin c i x - upperLin c i y = 0
      have h1 : upperLin c i x = 1 := hx.2
      have h2 : upperLin c i y = 1 := hy.2
      linarith
    · intro w hw
      rw [LinearMap.mem_ker] at hw
      let B : ℝ := (∑ j : Fin d, (|w j| + |upperLin c j w|)) + 1
      have hB_pos : 0 < B := by
        have hsum : 0 ≤ ∑ j : Fin d, (|w j| + |upperLin c j w|) :=
          Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      let ε : ℝ := (1 / 4 : ℝ) / B
      have hε_pos : 0 < ε := div_pos (by norm_num) hB_pos
      have hstep : x₀ + ε • w ∈ cubeUpperFacet c i := by
        have hleB : ∀ j : Fin d, |w j| ≤ B ∧ |upperLin c j w| ≤ B := by
          intro j
          have h1 : |w j| + |upperLin c j w| ≤ ∑ k : Fin d, (|w k| + |upperLin c k w|) :=
            Finset.single_le_sum (f := fun k => |w k| + |upperLin c k w|)
              (fun k _ => add_nonneg (abs_nonneg (w k)) (abs_nonneg (upperLin c k w)))
              (Finset.mem_univ j)
          constructor <;> dsimp [B] <;> linarith [abs_nonneg (w j), abs_nonneg (upperLin c j w)]
        have hε_w : ∀ j : Fin d, |ε * w j| ≤ 1 / 4 := by
          intro j
          rw [abs_mul, abs_of_pos hε_pos]
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
          linarith [(hleB j).1]
        have hε_U : ∀ j : Fin d, |ε * upperLin c j w| ≤ 1 / 4 := by
          intro j
          rw [abs_mul, abs_of_pos hε_pos]
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
          linarith [(hleB j).2]
        have hUi : upperLin c i (x₀ + ε • w) = 1 := by
          rw [map_add, map_smul, smul_eq_mul, hx₀_Ui, hw, mul_zero, add_zero]
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, hUi⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [hx₀_ge j, neg_abs_le (ε * w j), hε_w j]
        · by_cases hji : j = i
          · subst hji; exact le_of_eq hUi
          · change upperLin c j (x₀ + ε • w) ≤ 1
            rw [map_add, map_smul, smul_eq_mul]
            linarith [hx₀_Uj j hji, le_abs_self (ε * upperLin c j w), hε_U j]
      have hmem : (x₀ + ε • w) -ᵥ x₀ ∈ vectorSpan ℝ (cubeUpperFacet c i) :=
        vsub_mem_vectorSpan ℝ hstep hx₀_mem
      rw [vsub_eq_sub, add_sub_cancel_left] at hmem
      have hscaled := Submodule.smul_mem _ ε⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul] at hscaled
  have hsurj : Function.Surjective (upperLin c i) := by
    intro r
    refine ⟨r • Pi.single i (1 : ℝ), ?_⟩
    rw [map_smul, smul_eq_mul]
    have h1 : upperLin c i (Pi.single i (1 : ℝ)) = 1 := by
      dsimp [upperLin]
      have hsum : ∑ j ∈ Finset.univ.erase i, c i j * (Pi.single i (1 : ℝ) : Fin d → ℝ) j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [Pi.single_apply, hji, hji.symm]
      rw [hsum, Pi.single_apply, if_pos rfl, add_zero]
    rw [h1, mul_one]
  have hrange : LinearMap.range (upperLin c i) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker (upperLin c i)
  rw [hrange, (Submodule.topEquiv (R := ℝ) (M := ℝ)).finrank_eq, Module.finrank_self,
    Module.finrank_fin_fun] at hrank
  refine ⟨by rw [heq]; exact isExposedFace_subcubeFace c {i} Finset.univ, ⟨x₀, hx₀_mem⟩, hne, ?_⟩
  rw [cubeNormalBody_affineDim c hc_nonneg hc_row]
  dsimp [affineDim]
  rw [hker]
  omega

private lemma cubeLower_disjoint_cubeUpper {d : ℕ} (c : Fin d → Fin d → ℝ)
    (hc_nonneg : ∀ i j, 0 ≤ c i j)
    (hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4) (i : Fin d) :
    Disjoint (cubeLowerFacet c i) (cubeUpperFacet c i) := by
  rw [Set.disjoint_left]
  intro x hlow hup
  have hsub := cubeNormalBody_subset_unitCube c hc_nonneg hlow.1
  have hsum : ∑ j ∈ Finset.univ.erase i, c i j * x j ≤ 1 / 4 := by
    calc ∑ j ∈ Finset.univ.erase i, c i j * x j
        ≤ ∑ j ∈ Finset.univ.erase i, c i j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsub j).2 (hc_nonneg i j)
      _ = ∑ j ∈ Finset.univ.erase i, c i j := by simp
      _ ≤ 1 / 4 := hc_row i
  have hxi : x i = 0 := hlow.2
  have hup_eq : x i + ∑ j ∈ Finset.univ.erase i, c i j * x j = 1 := hup.2
  linarith

/-- Realization of every loopless digraph `R` on `Fin d` (`d ≥ 2`) as a real combinatorial
`d`-cube in normal form `(1)` via `ℓ_∞`-contraction. -/
theorem realize_digraph_as_combinatorial_cube {d : ℕ} (hd : 2 ≤ d)
    (R : Fin d → Fin d → Prop) (hloop : ∀ i, ¬ R i i) :
    ∃ c : Fin d → Fin d → ℝ,
      (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j) ∧
      (∀ i j, arrowOf c i j ↔ R i j) ∧
      IsCombinatorialCube (cubeNormalBody c) ∧
      HasCubeNormalForm (cubeNormalBody c) c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : Fin d → Fin d → ℝ := fun i j => if R i j then (1 : ℝ) / (4 * (d : ℝ)) else 0
  have hc_diag : ∀ i, c i i = 0 := fun i => by simp [c, hloop i]
  have hc_nonneg : ∀ i j, 0 ≤ c i j := fun i j => by dsimp [c]; split_ifs <;> positivity
  have hc_arrow : ∀ i j, arrowOf c i j ↔ R i j := by
    intro i j
    constructor
    · rintro ⟨_, hpos⟩
      by_contra hnr
      simp [c, hnr] at hpos
    · intro hR
      refine ⟨fun h => by subst h; exact hloop i hR, ?_⟩
      simp only [c, hR, ↓reduceIte]
      positivity
  have hc_row : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ (1 : ℝ) / 4 := by
    intro i
    calc ∑ j ∈ Finset.univ.erase i, c i j
        ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) / (4 * (d : ℝ)) :=
          Finset.sum_le_sum fun j _ => by
            dsimp [c]; split_ifs
            · exact le_rfl
            · positivity
      _ ≤ ∑ _j : Fin d, (1 : ℝ) / (4 * (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun _ _ _ => by positivity
      _ = (d : ℝ) * ((1 : ℝ) / (4 * (d : ℝ))) := by simp
      _ = 1 / 4 := by have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos; field_simp
  have hpoly : IsPolytope (cubeNormalBody c) := by
    refine ⟨Finset.univ.image (cubeVert hd c hc_nonneg hc_row), ?_⟩
    rw [cubeNormalBody_eq_convexHull_range hd c hc_nonneg hc_row]
    congr 1
    ext x
    simp
  have hcb : IsConvexBody (cubeNormalBody c) := cubeNormalBody_isConvexBody c hc_nonneg hc_row
  have hcube0 : cubeNormalBody (fun (_ _ : Fin d) => (0 : ℝ)) = unitCube d := by
    ext x
    simp [cubeNormalBody, unitCube, Set.mem_Icc, forall_and]
  have hcomb : IsCombinatorialCube (cubeNormalBody c) := by
    refine ⟨hpoly, hcb, ?_⟩
    rw [← hcube0]
    exact ⟨(exposedFaceOrderIso hd c hc_nonneg hc_row).trans
      (exposedFaceOrderIso hd (fun _ _ => 0) (fun _ _ => le_rfl)
        (fun _ => by rw [Finset.sum_const_zero]; norm_num)).symm⟩
  have hnf : HasCubeNormalForm (cubeNormalBody c) c :=
    ⟨hc_diag, hc_nonneg, AffineEquiv.refl ℝ (Fin d → ℝ), by simp, fun i =>
      ⟨cubeLowerFacet_isFacet hd c hc_nonneg hc_row i,
       cubeUpperFacet_isFacet hd c hc_nonneg hc_row i,
       cubeLower_disjoint_cubeUpper c hc_nonneg hc_row i⟩⟩
  exact ⟨c, hc_diag, hc_nonneg, hc_arrow, hcomb, hnf⟩

end CubeIllumination
