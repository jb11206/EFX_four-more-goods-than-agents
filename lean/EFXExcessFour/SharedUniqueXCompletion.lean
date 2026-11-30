module

public import EFXExcessFour.SharedUniqueXPaths

/-! The complete two-detached-suffix menu for a unique anchor and opposite x. -/

@[expose] public section

namespace EFXExcessFour

theorem accepts_indexed_with_exception
    {Agent Good : Type*} [DecidableEq Good] {k : ℕ}
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (blocks : Fin k → Finset Good) (tails : Finset Good) (exception : Fin k)
    (hshape : ∀ j, j ≠ exception →
      (∃ g, blocks j = {g}) ∨ (blocks j).card ≤ 2 ∧ blocks j ⊆ tails)
    (i : Agent) (D : Finset Good)
    (hspecial : ∀ g ∈ blocks exception,
      value v i ((blocks exception).erase g) ≤ value v i D)
    (hcover : ∀ g ∈ tails, v i g ≤ value v i D) : AcceptsIndexed v i D blocks := by
  intro j g hg
  by_cases hj : j = exception
  · subst j
    exact hspecial g hg
  · rcases hshape j hj with ⟨z, hz⟩ | ⟨hcard, hsub⟩
    · have heq : g = z := by simpa only [hz, Finset.mem_singleton] using hg
      subst g
      simpa only [hz, Finset.erase_singleton, value_empty] using value_nonnegative v hv i D
    · exact deletion_bound_card_le_two v i (blocks j) (value v i D)
        (value_nonnegative v hv i D) hcard (fun u hu => hcover u (hsub hu)) g hg

theorem SharedEntryData.unique_anchor_triple_cut_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (i : Fin n) (hi : data.InCut i) :
    ∀ g ∈ insert profile.alpha (X profile.c),
      value v i ((insert profile.alpha (X profile.c)).erase g) < data.threshold i := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have had : profile.alpha ≠ profile.d := by aesop
  have hae : profile.alpha ≠ profile.e := by aesop
  have hTcard : (insert profile.alpha (X profile.c)).card = 3 := by
    rw [profile.bundle_c]
    simp [had, hae, profile.pair_c_ne]
  intro g hg
  have hcard : ((insert profile.alpha (X profile.c)).erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, hTcard]
  exact data.unique_anchor_pair_cut_bound hv hXd hXe hmax hunique _
    (by rw [profile.bundle_c]; exact Finset.erase_subset _ _) hcard i hi

theorem ThreePairProfile.unique_x_final_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    ({h} : Finset Good) ∪ {r} ∪ insert profile.alpha (X profile.c) ∪
      {p, profile.y} ∪ {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({h} : Finset Good), {r}, insert profile.alpha (X profile.c),
        {p, profile.y}, {profile.x, profile.beta}] k)
        (![({h} : Finset Good), {r}, insert profile.alpha (X profile.c),
        {p, profile.y}, {profile.x, profile.beta}] l)) := by
  constructor
  · ext g
    simp only [profile.bundle_c, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
    rw [profile.bundle_c]
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop

/-- Complete EFX for the unique-anchor opposite-x case. The old anchor
path is not used as an additional allocation: only the original r and h
detached suffixes are shifted, with s receiving Q and c receiving C+alpha. -/
theorem shared_unique_anchor_opposite_x_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.x}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  have hold := shared_unique_x_old_triple_bound v hv X hXd hXe hmax p profile data hnone hunique
    w hcW hnaW hgainW
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  obtain ⟨_, hmaxP, _⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  have hsCut := data.s_in_cut hv hXd hXe hmax hnone
  obtain ⟨hthresholdS, _⟩ := data.later_threshold hv hXd hXe hmax data.s hsCut
    (data.q_lt_s hv hXd hXe hmax hnone)
  have htripleS := data.unique_anchor_triple_cut_bound hv hXd hXe hmax hunique data.s hsCut
  rw [hthresholdS, hmaxP] at htripleS
  have htripleB := data.unique_anchor_triple_cut_bound hv hXd hXe hmax hunique
    profile.b Relation.ReflTransGen.refl
  have hthresholdB : data.threshold profile.b = profile.coreMaximum v profile.b := by
    simp [SharedEntryData.threshold, priorityThreshold, not_lt_of_ge data.q_before_b.le]
  rw [hthresholdB] at htripleB
  have hmaxB := (profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b
  obtain ⟨hpart, hdisj⟩ := profile.unique_x_final_geometry data.r data.h
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  let blocks : Fin 5 → Finset Good :=
    ![{data.h}, {data.r}, insert profile.alpha (X profile.c), {p, profile.y},
      {profile.x, profile.beta}]
  have hstock : ∀ k, blocks k ⊆ profile.core ∪ {data.r, data.h} := by
    have hstockAll : Finset.univ.biUnion blocks = profile.core ∪ {data.r, data.h} := by
      rw [biUnion_fin_five]
      exact hpart
    intro k g hg
    rw [← hstockAll]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  have hshape : ∀ k, k ≠ (2 : Fin 5) →
      (∃ g, blocks k = {g}) ∨ (blocks k).card ≤ 2 ∧ blocks k ⊆ profile.core := by
    intro k hk
    fin_cases k
    · exact Or.inl ⟨data.h, rfl⟩
    · exact Or.inl ⟨data.r, rfl⟩
    · exact (hk rfl).elim
    · exact small_pair_tail_shape _ p profile.y
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact small_pair_tail_shape _ profile.x profile.beta
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hsafe : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ data.s → i ≠ data.j →
      ∀ k g, g ∈ blocks k → value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i _ _ hic _ _
    exact accepts_indexed_with_exception v hnonneg blocks profile.core 2 hshape i (X i)
      (hold i hic) (profile.core_individual_bound v hv hXd hXe hmax i)
  have hSCore : ∀ g ∈ profile.core, v data.s g ≤ value v data.s {p, profile.y} := by
    intro g hg
    have hgP := profile.individual_le_coreMaximum v data.s g hg
    rw [hmaxP] at hgP
    exact hgP.trans (individual_le_pair_left v hnonneg data.s p profile.y)
  have haccept : ∀ k : Fin 5,
      AcceptsIndexed v (![profile.a, profile.b, profile.c, data.s, data.j] k) (blocks k) blocks := by
    intro k
    fin_cases k
    · apply accepts_indexed_with_exception v hnonneg blocks profile.core 2 hshape profile.a {data.h}
      · intro g hg
        change value v profile.a ((insert profile.alpha (X profile.c)).erase g) ≤
          value v profile.a {data.h}
        rw [value_singleton]
        exact (hold profile.a profile.ac g hg).trans data.gain_h_a.le
      · intro g hg
        simpa only [value_singleton] using
          (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans data.gain_h_a.le
    · apply accepts_indexed_with_exception v hnonneg blocks profile.core 2 hshape profile.b {data.r}
      · intro g hg
        change value v profile.b ((insert profile.alpha (X profile.c)).erase g) ≤
          value v profile.b {data.r}
        rw [value_singleton]
        exact ((htripleB g hg).trans_le hmaxB).le.trans hrB.le
      · intro g hg
        simpa only [value_singleton] using (data.favourite_b g hg).trans hrB.le
    · apply accepts_indexed_with_exception v hnonneg blocks profile.core 2 hshape profile.c
        (insert profile.alpha (X profile.c))
      · intro g _
        exact value_mono v hnonneg profile.c (Finset.erase_subset g _)
      · intro g hg
        exact (profile.core_individual_bound v hv hXd hXe hmax profile.c g hg).trans
          (value_mono v hnonneg profile.c (Finset.subset_insert _ _))
    · exact accepts_indexed_with_exception v hnonneg blocks profile.core 2 hshape data.s {p, profile.y}
        (fun g hg => (htripleS g hg).le.trans
          (individual_le_pair_left v hnonneg data.s p profile.y)) hSCore
    · exact accepts_indexed_with_exception v hnonneg blocks profile.core 2 hshape data.j
        {profile.x, profile.beta}
        (fun g hg => (hold data.j data.j_not_source.2.2 g hg).trans data.gain_j.le)
        (fun g hg => (profile.core_individual_bound v hv hXd hXe hmax data.j g hg).trans data.gain_j.le)
  obtain ⟨Y, hYd, hYe, hcomplete, _⟩ := two_detached_suffix_menu v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s data.j data.r data.h
    data.r_singleton data.h_singleton data.rVertices data.hVertices data.rPath data.hPath
    data.paths_disjoint {data.h} {data.r} (insert profile.alpha (X profile.c))
    {p, profile.y} {profile.x, profile.beta} hstock hdisj hsafe haccept
  exact hnone ⟨Y, hYd, hcomplete hpart, hYe⟩

end EFXExcessFour

#print axioms EFXExcessFour.shared_unique_anchor_opposite_x_completion
