module

public import EFXExcessFour.SharedSupportedTests

/-! The actual original residual-triple menu and an old nonsource obstruction. -/

@[expose] public section

namespace EFXExcessFour

theorem five_blocks_swap_first_third {Good : Type*} (A B C D E : Finset Good)
    (h : ∀ i j : Fin 5, i ≠ j → Disjoint (![A, B, C, D, E] i) (![A, B, C, D, E] j)) :
    ∀ i j : Fin 5, i ≠ j → Disjoint (![C, B, A, D, E] i) (![C, B, A, D, E] j) := by
  exact five_blocks_pairwise C B A D E
    (h 2 1 (by decide)) (h 2 0 (by decide)) (h 2 3 (by decide)) (h 2 4 (by decide))
    (h 1 0 (by decide)) (h 1 3 (by decide)) (h 1 4 (by decide))
    (h 0 3 (by decide)) (h 0 4 (by decide)) (h 3 4 (by decide))

theorem shared_original_triple_source_a_test
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (P : Finset Good) (hPT : P ⊆ {profile.alpha, profile.y, profile.e}) (hPcard : P.card = 2) :
    value v profile.a P < v profile.a data.r := by
  apply lt_of_not_ge
  intro hlarge
  have hnonneg := positive_nonnegative v hv
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hay : profile.alpha ≠ profile.y := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have hTcard : ({profile.alpha, profile.y, profile.e} : Finset Good).card = 3 := by
    simp [hay, hae, hye]
  have hdiff : (({profile.alpha, profile.y, profile.e} : Finset Good) \ P).card = 1 := by
    rw [Finset.card_sdiff_of_subset hPT, hTcard, hPcard]
  obtain ⟨w, hdiff⟩ := Finset.card_eq_one.mp hdiff
  have hwDiff : w ∈ ({profile.alpha, profile.y, profile.e} : Finset Good) \ P := by simp [hdiff]
  have hwT := (Finset.mem_sdiff.mp hwDiff).1
  have hwP := (Finset.mem_sdiff.mp hwDiff).2
  have hresidual : P ∪ {w} = {profile.alpha, profile.y, profile.e} := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hPT
  obtain ⟨hQJ, hQT, hJT, _hQK, hJK, hTK⟩ := profile.shared_residual_geometry
  have hpartition : ({profile.alpha, profile.y, profile.e} : Finset Good) ∪ {p, profile.d} ∪
      {profile.x, profile.beta} = profile.core := by
    ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨hpart, hdisj⟩ := five_block_residual_geometry profile.core
    {profile.alpha, profile.y, profile.e} {p, profile.d} {profile.x, profile.beta} P
    data.r data.h w hpartition hQT.symm hJT.symm hQJ hPT hresidual hwP
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  have hpart' : P ∪ {data.r, w} ∪ {data.h} ∪ {p, profile.d} ∪ {profile.x, profile.beta} =
      profile.core ∪ {data.r, data.h} := by
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hpart
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  apply hnone
  refine shared_h_supported_small_completion v hv X hXd hXe hmax p profile data
    data.j data.hPath.reachable {profile.x, profile.beta} Finset.card_le_two hJK data.gain_j
    P {data.r, w} {data.h} hpart' (five_blocks_swap_first_third _ _ _ _ _ hdisj)
    (Or.inr ⟨hPcard.le, (hPT.trans hTK).trans Finset.subset_union_left⟩)
    (small_pair_tail_shape _ data.r w (by simp) (Finset.mem_union_left _ (hTK hwT)))
    (Or.inl ⟨data.h, rfl⟩) ?_ ?_ ?_
  · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.a P data.r
      (data.gain_r_a.le.trans hlarge) hlarge
  · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r w
    exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, w} data.r
      (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
        (hrB.le.trans hrOwn)) hrOwn
  · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {data.h} data.r
      (by simpa only [value_singleton] using data.gain_h_c.le)
      (by simpa only [value_singleton] using
        (data.private_r profile.c profile.ac.symm).trans data.gain_h_c.le)

theorem ThreePairProfile.shared_original_triple_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    ({r} : Finset Good) ∪ {profile.alpha, profile.y, profile.e} ∪ {h} ∪
      {p, profile.d} ∪ {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({r} : Finset Good), {profile.alpha, profile.y, profile.e}, {h},
        {p, profile.d}, {profile.x, profile.beta}] k)
        (![({r} : Finset Good), {profile.alpha, profile.y, profile.e}, {h},
        {p, profile.d}, {profile.x, profile.beta}] l)) := by
  constructor
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop

set_option maxHeartbeats 800000 in
/-- A complete physical original-triple assignment would be EFX if no
old nonsource preferred a residual deletion. The source comparisons are
derived by complete tests; no original source guard is counted as the
ordinary obstruction. This existence argument needs no ranking at s. -/
theorem exists_shared_original_residual_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ (i : Fin n) (D : Finset Good), i ≠ profile.a ∧ i ≠ profile.b ∧ i ≠ profile.c ∧
      D ⊆ ({profile.alpha, profile.y, profile.e} : Finset Good) ∧ D.card = 2 ∧
      value v i (X i) < value v i D := by
  classical
  by_contra hnot
  have hnonneg := positive_nonnegative v hv
  let T : Finset Good := {profile.alpha, profile.y, profile.e}
  let P : Finset Good := {p, profile.d}
  let J : Finset Good := {profile.x, profile.beta}
  let blocks : Fin 5 → Finset Good := ![{data.r}, T, {data.h}, P, J]
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hay : profile.alpha ≠ profile.y := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have hTcard : T.card = 3 := by simp [T, hay, hae, hye]
  have hdelCard (g : Good) (hg : g ∈ T) : (T.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, hTcard]
  have hOld (i : Fin n) (hia : i ≠ profile.a) (hib : i ≠ profile.b) (hic : i ≠ profile.c) :
      ∀ g ∈ T, value v i (T.erase g) ≤ value v i (X i) := by
    intro g hg
    apply le_of_not_gt
    intro hgain
    exact hnot ⟨i, T.erase g, hia, hib, hic, Finset.erase_subset g T, hdelCard g hg, hgain⟩
  obtain ⟨hpart, hdisj⟩ := profile.shared_original_triple_geometry data.r data.h
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  have hstock : ∀ k, blocks k ⊆ profile.core ∪ {data.r, data.h} := by
    have hpart' : Finset.univ.biUnion blocks = profile.core ∪ {data.r, data.h} := by
      rw [biUnion_fin_five]
      exact hpart
    intro k g hg
    rw [← hpart']
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  have hPK : P ⊆ profile.core := profile.shared_residual_geometry.2.2.2.1
  have hJK : J ⊆ profile.core := profile.shared_residual_geometry.2.2.2.2.1
  have accept (i : Fin n) (D : Finset Good)
      (hTD : ∀ g ∈ T, value v i (T.erase g) ≤ value v i D)
      (hcore : ∀ g ∈ profile.core, v i g ≤ value v i D) : AcceptsIndexed v i D blocks := by
    intro k g hg
    fin_cases k
    · change g ∈ ({data.r} : Finset Good) at hg
      have heq := Finset.mem_singleton.mp hg
      subst g
      change value v i (({data.r} : Finset Good).erase data.r) ≤ value v i D
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i D
    · exact hTD g hg
    · change g ∈ ({data.h} : Finset Good) at hg
      have heq := Finset.mem_singleton.mp hg
      subst g
      change value v i (({data.h} : Finset Good).erase data.h) ≤ value v i D
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i D
    · exact deletion_bound_card_le_two v i P _ (value_nonnegative v hnonneg i D)
        Finset.card_le_two (fun z hz => hcore z (hPK hz)) g hg
    · exact deletion_bound_card_le_two v i J _ (value_nonnegative v hnonneg i D)
        Finset.card_le_two (fun z hz => hcore z (hJK hz)) g hg
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ data.s → i ≠ data.j → ∀ k g, g ∈ blocks k →
        value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i hia hib hic _ _
    exact accept i (X i) (hOld i hia hib hic) (profile.core_individual_bound v hv hXd hXe hmax i)
  have haccept : ∀ k : Fin 5,
      AcceptsIndexed v (![profile.a, profile.b, profile.c, data.s, data.j] k) (blocks k) blocks := by
    intro k
    fin_cases k
    · apply accept profile.a {data.r}
      · intro g hg
        have h := shared_original_triple_source_a_test v hv X hXd hXe hmax p profile data hnone
          (T.erase g) (Finset.erase_subset g T) (hdelCard g hg)
        simpa only [value_singleton] using h.le
      · intro g hg
        simpa only [value_singleton] using
          (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans data.gain_r_a.le
    · apply accept profile.b T
      · intro g _
        exact value_mono v hnonneg profile.b (Finset.erase_subset g T)
      · intro g hg
        have hyT : v profile.b profile.y ≤ value v profile.b T := by
          simpa only [value_singleton] using value_mono v hnonneg profile.b
            (show ({profile.y} : Finset Good) ⊆ T by simp [T])
        exact (data.favourite_b g hg).trans hyT
    · apply accept profile.c {data.h}
      · intro g hg
        have h := shared_original_triple_source_test v hv X hXd hXe hmax p profile data hnone
          (T.erase g) (Finset.erase_subset g T) (hdelCard g hg)
        have hthreshold : max (profile.coreMaximum v profile.c) (v profile.c data.r) ≤
            value v profile.c (X profile.c) := max_le
          (profile.coreMaximum_le_old v hv hXd hXe hmax profile.c)
          (data.private_r profile.c profile.ac.symm)
        simpa only [value_singleton] using (h.le.trans hthreshold).trans data.gain_h_c.le
      · intro g hg
        simpa only [value_singleton] using
          (profile.core_individual_bound v hv hXd hXe hmax profile.c g hg).trans data.gain_h_c.le
    · exact accept data.s P
        (fun g hg => (hOld data.s data.s_not_source.1 data.s_not_source.2.1 data.s_not_source.2.2 g hg).trans
          data.gain_s.le)
        (fun g hg => (profile.core_individual_bound v hv hXd hXe hmax data.s g hg).trans data.gain_s.le)
    · exact accept data.j J
        (fun g hg => (hOld data.j data.j_not_source.1 data.j_not_source.2.1 data.j_not_source.2.2 g hg).trans
          data.gain_j.le)
        (fun g hg => (profile.core_individual_bound v hv hXd hXe hmax data.j g hg).trans data.gain_j.le)
  obtain ⟨Y, hYd, hYe, hcomplete, _⟩ := two_detached_suffix_menu v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s data.j data.r data.h
    data.r_singleton data.h_singleton data.rVertices data.hVertices data.rPath data.hPath
    data.paths_disjoint {data.r} T {data.h} P J hstock hdisj hremaining haccept
  exact hnone ⟨Y, hYd, hcomplete hpart, hYe⟩

end EFXExcessFour

#print axioms EFXExcessFour.shared_original_triple_source_a_test
#print axioms EFXExcessFour.exists_shared_original_residual_guard
