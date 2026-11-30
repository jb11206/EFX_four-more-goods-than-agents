module

public import EFXExcessFour.SharedOppositeTests

/-! The three actual source tests for an h-supported residual pair. -/

@[expose] public section

namespace EFXExcessFour

theorem five_blocks_cyclic_sources {Good : Type*} (A B C D E : Finset Good)
    (h : ∀ i j : Fin 5, i ≠ j → Disjoint (![A, B, C, D, E] i) (![A, B, C, D, E] j)) :
    ∀ i j : Fin 5, i ≠ j → Disjoint (![C, A, B, D, E] i) (![C, A, B, D, E] j) := by
  exact five_blocks_pairwise C A B D E
    (h 2 0 (by decide)) (h 2 1 (by decide)) (h 2 3 (by decide)) (h 2 4 (by decide))
    (h 0 1 (by decide)) (h 0 3 (by decide)) (h 0 4 (by decide))
    (h 1 3 (by decide)) (h 1 4 (by decide)) (h 3 4 (by decide))

set_option maxHeartbeats 600000 in
/-- A residual pair large enough to cover h at a yields the complete
physical menu a:P, b:r, c:{h,w}, s:{p,d}, t:I. Only h is an old pair tail. -/
theorem shared_h_residual_source_a_test
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (I K : Finset Good) (hIcard : I.card ≤ 2)
    (hgainI : value v t (X t) < value v t I)
    (hpartition : K ∪ {p, profile.d} ∪ I = profile.core)
    (hKP : Disjoint K ({p, profile.d} : Finset Good)) (hKI : Disjoint K I)
    (hPI : Disjoint ({p, profile.d} : Finset Good) I) (hKcard : K.card = 3)
    (P : Finset Good) (hPK : P ⊆ K) (hPcard : P.card = 2) :
    value v profile.a P < v profile.a data.h := by
  apply lt_of_not_ge
  intro hlarge
  have hnonneg := positive_nonnegative v hv
  have hdiff : (K \ P).card = 1 := by
    rw [Finset.card_sdiff_of_subset hPK, hKcard, hPcard]
  obtain ⟨w, hdiff⟩ := Finset.card_eq_one.mp hdiff
  have hwDiff : w ∈ K \ P := by simp [hdiff]
  have hwK := (Finset.mem_sdiff.mp hwDiff).1
  have hwP := (Finset.mem_sdiff.mp hwDiff).2
  have hresidual : P ∪ {w} = K := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hPK
  have hKK : K ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIK : I ⊆ profile.core := by rw [← hpartition]; exact Finset.subset_union_right
  obtain ⟨hpart, hdisj⟩ := five_block_residual_geometry profile.core K {p, profile.d} I P
    data.h data.r w hpartition hKP hKI hPI hPK hresidual hwP
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (data.goods_distinct hXd).symm
  have hpart' : P ∪ {data.r} ∪ {data.h, w} ∪ {p, profile.d} ∪ I =
      profile.core ∪ {data.r, data.h} := by
    rw [Finset.pair_comm data.h data.r] at hpart
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hpart
  have hdisj' := five_blocks_cyclic_sources _ _ _ _ _ hdisj
  obtain ⟨right, path⟩ := exists_simple_directed_path (Envy v X) ht
  have hpaths := data.h_supported_path_disjoint_r t right path
  have htSource := data.h_supported_not_source t ht
  have hhB := data.h_low_at_b hv hXd hXe hmax
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have hshape : ∀ z : Fin 5,
      (∃ g, (![P, {data.r}, {data.h, w}, {p, profile.d}, I] z) = {g}) ∨
      (![P, {data.r}, {data.h, w}, {p, profile.d}, I] z).card ≤ 2 ∧
      (![P, {data.r}, {data.h, w}, {p, profile.d}, I] z) ⊆ profile.core ∪ {data.h} := by
    intro z
    fin_cases z
    · exact Or.inr ⟨hPcard.le, (hPK.trans hKK).trans Finset.subset_union_left⟩
    · exact Or.inl ⟨data.r, rfl⟩
    · exact small_pair_tail_shape _ data.h w (by simp) (Finset.mem_union_left _ (hKK hwK))
    · exact small_pair_tail_shape _ p profile.d
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact Or.inr ⟨hIcard, hIK.trans Finset.subset_union_left⟩
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ data.s → i ≠ t → ∀ g ∈ profile.core ∪ {data.h}, v i g ≤ value v i (X i) := by
    intro i hia _ hic _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile i (X i) data.h le_rfl
      (data.shared_h i hia hic)
  have hcover : ∀ z : Fin 5, ∀ g ∈ profile.core ∪ {data.h},
      v (![profile.a, profile.b, profile.c, data.s, t] z) g ≤
        value v (![profile.a, profile.b, profile.c, data.s, t] z)
          (![P, {data.r}, {data.h, w}, {p, profile.d}, I] z) := by
    intro z
    fin_cases z
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.a P data.h
        (data.gain_h_a.le.trans hlarge) hlarge
    · exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r} data.h
        (by simpa only [value_singleton] using
          ((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans hrB.le)
        (by simpa only [value_singleton] using (hhB.trans hrB).le)
    · have hhOwn := individual_le_pair_left v hnonneg profile.c data.h w
      exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {data.h, w} data.h
        (data.gain_h_c.le.trans hhOwn) hhOwn
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.s {p, profile.d} data.h
        data.gain_s.le ((data.shared_h data.s data.s_not_source.1 data.s_not_source.2.2).trans
          data.gain_s.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile t I data.h hgainI.le
        ((data.shared_h t htSource.1 htSource.2.2).trans hgainI.le)
  exact hnone (two_detached_small_menu_completion v hnonneg X hXd p profile data.source_a
    data.source_b data.source_c data.entryR data.entryH data.s t data.r data.h
    data.r_singleton data.h_singleton data.rVertices right data.rPath path hpaths
    P {data.r} {data.h, w} {p, profile.d} I (profile.core ∪ {data.h})
    hpart' hdisj' hshape hremaining hcover)

theorem shared_h_residual_source_c_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (I K : Finset Good) (hIcard : I.card ≤ 2) (hgainI : value v t (X t) < value v t I)
    (hpartition : K ∪ {p, profile.d} ∪ I = profile.core)
    (hKP : Disjoint K ({p, profile.d} : Finset Good)) (hKI : Disjoint K I)
    (hPI : Disjoint ({p, profile.d} : Finset Good) I) (hKcard : K.card = 3)
    (hattain : profile.coreMaximum v profile.c ≤
      max (value v profile.c {p, profile.d}) (v profile.c data.r))
    (P : Finset Good) (hPK : P ⊆ K) (hPcard : P.card = 2) :
    value v profile.c P < max (value v profile.c {p, profile.d}) (v profile.c data.r) := by
  exact (shared_h_residual_source_test v hv X hXd hXe hmax p profile data hnone
    t ht I K hIcard hgainI hpartition hKP hKI hPI hKcard P hPK hPcard).trans_le
    (max_le hattain (le_max_right _ _))

theorem SharedEntryData.threshold_le_old
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) : data.threshold i ≤ value v i (X i) :=
  priorityThreshold_le_old v X (profile.coreMaximum v) data.q
    (profile.coreMaximum_le_old v hv hXd hXe hmax) i

theorem SharedEntryData.threshold_at_b
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile) :
    data.threshold profile.b = v profile.b profile.y := by
  have hmax : profile.coreMaximum v profile.b = v profile.b profile.y :=
    le_antisymm ((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b)
      (profile.individual_le_coreMaximum v profile.b profile.y (by simp [ThreePairProfile.core]))
  simp [threshold, priorityThreshold, not_lt_of_ge data.q_before_b.le, hmax]

theorem shared_supported_source_b_bound
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (data : SharedEntryData v X p profile)
    (K : Finset Good)
    (hcut : ∀ i, data.InCut i → ∀ P ⊆ K, P.card = 2 → value v i P < data.threshold i)
    (P : Finset Good) (hPK : P ⊆ K) (hPcard : P.card = 2) :
    value v profile.b P < v profile.b profile.y := by
  have h := hcut profile.b Relation.ReflTransGen.refl P hPK hPcard
  simpa only [data.threshold_at_b] using h

theorem SharedEntryData.base_residual_cut_bound
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) (hi : data.InCut i) (P : Finset Good)
    (hP : P ⊆ {profile.x, profile.alpha, profile.beta}) (hcard : P.card = 2) :
    value v i P < data.threshold i := by
  obtain ⟨g, h, _hne, hpair⟩ := Finset.card_eq_two.mp hcard
  rw [hpair] at hP ⊢
  exact (original_cut_pool_bounds v hv X hXd hXe hmax p profile data.source_b data.source_c
    data.q data.anchorVertices data.anchorPath data.gain_q i hi).2
    g (hP (by simp)) h (hP (by simp))

set_option maxHeartbeats 600000 in
/-- A hypothetical h-supported y/e preference supplies an attainable
source-c utility. The proof uses two separate complete source tests,
never a simultaneous assignment of the overlapping pairs J and {y,e}. -/
theorem shared_y_e_attainable_source
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (hgain : value v t (X t) < value v t {profile.y, profile.e}) :
    profile.coreMaximum v profile.c ≤
      max (value v profile.c {p, profile.d}) (v profile.c data.r) := by
  apply le_of_not_gt
  intro hsmall
  have hnonneg := positive_nonnegative v hv
  have hrSmall := (le_max_right (value v profile.c {p, profile.d}) (v profile.c data.r)).trans_lt hsmall
  have hthreshold : max (profile.coreMaximum v profile.c) (v profile.c data.r) =
      profile.coreMaximum v profile.c := max_eq_left hrSmall.le
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hxa : profile.x ≠ profile.alpha := by tauto
  have hxb : profile.x ≠ profile.beta := by tauto
  have hab : profile.alpha ≠ profile.beta := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have htest (P : Finset Good) (hP : P ⊆ {profile.x, profile.alpha, profile.beta})
      (hPcard : P.card = 2) : value v profile.c P < profile.coreMaximum v profile.c := by
    have h := shared_h_residual_source_test v hv X hXd hXe hmax p profile data hnone
      t ht {profile.y, profile.e} {profile.x, profile.alpha, profile.beta}
      Finset.card_le_two hgain
    have hpart : ({profile.x, profile.alpha, profile.beta} : Finset Good) ∪ {p, profile.d} ∪
        {profile.y, profile.e} = profile.core := by
      ext g
      simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hdisj₁ : Disjoint ({profile.x, profile.alpha, profile.beta} : Finset Good) {p, profile.d} := by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
    have hdisj₂ : Disjoint ({profile.x, profile.alpha, profile.beta} : Finset Good) {profile.y, profile.e} := by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
    have hdisj₃ : Disjoint ({p, profile.d} : Finset Good) {profile.y, profile.e} := by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
    have hbound := h hpart hdisj₁ hdisj₂ hdisj₃ (by simp [hxa, hxb, hab]) P hP hPcard
    simpa only [hthreshold] using hbound
  have hxaBound := htest {profile.x, profile.alpha}
    (by intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢; tauto)
    (by simp [hxa])
  have hxbBound := htest {profile.x, profile.beta}
    (by intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢; tauto)
    (by simp [hxb])
  have hyeBound := shared_original_triple_source_test v hv X hXd hXe hmax p profile data hnone
    {profile.y, profile.e} (by intro g hg; exact Finset.mem_insert_of_mem hg) (by simp [hye])
  rw [hthreshold] at hyeBound
  have hPD : value v profile.c {p, profile.d} < profile.coreMaximum v profile.c :=
    (le_max_left _ _).trans_lt hsmall
  have hp := (individual_le_pair_left v hnonneg profile.c p profile.d).trans_lt hPD
  have hd : v profile.c profile.d < profile.coreMaximum v profile.c := by
    have h := individual_le_pair_left v hnonneg profile.c profile.d p
    rw [Finset.pair_comm] at h
    exact h.trans_lt hPD
  have hx := (individual_le_pair_left v hnonneg profile.c profile.x profile.alpha).trans_lt hxaBound
  have ha : v profile.c profile.alpha < profile.coreMaximum v profile.c := by
    have h := individual_le_pair_left v hnonneg profile.c profile.alpha profile.x
    rw [Finset.pair_comm] at h
    exact h.trans_lt hxaBound
  have hb : v profile.c profile.beta < profile.coreMaximum v profile.c := by
    have h := individual_le_pair_left v hnonneg profile.c profile.beta profile.x
    rw [Finset.pair_comm] at h
    exact h.trans_lt hxbBound
  have hy := (individual_le_pair_left v hnonneg profile.c profile.y profile.e).trans_lt hyeBound
  have he : v profile.c profile.e < profile.coreMaximum v profile.c := by
    have h := individual_le_pair_left v hnonneg profile.c profile.e profile.y
    rw [Finset.pair_comm] at h
    exact h.trans_lt hyeBound
  have hself : profile.coreMaximum v profile.c < profile.coreMaximum v profile.c :=
    max_lt_iff.mpr ⟨hp, max_lt_iff.mpr ⟨hx, max_lt_iff.mpr ⟨ha,
      max_lt_iff.mpr ⟨hy, max_lt_iff.mpr ⟨hb, max_lt_iff.mpr ⟨hd, he⟩⟩⟩⟩⟩⟩
  exact lt_irrefl _ hself

end EFXExcessFour

#print axioms EFXExcessFour.shared_h_residual_source_a_test
#print axioms EFXExcessFour.shared_y_e_attainable_source
