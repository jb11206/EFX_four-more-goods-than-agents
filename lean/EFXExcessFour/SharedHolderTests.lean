module

public import EFXExcessFour.SharedEntryCut

/-!
# Complete tests at the shared-entry holder and source b

Every test uses the two fixed old detached suffixes. Only the old private
good r appears in a pair outside the core; the shared good h is a singleton.
The strengthened inequalities are derived from complete allocations.
-/

@[expose] public section

namespace EFXExcessFour

theorem small_pair_tail_shape {Good : Type*} [DecidableEq Good]
    (tails : Finset Good) (u z : Good) (hu : u ∈ tails) (hz : z ∈ tails) :
    (∃ g, ({u, z} : Finset Good) = {g}) ∨
      ({u, z} : Finset Good).card ≤ 2 ∧ ({u, z} : Finset Good) ⊆ tails :=
  Or.inr ⟨Finset.card_le_two,
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hz⟩⟩

theorem cover_core_and_entry_of_coreMaximum
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (i : Fin n) (D : Finset Good) (r : Good)
    (hcore : profile.coreMaximum v i ≤ value v i D) (hr : v i r ≤ value v i D) :
    ∀ g ∈ profile.core ∪ {r}, v i g ≤ value v i D := by
  intro g hg
  rcases Finset.mem_union.mp hg with hgK | hgr
  · exact (profile.individual_le_coreMaximum v i g hgK).trans hcore
  · have heq := Finset.mem_singleton.mp hgr
    subst g
    exact hr

/-- The retained rows and preferred J holder are checked once for all
fixed-suffix tests with r as the only exposed old pair tail. -/
theorem shared_fixed_r_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile) (A B C P : Finset Good)
    (hpartition : A ∪ B ∪ C ∪ P ∪ {profile.x, profile.beta} =
      profile.core ∪ {data.r, data.h})
    (hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![A, B, C, P, {profile.x, profile.beta}] k)
        (![A, B, C, P, {profile.x, profile.beta}] l))
    (hshapeA : (∃ g, A = {g}) ∨ A.card ≤ 2 ∧ A ⊆ profile.core ∪ {data.r})
    (hshapeB : (∃ g, B = {g}) ∨ B.card ≤ 2 ∧ B ⊆ profile.core ∪ {data.r})
    (hshapeC : (∃ g, C = {g}) ∨ C.card ≤ 2 ∧ C ⊆ profile.core ∪ {data.r})
    (hshapeP : (∃ g, P = {g}) ∨ P.card ≤ 2 ∧ P ⊆ profile.core ∪ {data.r})
    (hcoverA : ∀ g ∈ profile.core ∪ {data.r}, v profile.a g ≤ value v profile.a A)
    (hcoverB : ∀ g ∈ profile.core ∪ {data.r}, v profile.b g ≤ value v profile.b B)
    (hcoverC : ∀ g ∈ profile.core ∪ {data.r}, v profile.c g ≤ value v profile.c C)
    (hcoverP : ∀ g ∈ profile.core ∪ {data.r}, v data.s g ≤ value v data.s P) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hshape : ∀ k : Fin 5,
      (∃ g, (![A, B, C, P, {profile.x, profile.beta}] k) = {g}) ∨
      (![A, B, C, P, {profile.x, profile.beta}] k).card ≤ 2 ∧
      (![A, B, C, P, {profile.x, profile.beta}] k) ⊆ profile.core ∪ {data.r} := by
    intro k
    fin_cases k
    · exact hshapeA
    · exact hshapeB
    · exact hshapeC
    · exact hshapeP
    · exact small_pair_tail_shape _ profile.x profile.beta
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ data.s → i ≠ data.j →
      ∀ g ∈ profile.core ∪ {data.r}, v i g ≤ value v i (X i) := by
    intro i hia _ _ _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile i (X i) data.r le_rfl
      (data.private_r i hia)
  have hcover : ∀ k : Fin 5, ∀ g ∈ profile.core ∪ {data.r},
      v (![profile.a, profile.b, profile.c, data.s, data.j] k) g ≤
        value v (![profile.a, profile.b, profile.c, data.s, data.j] k)
          (![A, B, C, P, {profile.x, profile.beta}] k) := by
    intro k
    fin_cases k
    · exact hcoverA
    · exact hcoverB
    · exact hcoverC
    · exact hcoverP
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j
        {profile.x, profile.beta} data.r data.gain_j.le
        ((data.private_r data.j data.j_not_source.1).trans data.gain_j.le)
  exact two_detached_small_menu_completion v (positive_nonnegative v hv) X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s data.j
    data.r data.h data.r_singleton data.h_singleton data.rVertices data.hVertices
    data.rPath data.hPath data.paths_disjoint A B C P {profile.x, profile.beta}
    (profile.core ∪ {data.r}) hpartition hdisjoint hshape hremaining hcover

set_option maxHeartbeats 800000 in
theorem ThreePairProfile.shared_holder_pair_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h t u : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h)
    (hmates : (t = profile.y ∧ u = profile.alpha) ∨ (t = profile.alpha ∧ u = profile.y)) :
    ({h} : Finset Good) ∪ {r, u} ∪ X profile.c ∪ {p, t} ∪
      {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({h} : Finset Good), {r, u}, X profile.c,
        {p, t}, {profile.x, profile.beta}] k)
        (![({h} : Finset Good), {r, u}, X profile.c,
        {p, t}, {profile.x, profile.beta}] l)) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
  rcases hmates with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor
  all_goals first
    | (rw [profile.bundle_c]
       apply five_blocks_pairwise
       all_goals
         simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
           Finset.mem_insert, Finset.mem_singleton, not_or]
         aesop)
    | (ext g
       simp only [profile.bundle_c, ThreePairProfile.core, Finset.mem_union,
         Finset.mem_insert, Finset.mem_singleton]
       tauto)

/-- The two possible actual holder blocks {p,y} and {p,alpha} give the
same physical menu, with the other good paired with r at source b. -/
theorem shared_holder_pair_test_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t u : Good)
    (hmates : (t = profile.y ∧ u = profile.alpha) ∨ (t = profile.alpha ∧ u = profile.y))
    (hcoreS : profile.coreMaximum v data.s ≤ value v data.s {p, t})
    (hrS : v data.s data.r ≤ value v data.s {p, t}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have htCore : t ∈ profile.core := by rcases hmates with h | h <;> simp [h.1, ThreePairProfile.core]
  have huCore : u ∈ profile.core := by rcases hmates with h | h <;> simp [h.2, ThreePairProfile.core]
  obtain ⟨hpart, hdisj⟩ := profile.shared_holder_pair_geometry data.r data.h t u
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd) hmates
  refine shared_fixed_r_menu_completion v hv X hXd hXe hmax p profile data
    {data.h} {data.r, u} (X profile.c) {p, t} hpart hdisj
    (Or.inl ⟨data.h, rfl⟩)
    (small_pair_tail_shape _ data.r u (by simp) (Finset.mem_union_left _ huCore))
    ?_ (small_pair_tail_shape _ p t (by simp [ThreePairProfile.core])
      (Finset.mem_union_left _ htCore)) ?_ ?_ ?_ ?_
  · rw [profile.bundle_c]
    exact small_pair_tail_shape _ profile.d profile.e
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
    · simpa only [value_singleton] using data.gain_h_a.le
    · simpa only [value_singleton] using horder.le
  · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r u
    apply cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, u} data.r
      (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
        (hrB.le.trans hrOwn)) hrOwn
  · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c (X profile.c)
      data.r le_rfl (data.private_r profile.c profile.ac.symm)
  · exact cover_core_and_entry_of_coreMaximum v X p profile data.s {p, t} data.r hcoreS hrS

theorem shared_holder_pool_maximum
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    v data.s profile.y < v data.s p ∧ profile.coreMaximum v data.s = v data.s p ∧
      value v data.s (X profile.c) < v data.s p := by
  have hsCut := data.s_in_cut hv hXd hXe hmax hnone
  obtain ⟨hthreshold, hmaxS⟩ := data.later_threshold hv hXd hXe hmax data.s hsCut
    (data.q_lt_s hv hXd hXe hmax hnone)
  have hC := data.c_pair_cut_bound hv hXd hXe hmax data.s hsCut
  rw [hthreshold] at hC
  have hYP : v data.s profile.y < v data.s p := by
    apply lt_of_not_ge
    intro hPY
    have hmaxY : profile.coreMaximum v data.s = v data.s profile.y :=
      hmaxS.trans (max_eq_right hPY)
    have hyOwn : v data.s profile.y ≤ value v data.s {p, profile.y} := by
      simpa only [Finset.pair_comm profile.y p] using
        individual_le_pair_left v (positive_nonnegative v hv) data.s profile.y p
    have hdY : v data.s profile.d < v data.s profile.y := by
      have hdC := individual_le_pair_left v (positive_nonnegative v hv) data.s profile.d profile.e
      rw [← profile.bundle_c] at hdC
      exact hdC.trans_lt (hmaxY ▸ hC)
    have hpD : p ≠ profile.d := by
      have hn := profile.distinct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        not_false_eq_true, and_true, not_or] at hn
      tauto
    have hpY : p ≠ profile.y := by
      have hn := profile.distinct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        not_false_eq_true, and_true, not_or] at hn
      tauto
    have hPDQ : value v data.s {p, profile.d} < value v data.s {p, profile.y} := by
      simpa [value, hpD, hpY] using add_lt_add_left hdY (v data.s p)
    exact hnone (shared_holder_pair_test_completion v hv X hXd hXe hmax p profile data hnone
      profile.y profile.alpha (Or.inl ⟨rfl, rfl⟩) (hmaxY.symm ▸ hyOwn)
      ((data.private_r data.s data.s_not_source.1).trans (data.gain_s.trans hPDQ).le))
  have hmaxP := hmaxS.trans (max_eq_left hYP.le)
  exact ⟨hYP, hmaxP, hmaxP ▸ hC⟩

theorem shared_holder_entry_threshold
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    value v data.s {p, profile.y} < v data.s data.r ∧
      value v data.s {p, profile.alpha} < v data.s data.r := by
  obtain ⟨_, hmaxP, _⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  have htest (t u : Good)
      (hmates : (t = profile.y ∧ u = profile.alpha) ∨ (t = profile.alpha ∧ u = profile.y)) :
      value v data.s {p, t} < v data.s data.r := by
    apply lt_of_not_ge
    intro hsmall
    have hpOwn := individual_le_pair_left v (positive_nonnegative v hv) data.s p t
    exact hnone (shared_holder_pair_test_completion v hv X hXd hXe hmax p profile data hnone
      t u hmates (hmaxP.symm ▸ hpOwn) hsmall)
  exact ⟨htest profile.y profile.alpha (Or.inl ⟨rfl, rfl⟩),
    htest profile.alpha profile.y (Or.inr ⟨rfl, rfl⟩)⟩

theorem ThreePairProfile.pool_pair_value
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (i owner : Fin n) (g : Good) (hg : g ∈ X owner) :
    value v i {p, g} = v i p + v i g := by
  have hpg : p ≠ g := by
    intro heq
    exact profile.free owner (Eq.mp (congrArg (fun z : Good => z ∈ X owner) heq.symm) hg)
  simp [value, hpg]

theorem SharedEntryData.a_reaches_holder
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile) :
    Relation.ReflTransGen (Envy v X) profile.a data.s := by
  have hedge : Envy v X profile.a data.entryR := by
    change value v profile.a (X profile.a) < value v profile.a (X data.entryR)
    simpa only [data.r_singleton, value_singleton] using data.gain_r_a
  exact Relation.ReflTransGen.head hedge data.rPath.reachable

theorem shared_holder_target_dominance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    v data.s profile.y < v data.s profile.d ∧
      v data.s profile.alpha < v data.s profile.d ∧
      v data.s profile.x < v data.s profile.d ∧
      v data.s data.h < v data.s p := by
  have hpd := profile.pool_pair_value v data.s profile.c profile.d (by simp [profile.bundle_c])
  have hpy := profile.pool_pair_value v data.s profile.b profile.y (by simp [profile.bundle_b])
  have hpa := profile.pool_pair_value v data.s profile.a profile.alpha (by simp [profile.bundle_a])
  have hpx := profile.pool_pair_value v data.s profile.a profile.x (by simp [profile.bundle_a])
  obtain ⟨hry, hra⟩ := shared_holder_entry_threshold v hv X hXd hXe hmax p profile data hnone
  have hrs := data.private_r data.s data.s_not_source.1
  have hgain := data.gain_s
  have hreturnX : value v data.s {p, profile.x} ≤ value v data.s (X data.s) := by
    apply le_of_not_gt
    intro hg
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨data.s, profile.x, data.a_reaches_holder, by simp [profile.bundle_a], hg⟩
  have hY : v data.s profile.y < v data.s profile.d := by rw [hpy] at hry; rw [hpd] at hgain; linarith
  have hA : v data.s profile.alpha < v data.s profile.d := by rw [hpa] at hra; rw [hpd] at hgain; linarith
  have hX : v data.s profile.x < v data.s profile.d := by rw [hpx] at hreturnX; rw [hpd] at hgain; linarith
  have hsCut := data.s_in_cut hv hXd hXe hmax hnone
  have hh := data.h_below_cut hv hXd hXe hmax data.s hsCut
  obtain ⟨hthreshold, _⟩ := data.later_threshold hv hXd hXe hmax data.s hsCut
    (data.q_lt_s hv hXd hXe hmax hnone)
  obtain ⟨_, hmaxP, _⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  rw [hthreshold, hmaxP] at hh
  exact ⟨hY, hA, hX, hh⟩

theorem shared_source_b_pool_entry_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    value v profile.b {p, profile.y} < v profile.b data.r := by
  apply lt_of_not_ge
  intro hsmall
  have hnonneg := positive_nonnegative v hv
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  obtain ⟨_, hmaxP, _⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  have hrS := (shared_holder_entry_threshold v hv X hXd hXe hmax p profile data hnone).1
  have hpR : v data.s p < v data.s data.r :=
    (individual_le_pair_left v hnonneg data.s p profile.y).trans_lt hrS
  obtain ⟨hpart, hdisj⟩ := profile.shared_owner_test_geometry data.r data.h
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  apply hnone
  refine shared_fixed_r_menu_completion v hv X hXd hXe hmax p profile data
    {data.h} {p, profile.y} (X profile.c) {data.r, profile.alpha} hpart hdisj
    (Or.inl ⟨data.h, rfl⟩)
    (small_pair_tail_shape _ p profile.y (by simp [ThreePairProfile.core])
      (by simp [ThreePairProfile.core])) ?_
    (small_pair_tail_shape _ data.r profile.alpha (by simp) (by simp [ThreePairProfile.core]))
    ?_ ?_ ?_ ?_
  · rw [profile.bundle_c]
    exact small_pair_tail_shape _ profile.d profile.e
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
    · simpa only [value_singleton] using data.gain_h_a.le
    · simpa only [value_singleton] using horder.le
  · have hyOwn : v profile.b profile.y ≤ value v profile.b {p, profile.y} := by
      simpa only [Finset.pair_comm profile.y p] using
        individual_le_pair_left v hnonneg profile.b profile.y p
    exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {p, profile.y} data.r
      (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans hyOwn) hsmall
  · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c (X profile.c) data.r
      le_rfl (data.private_r profile.c profile.ac.symm)
  · have hrOwn := individual_le_pair_left v hnonneg data.s data.r profile.alpha
    exact cover_core_and_entry_of_coreMaximum v X p profile data.s {data.r, profile.alpha} data.r
      (hmaxP.symm ▸ hpR.le.trans hrOwn) hrOwn

set_option maxHeartbeats 800000 in
theorem ThreePairProfile.shared_b_cross_test_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h t u : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h)
    (hmates : (t = profile.e ∧ u = profile.alpha) ∨ (t = profile.alpha ∧ u = profile.e)) :
    ({r, u} : Finset Good) ∪ {profile.y, t} ∪ {h} ∪ {p, profile.d} ∪
      {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({r, u} : Finset Good), {profile.y, t}, {h},
        {p, profile.d}, {profile.x, profile.beta}] k)
        (![({r, u} : Finset Good), {profile.y, t}, {h},
        {p, profile.d}, {profile.x, profile.beta}] l)) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
  rcases hmates with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor
  all_goals first
    | (apply five_blocks_pairwise
       all_goals
         simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
           Finset.mem_insert, Finset.mem_singleton, not_or]
         aesop)
    | (ext g
       simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
       tauto)

theorem shared_source_b_other_entry_bounds
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    value v profile.b {profile.y, profile.e} < v profile.b data.r ∧
      value v profile.b {profile.y, profile.alpha} < v profile.b data.r := by
  have hnonneg := positive_nonnegative v hv
  have htest (t u : Good)
      (hmates : (t = profile.e ∧ u = profile.alpha) ∨ (t = profile.alpha ∧ u = profile.e)) :
      value v profile.b {profile.y, t} < v profile.b data.r := by
    apply lt_of_not_ge
    intro hsmall
    have htCore : t ∈ profile.core := by rcases hmates with h | h <;> simp [h.1, ThreePairProfile.core]
    have huCore : u ∈ profile.core := by rcases hmates with h | h <;> simp [h.2, ThreePairProfile.core]
    obtain ⟨hpart, hdisj⟩ := profile.shared_b_cross_test_geometry data.r data.h t u
      (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
      (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
      (data.goods_distinct hXd) hmates
    apply hnone
    refine shared_fixed_r_menu_completion v hv X hXd hXe hmax p profile data
      {data.r, u} {profile.y, t} {data.h} {p, profile.d} hpart hdisj
      (small_pair_tail_shape _ data.r u (by simp) (Finset.mem_union_left _ huCore))
      (small_pair_tail_shape _ profile.y t (by simp [ThreePairProfile.core])
        (Finset.mem_union_left _ htCore)) (Or.inl ⟨data.h, rfl⟩)
      (small_pair_tail_shape _ p profile.d (by simp [ThreePairProfile.core])
        (by simp [ThreePairProfile.core])) ?_ ?_ ?_ ?_
    · have hrOwn := individual_le_pair_left v hnonneg profile.a data.r u
      exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.r, u} data.r
        (data.gain_r_a.le.trans hrOwn) hrOwn
    · have hyOwn := individual_le_pair_left v hnonneg profile.b profile.y t
      exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {profile.y, t} data.r
        (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans hyOwn) hsmall
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {data.h} data.r
      · simpa only [value_singleton] using data.gain_h_c.le
      · simpa only [value_singleton] using
          (data.private_r profile.c profile.ac.symm).trans data.gain_h_c.le
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.s {p, profile.d} data.r
        data.gain_s.le ((data.private_r data.s data.s_not_source.1).trans data.gain_s.le)
  exact ⟨htest profile.e profile.alpha (Or.inl ⟨rfl, rfl⟩),
    htest profile.alpha profile.e (Or.inr ⟨rfl, rfl⟩)⟩

end EFXExcessFour

#print axioms EFXExcessFour.shared_fixed_r_menu_completion
#print axioms EFXExcessFour.shared_holder_pool_maximum
#print axioms EFXExcessFour.shared_holder_entry_threshold
#print axioms EFXExcessFour.shared_holder_target_dominance
#print axioms EFXExcessFour.shared_source_b_pool_entry_bound
#print axioms EFXExcessFour.shared_source_b_other_entry_bounds
