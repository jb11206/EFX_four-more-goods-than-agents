module

public import EFXExcessFour.ThreeDetachedMenus

/-! Complete old-guard tests with a third actual released singleton. -/

@[expose] public section

namespace EFXExcessFour

/-- A preferred old pair on an r suffix and another preferred pair on
a third detached suffix give a complete six-row assignment. The third
released good needs only its actual source-c improvement, not privacy. -/
theorem shared_three_suffix_pair_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i entryT k : Fin n) (tau w : Good) (hT : X entryT = {tau})
    (hgainT : value v profile.c (X profile.c) < v profile.c tau)
    (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) data.entryR i left)
    (pt : SimpleDirectedPath (Envy v X) entryT k right)
    (hRT : ∀ z, z ∈ left → z ∈ right → False)
    (hHT : ∀ z, z ∈ data.hVertices → z ∈ right → False)
    (D R : Finset Good) (hDcard : D.card ≤ 2) (hRcard : R.card ≤ 2)
    (hDK : D ⊆ profile.core) (hRK : R ⊆ profile.core)
    (hgainD : value v i (X i) < value v i D)
    (hgainR : value v k (X k) < value v k R)
    (hwK : w ∈ profile.core)
    (hpartition : {w} ∪ D ∪ {profile.x, profile.beta} ∪ R = profile.core)
    (hwD : w ∉ D) (hwJ : w ∉ ({profile.x, profile.beta} : Finset Good)) (hwR : w ∉ R)
    (hDJ : Disjoint D {profile.x, profile.beta}) (hDR : Disjoint D R)
    (hJR : Disjoint ({profile.x, profile.beta} : Finset Good) R) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hRH := data.r_supported_path_disjoint_h hv hXd hXe hmax hnone i left pr
  have hentryRT : data.entryR ≠ entryT :=
    fun heq => hRT entryT (heq ▸ pr.start_mem) pt.start_mem
  have hentryHT : data.entryH ≠ entryT :=
    fun heq => hHT entryT (heq ▸ data.hPath.start_mem) pt.start_mem
  have hrT : data.r ≠ tau := by simpa [data.r_singleton, hT] using hXd hentryRT
  have hhT : data.h ≠ tau := by simpa [data.h_singleton, hT] using hXd hentryHT
  have hJK : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core :=
    profile.shared_residual_geometry.2.2.2.2.1
  obtain ⟨hpart, hdisj⟩ := three_detached_pair_geometry profile.core D
    {profile.x, profile.beta} R w data.r data.h tau hwK hDK hJK hRK hpartition
    hwD hwJ hwR hDJ hDR hJR
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (profile.singleton_outside_core hXd entryT tau hT) (data.goods_distinct hXd) hrT hhT
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  obtain ⟨hentryTa, _, _⟩ := profile.singleton_owner_distinct entryT tau hT
  have hka : k ≠ profile.a :=
    fun heq => simple_path_avoids_distinct_source pt data.source_a hentryTa (heq ▸ pt.finish_mem)
  have hshape : ∀ z : Fin 6,
      (∃ g, (![({data.h} : Finset Good), {data.r, w}, {tau}, D, {profile.x, profile.beta}, R] z) = {g}) ∨
      (![({data.h} : Finset Good), {data.r, w}, {tau}, D, {profile.x, profile.beta}, R] z).card ≤ 2 ∧
      (![({data.h} : Finset Good), {data.r, w}, {tau}, D, {profile.x, profile.beta}, R] z) ⊆
        profile.core ∪ {data.r} := by
    intro z
    fin_cases z
    · exact Or.inl ⟨data.h, rfl⟩
    · exact small_pair_tail_shape _ data.r w (by simp) (Finset.mem_union_left _ hwK)
    · exact Or.inl ⟨tau, rfl⟩
    · exact Or.inr ⟨hDcard, hDK.trans Finset.subset_union_left⟩
    · exact Or.inr ⟨Finset.card_le_two, hJK.trans Finset.subset_union_left⟩
    · exact Or.inr ⟨hRcard, hRK.trans Finset.subset_union_left⟩
  have hremaining : ∀ z, z ≠ profile.a → z ≠ profile.b → z ≠ profile.c →
      z ≠ i → z ≠ data.j → z ≠ k →
      ∀ g ∈ profile.core ∪ {data.r}, v z g ≤ value v z (X z) := by
    intro z hza _ _ _ _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile z (X z) data.r le_rfl
      (data.private_r z hza)
  have hcover : ∀ z : Fin 6, ∀ g ∈ profile.core ∪ {data.r},
      v (![profile.a, profile.b, profile.c, i, data.j, k] z) g ≤
        value v (![profile.a, profile.b, profile.c, i, data.j, k] z)
          (![({data.h} : Finset Good), {data.r, w}, {tau}, D, {profile.x, profile.beta}, R] z) := by
    intro z
    fin_cases z
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
      · simpa only [value_singleton] using data.gain_h_a.le
      · simpa only [value_singleton] using horder.le
    · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r w
      exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, w} data.r
        (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
          (hrB.le.trans hrOwn)) hrOwn
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {tau} data.r
      · simpa only [value_singleton] using hgainT.le
      · simpa only [value_singleton] using (data.private_r profile.c profile.ac.symm).trans hgainT.le
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile i D data.r hgainD.le
        ((data.private_r i (data.r_supported_not_source i pr.reachable).1).trans hgainD.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j
        {profile.x, profile.beta} data.r data.gain_j.le
        ((data.private_r data.j data.j_not_source.1).trans data.gain_j.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile k R data.r hgainR.le
        ((data.private_r k hka).trans hgainR.le)
  exact three_detached_small_menu_completion v hnonneg X hXd p profile data.source_a
    data.source_b data.source_c data.entryR data.entryH entryT i data.j k data.r data.h tau
    data.r_singleton data.h_singleton hT left data.hVertices right pr data.hPath pt hRH hRT hHT
    {data.h} {data.r, w} {tau} D {profile.x, profile.beta} R (profile.core ∪ {data.r})
    hpart hdisj hshape hremaining hcover

theorem SharedEntryData.h_path_a_reached
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : i ∈ data.hVertices) :
    Relation.ReflTransGen (Envy v X) profile.a i := by
  have hedge : Envy v X profile.a data.entryH := by
    change value v profile.a (X profile.a) < value v profile.a (X data.entryH)
    simpa only [data.h_singleton, value_singleton] using data.gain_h_a
  exact Relation.ReflTransGen.head hedge (data.hPath.reaches_mem i hi)

/-- A preferred pair in the exclusive c region is discharged both when
its recipient is c itself and when an actual private-c singleton suffix
must be released. The source case introduces no fictitious old good. -/
theorem shared_unique_c_pair_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i k : Fin n) (hi : data.RSupported i)
    (hnotAk : ¬ Relation.ReflTransGen (Envy v X) profile.a k)
    (hnotBk : ¬ Relation.ReflTransGen (Envy v X) profile.b k)
    (D R : Finset Good) (hDcard : D.card ≤ 2) (hRcard : R.card ≤ 2)
    (hDK : D ⊆ profile.core) (hRK : R ⊆ profile.core)
    (hgainD : value v i (X i) < value v i D) (hgainR : value v k (X k) < value v k R)
    (w : Good) (hwK : w ∈ profile.core)
    (hpartition : {w} ∪ D ∪ {profile.x, profile.beta} ∪ R = profile.core)
    (hwD : w ∉ D) (hwJ : w ∉ ({profile.x, profile.beta} : Finset Good)) (hwR : w ∉ R)
    (hDJ : Disjoint D {profile.x, profile.beta}) (hDR : Disjoint D R)
    (hJR : Disjoint ({profile.x, profile.beta} : Finset Good) R) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  by_cases hkc : k = profile.c
  · subst k
    have hJK := profile.shared_residual_geometry.2.2.2.2.1
    have hpartCore : {w} ∪ R ∪ D ∪ {profile.x, profile.beta} = profile.core := by
      simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hpartition
    obtain ⟨hpart, hdisj⟩ := two_detached_pair_geometry profile.core R D
      {profile.x, profile.beta} w data.r data.h hwK hRK hDK hJK hpartCore
      hwR hwD hwJ hDR.symm hJR.symm hDJ
      (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
      (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton) (data.goods_distinct hXd)
    have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
    have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
    refine shared_r_supported_small_completion v hv X hXd hXe hmax p profile data hnone
      i hi D hDcard hDK hgainD {data.h} {data.r, w} R hpart hdisj
      (Or.inl ⟨data.h, rfl⟩)
      (small_pair_tail_shape _ data.r w (by simp) (Finset.mem_union_left _ hwK))
      (Or.inr ⟨hRcard, hRK.trans Finset.subset_union_left⟩) ?_ ?_ ?_
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
      · simpa only [value_singleton] using data.gain_h_a.le
      · simpa only [value_singleton] using horder.le
    · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r w
      exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, w} data.r
        (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
          (hrB.le.trans hrOwn)) hrOwn
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c R data.r hgainR.le
        ((data.private_r profile.c profile.ac.symm).trans hgainR.le)
  · have hka : k ≠ profile.a := by intro heq; apply hnotAk; rw [heq]
    have hkb : k ≠ profile.b := by intro heq; apply hnotBk; rw [heq]
    obtain ⟨z, hXk⟩ := profile.singletons k hka hkb hkc
    have hkEnvied := singleton_has_envier v hv X hXd hXe hmax p profile.free k z hXk
    obtain ⟨entryT, tau, hT, hgainTau, _, hentryTk, _⟩ :=
      private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile.swapAC
        data.source_c data.source_b k hkEnvied hnotBk hnotAk
    obtain ⟨left, pr⟩ := exists_simple_directed_path (Envy v X) hi
    obtain ⟨right, pt⟩ := exists_simple_directed_path (Envy v X) hentryTk
    have hRT : ∀ z, z ∈ left → z ∈ right → False := by
      intro z hzL hzR
      obtain ⟨tail, pTail⟩ := pt.suffix z hzR
      exact hnotAk ((data.r_supported_a_reached z (pr.reaches_mem z hzL)).trans pTail.reachable)
    have hHT : ∀ z, z ∈ data.hVertices → z ∈ right → False := by
      intro z hzH hzR
      obtain ⟨tail, pTail⟩ := pt.suffix z hzR
      exact hnotAk ((data.h_path_a_reached z hzH).trans pTail.reachable)
    exact shared_three_suffix_pair_completion v hv X hXd hXe hmax p profile data hnone
      i entryT k tau w hT hgainTau left right pr pt hRT hHT D R hDcard hRcard hDK hRK
      hgainD hgainR hwK hpartition hwD hwJ hwR hDJ hDR hJR

set_option maxHeartbeats 800000 in
/-- An opposite alpha target has a private-c entry. Its suffix cannot
intersect either old a-reached suffix, yielding an actual complete test. -/
theorem shared_r_y_e_opposite_alpha_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (htC : Relation.ReflTransGen (Envy v X) profile.c t)
    (hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hgainT : value v t (X t) < value v t {p, profile.alpha})
    (i : Fin n) (hi : data.RSupported i) :
    value v i {profile.y, profile.e} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainI
  have hbDead : DeadSource v X p profile.swapAC profile.swapAC.b := by
    change DeadSource v X p profile.swapAC profile.b
    simpa only [DeadSource, CoreActive, ThreePairProfile.swapAC,
      ThreePairProfile.allocatedCore_swapAB, ThreePairProfile.allocatedCore_swapBC] using data.dead_b
  have htc := active_c_target_not_source_a v hv X hXd hXe hmax p profile.swapAC
    data.source_c data.source_a hbDead t profile.alpha (by
      change profile.alpha ∈ X profile.a
      simp [profile.bundle_a]) htC hgainT
  have hta : t ≠ profile.a := by intro heq; apply hnotAt; rw [heq]
  have htb : t ≠ profile.b := by intro heq; apply hnotBt; rw [heq]
  obtain ⟨z, hXt⟩ := profile.singletons t hta htb htc
  have htEnvied := singleton_has_envier v hv X hXd hXe hmax p profile.free t z hXt
  obtain ⟨entryT, tau, hT, hgainTau, _, hentryTt, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile.swapAC
      data.source_c data.source_b t htEnvied hnotBt hnotAt
  obtain ⟨left, pr⟩ := exists_simple_directed_path (Envy v X) hi
  obtain ⟨right, pt⟩ := exists_simple_directed_path (Envy v X) hentryTt
  have hRT : ∀ k, k ∈ left → k ∈ right → False := by
    intro k hkL hkR
    obtain ⟨tail, pTail⟩ := pt.suffix k hkR
    exact hnotAt ((data.r_supported_a_reached k (pr.reaches_mem k hkL)).trans pTail.reachable)
  have hHT : ∀ k, k ∈ data.hVertices → k ∈ right → False := by
    intro k hkH hkR
    obtain ⟨tail, pTail⟩ := pt.suffix k hkR
    exact hnotAt ((data.h_path_a_reached k hkH).trans pTail.reachable)
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hDK : ({profile.y, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hRK : ({p, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  apply hnone
  refine shared_three_suffix_pair_completion v hv X hXd hXe hmax p profile data hnone
    i entryT t tau profile.d hT hgainTau left right pr pt hRT hHT
    {profile.y, profile.e} {p, profile.alpha} Finset.card_le_two Finset.card_le_two hDK hRK
    hgainI hgainT (by simp [ThreePairProfile.core]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  all_goals
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop

end EFXExcessFour

#print axioms EFXExcessFour.shared_three_suffix_pair_completion
#print axioms EFXExcessFour.shared_unique_c_pair_completion
#print axioms EFXExcessFour.shared_r_y_e_opposite_alpha_bound
