module

public import EFXExcessFour.SharedTripleMenus

/-! Two independent private-a entries and the old residual triple. -/

@[expose] public section

namespace EFXExcessFour

theorem six_blocks_pairwise_swap_first {Good : Type*} (A B C D E F : Finset Good)
    (h : ∀ i j : Fin 6, i ≠ j →
      Disjoint (![A, B, C, D, E, F] i) (![A, B, C, D, E, F] j)) :
    ∀ i j : Fin 6, i ≠ j →
      Disjoint (![B, A, C, D, E, F] i) (![B, A, C, D, E, F] j) := by
  exact six_blocks_pairwise B A C D E F
    (h 1 0 (by decide)) (h 1 2 (by decide)) (h 1 3 (by decide))
    (h 1 4 (by decide)) (h 1 5 (by decide)) (h 0 2 (by decide))
    (h 0 3 (by decide)) (h 0 4 (by decide)) (h 0 5 (by decide))
    (h 2 3 (by decide)) (h 2 4 (by decide)) (h 2 5 (by decide))
    (h 3 4 (by decide)) (h 3 5 (by decide)) (h 4 5 (by decide))

set_option maxHeartbeats 800000 in
/-- Three actual disjoint suffixes release two private-a labels and one
shared label. The three source assignments are chosen by separate a/b
comparisons, so the two private labels need no common ranking. -/
theorem shared_two_private_suffix_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (entry k : Fin n) (tau w : Good) (hT : X entry = {tau})
    (hgainTau : value v profile.a (X profile.a) < v profile.a tau)
    (hprivateTau : ∀ i, i ≠ profile.a → v i tau ≤ value v i (X i))
    (right : List (Fin n)) (pt : SimpleDirectedPath (Envy v X) entry k right)
    (hRT : ∀ i, i ∈ data.rVertices → i ∈ right → False)
    (hHT : ∀ i, i ∈ data.hVertices → i ∈ right → False)
    (D : Finset Good) (hDcard : D.card ≤ 2) (hDK : D ⊆ profile.core)
    (hgainD : value v k (X k) < value v k D)
    (hwK : w ∈ profile.core)
    (hpartition : {w} ∪ {p, profile.d} ∪ {profile.x, profile.beta} ∪ D = profile.core)
    (hwP : w ∉ ({p, profile.d} : Finset Good))
    (hwJ : w ∉ ({profile.x, profile.beta} : Finset Good)) (hwD : w ∉ D)
    (hPD : Disjoint ({p, profile.d} : Finset Good) D)
    (hJD : Disjoint ({profile.x, profile.beta} : Finset Good) D) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hPJ, _, _, hPK, hJK, _⟩ := profile.shared_residual_geometry
  have hentryRT : data.entryR ≠ entry :=
    fun heq => hRT entry (heq ▸ data.rPath.start_mem) pt.start_mem
  have hentryHT : data.entryH ≠ entry :=
    fun heq => hHT entry (heq ▸ data.hPath.start_mem) pt.start_mem
  have hrT : data.r ≠ tau := by simpa [data.r_singleton, hT] using hXd hentryRT
  have hhT : data.h ≠ tau := by simpa [data.h_singleton, hT] using hXd hentryHT
  have hrH := data.goods_distinct hXd
  have hrK := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have htK := profile.singleton_outside_core hXd entry tau hT
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have hmaxB : profile.coreMaximum v profile.b ≤ v profile.b data.r :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans hrB.le
  obtain ⟨hentryA, _, _⟩ := profile.singleton_owner_distinct entry tau hT
  have hka : k ≠ profile.a :=
    fun heq => simple_path_avoids_distinct_source pt data.source_a hentryA (heq ▸ pt.finish_mem)
  have completeWith (A B : Finset Good) (f : Good)
      (hfPrivate : ∀ i, i ≠ profile.a → v i f ≤ value v i (X i))
      (hpart : A ∪ B ∪ {data.h} ∪ {p, profile.d} ∪ {profile.x, profile.beta} ∪ D =
        profile.core ∪ {data.r, data.h, tau})
      (hdisj : ∀ i j : Fin 6, i ≠ j →
        Disjoint (![A, B, {data.h}, {p, profile.d}, {profile.x, profile.beta}, D] i)
          (![A, B, {data.h}, {p, profile.d}, {profile.x, profile.beta}, D] j))
      (hshapeA : (∃ g, A = {g}) ∨ A.card ≤ 2 ∧ A ⊆ profile.core ∪ {f})
      (hshapeB : (∃ g, B = {g}) ∨ B.card ≤ 2 ∧ B ⊆ profile.core ∪ {f})
      (hcoverA : ∀ g ∈ profile.core ∪ {f}, v profile.a g ≤ value v profile.a A)
      (hcoverB : ∀ g ∈ profile.core ∪ {f}, v profile.b g ≤ value v profile.b B) :
      ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
    have hshape : ∀ z : Fin 6,
        (∃ g, (![A, B, {data.h}, {p, profile.d}, {profile.x, profile.beta}, D] z) = {g}) ∨
        (![A, B, {data.h}, {p, profile.d}, {profile.x, profile.beta}, D] z).card ≤ 2 ∧
        (![A, B, {data.h}, {p, profile.d}, {profile.x, profile.beta}, D] z) ⊆ profile.core ∪ {f} := by
      intro z
      fin_cases z
      · exact hshapeA
      · exact hshapeB
      · exact Or.inl ⟨data.h, rfl⟩
      · exact Or.inr ⟨Finset.card_le_two, hPK.trans Finset.subset_union_left⟩
      · exact Or.inr ⟨Finset.card_le_two, hJK.trans Finset.subset_union_left⟩
      · exact Or.inr ⟨hDcard, hDK.trans Finset.subset_union_left⟩
    have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
        i ≠ data.s → i ≠ data.j → i ≠ k →
        ∀ g ∈ profile.core ∪ {f}, v i g ≤ value v i (X i) := by
      intro i hia _ _ _ _ _
      exact cover_core_and_entry v hv X hXd hXe hmax p profile i (X i) f le_rfl (hfPrivate i hia)
    have hcover : ∀ z : Fin 6, ∀ g ∈ profile.core ∪ {f},
        v (![profile.a, profile.b, profile.c, data.s, data.j, k] z) g ≤
          value v (![profile.a, profile.b, profile.c, data.s, data.j, k] z)
            (![A, B, {data.h}, {p, profile.d}, {profile.x, profile.beta}, D] z) := by
      intro z
      fin_cases z
      · exact hcoverA
      · exact hcoverB
      · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {data.h} f
        · simpa only [value_singleton] using data.gain_h_c.le
        · simpa only [value_singleton] using
            (hfPrivate profile.c profile.ac.symm).trans data.gain_h_c.le
      · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.s {p, profile.d} f
          data.gain_s.le ((hfPrivate data.s data.s_not_source.1).trans data.gain_s.le)
      · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j {profile.x, profile.beta} f
          data.gain_j.le ((hfPrivate data.j data.j_not_source.1).trans data.gain_j.le)
      · exact cover_core_and_entry v hv X hXd hXe hmax p profile k D f hgainD.le
          ((hfPrivate k hka).trans hgainD.le)
    exact three_detached_small_menu_completion v hnonneg X hXd p profile data.source_a
      data.source_b data.source_c data.entryR data.entryH entry data.s data.j k data.r data.h tau
      data.r_singleton data.h_singleton hT data.rVertices data.hVertices right
      data.rPath data.hPath pt data.paths_disjoint hRT hHT A B {data.h} {p, profile.d}
      {profile.x, profile.beta} D (profile.core ∪ {f}) hpart hdisj hshape hremaining hcover
  have hreleased : ({tau, data.r, data.h} : Finset Good) = {data.r, data.h, tau} := by
    ext f
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases htB : v profile.b tau ≤ v profile.b data.r
  · obtain ⟨hpart, hdisj⟩ := three_detached_pair_geometry profile.core {p, profile.d}
      {profile.x, profile.beta} D w tau data.r data.h hwK hPK hJK hDK hpartition
      hwP hwJ hwD hPJ hPD hJD htK hrK hhK hrT.symm hhT.symm hrH
    have hpart' : ({tau, w} : Finset Good) ∪ {data.r} ∪ {data.h} ∪ {p, profile.d} ∪
        {profile.x, profile.beta} ∪ D = profile.core ∪ {data.r, data.h, tau} := by
      rw [hreleased] at hpart
      simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hpart
    refine completeWith {tau, w} {data.r} tau hprivateTau hpart'
      (six_blocks_pairwise_swap_first _ _ _ _ _ _ hdisj)
      (small_pair_tail_shape _ tau w (by simp) (Finset.mem_union_left _ hwK))
      (Or.inl ⟨data.r, rfl⟩) ?_ ?_
    · have htOwn := individual_le_pair_left v hnonneg profile.a tau w
      exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {tau, w} tau
        (hgainTau.le.trans htOwn) htOwn
    · exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r} tau
        (by simpa only [value_singleton] using hmaxB) (by simpa only [value_singleton] using htB)
  · have hrBt : v profile.b data.r < v profile.b tau := lt_of_not_ge htB
    by_cases htA : v profile.a tau ≤ v profile.a data.r
    · obtain ⟨hpart, hdisj⟩ := three_detached_pair_geometry profile.core {p, profile.d}
        {profile.x, profile.beta} D w tau data.r data.h hwK hPK hJK hDK hpartition
        hwP hwJ hwD hPJ hPD hJD htK hrK hhK hrT.symm hhT.symm hrH
      have hpart' : ({data.r} : Finset Good) ∪ {tau, w} ∪ {data.h} ∪ {p, profile.d} ∪
          {profile.x, profile.beta} ∪ D = profile.core ∪ {data.r, data.h, tau} := by
        exact hpart.trans (congrArg (fun S : Finset Good => profile.core ∪ S) hreleased)
      refine completeWith {data.r} {tau, w} tau hprivateTau hpart' hdisj
        (Or.inl ⟨data.r, rfl⟩)
        (small_pair_tail_shape _ tau w (by simp) (Finset.mem_union_left _ hwK)) ?_ ?_
      · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.r} tau
          (by simpa only [value_singleton] using data.gain_r_a.le)
          (by simpa only [value_singleton] using htA)
      · have htOwn := individual_le_pair_left v hnonneg profile.b tau w
        exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {tau, w} tau
          (hmaxB.trans (hrBt.le.trans htOwn)) htOwn
    · have hrAt : v profile.a data.r < v profile.a tau := lt_of_not_ge htA
      obtain ⟨hpart, hdisj⟩ := three_detached_pair_geometry profile.core {p, profile.d}
        {profile.x, profile.beta} D w data.r tau data.h hwK hPK hJK hDK hpartition
        hwP hwJ hwD hPJ hPD hJD hrK htK hhK hrT hrH hhT.symm
      have hpart' : ({tau} : Finset Good) ∪ {data.r, w} ∪ {data.h} ∪ {p, profile.d} ∪
          {profile.x, profile.beta} ∪ D = profile.core ∪ {data.r, data.h, tau} := by
        have hswap : ({data.r, tau, data.h} : Finset Good) = {data.r, data.h, tau} := by
          ext f
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact hpart.trans (congrArg (fun S : Finset Good => profile.core ∪ S) hswap)
      refine completeWith {tau} {data.r, w} data.r data.private_r hpart' hdisj
        (Or.inl ⟨tau, rfl⟩)
        (small_pair_tail_shape _ data.r w (by simp) (Finset.mem_union_left _ hwK)) ?_ ?_
      · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {tau} data.r
          (by simpa only [value_singleton] using hgainTau.le)
          (by simpa only [value_singleton] using hrAt.le)
      · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r w
        exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, w} data.r
          (hmaxB.trans hrOwn) hrOwn

set_option maxHeartbeats 800000 in
/-- Every nonsource with unique a ancestry rejects every two-good
subset of the original residual triple. A newly selected private entry
is tested by the already-derived uniform r bound or by three actual
disjoint suffixes, according to whether it also reaches s. -/
theorem shared_unique_a_residual_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (k : Fin n) (hka : k ≠ profile.a)
    (hnotBk : ¬ Relation.ReflTransGen (Envy v X) profile.b k)
    (hnotCk : ¬ Relation.ReflTransGen (Envy v X) profile.c k)
    (D : Finset Good) (hD : D ⊆ profile.sharedResidual) (hDcard : D.card = 2) :
    value v k D ≤ value v k (X k) := by
  apply le_of_not_gt
  intro hgainD
  have hkb : k ≠ profile.b := by intro heq; apply hnotBk; rw [heq]
  have hkc : k ≠ profile.c := by intro heq; apply hnotCk; rw [heq]
  obtain ⟨z, hXk⟩ := profile.singletons k hka hkb hkc
  have hkEnvied := singleton_has_envier v hv X hXd hXe hmax p profile.free k z hXk
  obtain ⟨entry, tau, hT, hgainTau, hprivateTau, hentryK, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile data.source_a
      data.source_b k hkEnvied hnotBk hnotCk
  have hCentry : Envy v X profile.c data.entryH := by
    simpa only [Envy, data.h_singleton, value_singleton] using data.gain_h_c
  by_cases hentryS : Relation.ReflTransGen (Envy v X) entry data.s
  · obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hentryS
    have hdisjoint : ∀ i, i ∈ vertices → i ∈ data.hVertices → False := by
      intro i hiR hiH
      obtain ⟨suffix, ps⟩ := path.suffix i hiR
      exact data.not_c_s ((Relation.ReflTransGen.head hCentry (data.hPath.reaches_mem i hiH)).trans
        ps.reachable)
    let other : SharedEntryData v X p profile := {
      data with
      entryR := entry
      r := tau
      r_singleton := hT
      gain_r_a := hgainTau
      private_r := hprivateTau
      rVertices := vertices
      rPath := path
      paths_disjoint := hdisjoint }
    exact not_lt_of_ge (shared_r_residual_pair_bound v hv X hXd hXe hmax p profile other hnone
      k hentryK D hD hDcard.le) hgainD
  · obtain ⟨right, pt⟩ := exists_simple_directed_path (Envy v X) hentryK
    have hRT : ∀ i, i ∈ data.rVertices → i ∈ right → False := by
      intro i hiR hiT
      exact simple_paths_disjoint_of_unreachable pt data.rPath hentryS i hiT hiR
    have hHT : ∀ i, i ∈ data.hVertices → i ∈ right → False := by
      intro i hiH hiT
      obtain ⟨suffix, ps⟩ := pt.suffix i hiT
      exact hnotCk ((Relation.ReflTransGen.head hCentry (data.hPath.reaches_mem i hiH)).trans
        ps.reachable)
    have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    have hay : profile.alpha ≠ profile.y := by tauto
    have hae : profile.alpha ≠ profile.e := by tauto
    have hye : profile.y ≠ profile.e := by tauto
    have hTcard : profile.sharedResidual.card = 3 := by
      simp [ThreePairProfile.sharedResidual, hay, hae, hye]
    have hdiff : (profile.sharedResidual \ D).card = 1 := by
      rw [Finset.card_sdiff_of_subset hD, hTcard, hDcard]
    obtain ⟨w, hdiff⟩ := Finset.card_eq_one.mp hdiff
    have hwDiff : w ∈ profile.sharedResidual \ D := by simp [hdiff]
    have hwT := (Finset.mem_sdiff.mp hwDiff).1
    have hwD := (Finset.mem_sdiff.mp hwDiff).2
    have hsplit : D ∪ {w} = profile.sharedResidual := by
      rw [← hdiff]
      exact Finset.union_sdiff_of_subset hD
    obtain ⟨_, hPT, hJT, _hPK, _hJK, hTK⟩ := profile.shared_residual_geometry
    have hstock : profile.sharedResidual ∪ {p, profile.d} ∪ {profile.x, profile.beta} = profile.core := by
      ext g
      simp only [ThreePairProfile.sharedResidual, ThreePairProfile.core,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hpart : ({w} : Finset Good) ∪ {p, profile.d} ∪ {profile.x, profile.beta} ∪ D = profile.core := by
      rw [← hstock, ← hsplit]
      ext g
      simp only [Finset.mem_union, Finset.mem_singleton]
      tauto
    exact hnone (shared_two_private_suffix_completion v hv X hXd hXe hmax p profile data hnone
      entry k tau w hT hgainTau hprivateTau right pt hRT hHT D hDcard.le (hD.trans hTK)
      hgainD (hTK hwT) hpart
      (fun hwP => Finset.disjoint_left.mp hPT hwP hwT)
      (fun hwJ => Finset.disjoint_left.mp hJT hwJ hwT) hwD
      (hPT.mono_right hD) (hJT.mono_right hD))

end EFXExcessFour

#print axioms EFXExcessFour.shared_two_private_suffix_completion
#print axioms EFXExcessFour.shared_unique_a_residual_pair_bound
