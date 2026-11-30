module

public import EFXExcessFour.SharedOldSafety
public import EFXExcessFour.ForeignFavouriteCases

/-! Actual core-triple menus with both old released goods kept singleton. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_two_singletons_core_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) {profile.alpha, profile.d, profile.e})
    (A B C P : Finset Good)
    (hpartition : A ∪ B ∪ C ∪ P ∪ {profile.x, profile.beta} = profile.core ∪ {data.r, data.h})
    (hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![A, B, C, P, {profile.x, profile.beta}] k)
        (![A, B, C, P, {profile.x, profile.beta}] l))
    (hcases : ∀ k : Fin 5,
      (![A, B, C, P, {profile.x, profile.beta}] k) = {profile.alpha, profile.d, profile.e} ∨
      (![A, B, C, P, {profile.x, profile.beta}] k) = {p, profile.y} ∨
      (![A, B, C, P, {profile.x, profile.beta}] k) = {profile.x, profile.beta} ∨
      (![A, B, C, P, {profile.x, profile.beta}] k) = {data.r} ∨
      (![A, B, C, P, {profile.x, profile.beta}] k) = {data.h})
    (haccA : AcceptsThree v profile.a A {profile.alpha, profile.d, profile.e}
      {p, profile.y} {profile.x, profile.beta})
    (haccB : AcceptsThree v profile.b B {profile.alpha, profile.d, profile.e}
      {p, profile.y} {profile.x, profile.beta})
    (haccC : AcceptsThree v profile.c C {profile.alpha, profile.d, profile.e}
      {p, profile.y} {profile.x, profile.beta})
    (haccP : AcceptsThree v data.s P {profile.alpha, profile.d, profile.e}
      {p, profile.y} {profile.x, profile.beta}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  let blocks : Fin 5 → Finset Good := ![A, B, C, P, {profile.x, profile.beta}]
  have hstock : ∀ k, blocks k ⊆ profile.core ∪ {data.r, data.h} := by
    have hpart : Finset.univ.biUnion blocks = profile.core ∪ {data.r, data.h} := by
      rw [biUnion_fin_five]
      exact hpartition
    intro k g hg
    rw [← hpart]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  have hlift (i : Fin n) (D : Finset Good)
      (hacc : AcceptsThree v i D {profile.alpha, profile.d, profile.e}
        {p, profile.y} {profile.x, profile.beta}) : AcceptsIndexed v i D blocks := by
    intro k g hg
    rcases hcases k with hT | hQ | hJ | hr | hh
    · change g ∈ (![A, B, C, P, {profile.x, profile.beta}] k) at hg
      change value v i ((![A, B, C, P, {profile.x, profile.beta}] k).erase g) ≤ _
      rw [hT] at hg ⊢
      exact hacc _ (Or.inl rfl) g hg
    · change g ∈ (![A, B, C, P, {profile.x, profile.beta}] k) at hg
      change value v i ((![A, B, C, P, {profile.x, profile.beta}] k).erase g) ≤ _
      rw [hQ] at hg ⊢
      exact hacc _ (Or.inr (Or.inl rfl)) g hg
    · change g ∈ (![A, B, C, P, {profile.x, profile.beta}] k) at hg
      change value v i ((![A, B, C, P, {profile.x, profile.beta}] k).erase g) ≤ _
      rw [hJ] at hg ⊢
      exact hacc _ (Or.inr (Or.inr rfl)) g hg
    · change g ∈ (![A, B, C, P, {profile.x, profile.beta}] k) at hg
      change value v i ((![A, B, C, P, {profile.x, profile.beta}] k).erase g) ≤ _
      rw [hr] at hg ⊢
      have heq := Finset.mem_singleton.mp hg
      subst g
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i D
    · change g ∈ (![A, B, C, P, {profile.x, profile.beta}] k) at hg
      change value v i ((![A, B, C, P, {profile.x, profile.beta}] k).erase g) ≤ _
      rw [hh] at hg ⊢
      have heq := Finset.mem_singleton.mp hg
      subst g
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i D
  have hQsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hJsafe := profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ data.s → i ≠ data.j →
      ∀ k g, g ∈ blocks k → value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i _ _ _ _ _
    exact hlift i (X i) (accepts_three_of_old_floor v _ _ _ _ _ hTsafe hQsafe hJsafe i le_rfl)
  have haccept : ∀ k : Fin 5, AcceptsIndexed v (![profile.a, profile.b, profile.c, data.s, data.j] k)
      (blocks k) blocks := by
    intro k
    fin_cases k
    · exact hlift profile.a A haccA
    · exact hlift profile.b B haccB
    · exact hlift profile.c C haccC
    · exact hlift data.s P haccP
    · exact hlift data.j {profile.x, profile.beta}
        (accepts_three_of_old_floor v _ _ _ _ _ hTsafe hQsafe hJsafe data.j data.gain_j.le)
  obtain ⟨Y, hYd, hYe, hcomplete, _⟩ := two_detached_suffix_menu v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s data.j data.r data.h
    data.r_singleton data.h_singleton data.rVertices data.hVertices data.rPath data.hPath
    data.paths_disjoint A B C P {profile.x, profile.beta} hstock hdisjoint hremaining haccept
  exact ⟨Y, hYd, hcomplete hpartition, hYe⟩

set_option maxHeartbeats 800000 in
theorem ThreePairProfile.shared_core_triple_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    (({h} : Finset Good) ∪ {r} ∪ {profile.alpha, profile.d, profile.e} ∪
        {p, profile.y} ∪ {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
      (∀ k l : Fin 5, k ≠ l →
        Disjoint (![({h} : Finset Good), {r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] k)
          (![({h} : Finset Good), {r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] l))) ∧
    (({r} : Finset Good) ∪ {p, profile.y} ∪ {h} ∪ {profile.alpha, profile.d, profile.e} ∪
        {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
      (∀ k l : Fin 5, k ≠ l →
        Disjoint (![({r} : Finset Good), {p, profile.y}, {h},
          {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] k)
          (![({r} : Finset Good), {p, profile.y}, {h},
          {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] l))) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
  constructor <;> constructor
  all_goals first
    | (apply five_blocks_pairwise
       all_goals
         simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
           Finset.mem_insert, Finset.mem_singleton, not_or]
         aesop)
    | (ext g
       simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
       tauto)

theorem shared_b_alternative_triple_below_entry
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∀ g ∈ ({profile.alpha, profile.d, profile.e} : Finset Good),
      value v profile.b (({profile.alpha, profile.d, profile.e} : Finset Good).erase g) ≤ v profile.b data.r := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have had : profile.alpha ≠ profile.d := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hya : profile.y ≠ profile.alpha := by aesop
  have hstrong := (shared_source_b_other_entry_bounds v hv X hXd hXe hmax p profile data hnone).2
  have hdY := data.favourite_b profile.d (by simp [ThreePairProfile.core])
  have heY := data.favourite_b profile.e (by simp [ThreePairProfile.core])
  have hAD : value v profile.b {profile.alpha, profile.d} ≤ v profile.b data.r := by
    simp [value, had, hya] at hstrong ⊢
    linarith
  have hAE : value v profile.b {profile.alpha, profile.e} ≤ v profile.b data.r := by
    simp [value, hae, hya] at hstrong ⊢
    linarith
  have hC := data.c_pair_cut_bound hv hXd hXe hmax profile.b Relation.ReflTransGen.refl
  have hthreshold : data.threshold profile.b = profile.coreMaximum v profile.b := by
    simp [SharedEntryData.threshold, priorityThreshold, not_lt_of_ge data.q_before_b.le]
  rw [hthreshold] at hC
  have hmaxB := (profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have hDE : value v profile.b {profile.d, profile.e} ≤ v profile.b data.r := by
    simpa only [profile.bundle_c] using (hC.trans_le hmaxB).le.trans hrB.le
  exact triple_deletion_bound_at_observer v profile.b profile.alpha profile.d profile.e _
    had hae profile.pair_c_ne hAD hAE hDE

/-- A globally old-safe alternative triple forces the original holder
to reject its alpha,d deletion against Q. The conclusion is obtained by
a complete menu with r and h both singleton, not a priority comparison. -/
theorem shared_safe_alternative_triple_forces_holder
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) {profile.alpha, profile.d, profile.e}) :
    value v data.s {p, profile.y} < value v data.s {profile.alpha, profile.d} ∧
      v data.s profile.y + v data.s profile.e < v data.s profile.alpha := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨_, hmaxP, hCsmall⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  obtain ⟨_, hAlphaD, _, _⟩ := shared_holder_target_dominance v hv X hXd hXe hmax p profile data hnone
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have had : profile.alpha ≠ profile.d := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hsmall (u z : Good) (hu : u ∈ profile.core) (hz : z ∈ profile.core) :
      ({u, z} : Finset Good) ⊆ profile.core :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hz⟩
  have hQK := hsmall p profile.y (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hJK := hsmall profile.x profile.beta (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hQsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hJsafe := profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hQAD : value v data.s {p, profile.y} < value v data.s {profile.alpha, profile.d} := by
    apply lt_of_not_ge
    intro htest
    obtain ⟨hpart, hdisj⟩ := (profile.shared_core_triple_geometry data.r data.h
      (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
      (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
      (data.goods_distinct hXd)).1
    have hcases : ∀ k : Fin 5,
        (![({data.h} : Finset Good), {data.r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] k) = {profile.alpha, profile.d, profile.e} ∨
        (![({data.h} : Finset Good), {data.r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] k) = {p, profile.y} ∨
        (![({data.h} : Finset Good), {data.r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] k) = {profile.x, profile.beta} ∨
        (![({data.h} : Finset Good), {data.r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] k) = {data.r} ∨
        (![({data.h} : Finset Good), {data.r}, {profile.alpha, profile.d, profile.e},
          {p, profile.y}, {profile.x, profile.beta}] k) = {data.h} := by
      intro k
      fin_cases k <;> simp
    apply hnone
    refine shared_two_singletons_core_menu_completion v hv X hXd hXe hmax p profile data hTsafe
      {data.h} {data.r} {profile.alpha, profile.d, profile.e} {p, profile.y} hpart hdisj hcases
      ?_ ?_ ?_ ?_
    · exact accepts_three_of_old_floor v _ _ _ _ _ hTsafe hQsafe hJsafe profile.a
        (by simpa only [value_singleton] using data.gain_h_a.le)
    · apply accepts_triple_and_core_pairs v hnonneg X p profile profile.b {data.r}
        {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta}
        Finset.card_le_two Finset.card_le_two hQK hJK
      · simpa only [value_singleton] using
          shared_b_alternative_triple_below_entry v hv X hXd hXe hmax p profile data hnone
      · intro g hg
        simpa only [value_singleton] using (data.favourite_b g hg).trans
          (shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone).le
    · have hCT : X profile.c ⊆ ({profile.alpha, profile.d, profile.e} : Finset Good) := by
        rw [profile.bundle_c]
        exact Finset.subset_insert _ _
      exact accepts_three_of_old_floor v _ _ _ _ _ hTsafe hQsafe hJsafe profile.c
        (value_mono v hnonneg profile.c hCT)
    · have hpQ := individual_le_pair_left v hnonneg data.s p profile.y
      have hCQ : value v data.s (X profile.c) ≤ value v data.s {p, profile.y} := hCsmall.le.trans hpQ
      have hAEC : value v data.s {profile.alpha, profile.e} ≤ value v data.s (X profile.c) := by
        simpa [profile.bundle_c, value, hae, profile.pair_c_ne] using
          add_le_add_right hAlphaD.le (v data.s profile.e)
      apply accepts_triple_and_core_pairs v hnonneg X p profile data.s {p, profile.y}
        {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta}
        Finset.card_le_two Finset.card_le_two hQK hJK
      · exact triple_deletion_bound_at_observer v data.s profile.alpha profile.d profile.e _
          had hae profile.pair_c_ne htest (hAEC.trans hCQ) (by simpa only [profile.bundle_c] using hCQ)
      · intro g hg
        exact (profile.individual_le_coreMaximum v data.s g hg).trans (hmaxP.symm ▸ hpQ)
  have hpy := profile.pool_pair_value v data.s profile.b profile.y (by simp [profile.bundle_b])
  have hconc : v data.s profile.y + v data.s profile.e < v data.s profile.alpha := by
    rw [hpy] at hQAD
    simp [value, had] at hQAD
    simp [profile.bundle_c, value, profile.pair_c_ne] at hCsmall
    linarith
  exact ⟨hQAD, hconc⟩

theorem shared_opposite_x_holder_concentration
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hgainT : value v t (X t) < value v t {p, profile.x})
    (i : Fin n) (hi : data.RSupported i)
    (hgainI : value v i (X i) < value v i {profile.y, profile.e}) :
    value v data.s {p, profile.y} < value v data.s {profile.alpha, profile.d} ∧
      v data.s profile.y + v data.s profile.e < v data.s profile.alpha :=
  shared_safe_alternative_triple_forces_holder v hv X hXd hXe hmax p profile data hnone
    (shared_opposite_x_alternative_triple_safe v hv X hXd hXe hmax p profile data hnone
      t ht hnotAt hnotBt hgainT i hi hgainI)

theorem shared_anchor_b_alternative_triple_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hcQ : Relation.ReflTransGen (Envy v X) profile.c data.q) :
    ∀ g ∈ ({profile.alpha, profile.d, profile.e} : Finset Good),
      value v profile.b (({profile.alpha, profile.d, profile.e} : Finset Good).erase g) ≤
        v profile.b profile.y := by
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hcQ
  have hpair := (shared_cut_second_pool_bounds v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices right data.anchorPath pc
    data.gain_q profile.b Relation.ReflTransGen.refl).2
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) data.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge data.q_before_b.le]
  rw [hthreshold] at hpair
  have hmaxB := (profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hya : profile.y ≠ profile.alpha := by aesop
  have had : profile.alpha ≠ profile.d := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hbd : profile.beta ≠ profile.d := by tauto
  have hbe : profile.beta ≠ profile.e := by tauto
  have hAlphaBeta : v profile.b profile.alpha < v profile.b profile.beta := by
    have hstrong := (shared_source_b_other_entry_bounds v hv X hXd hXe hmax p profile data hnone).2
    have hr := data.private_r profile.b profile.ab.symm
    simp [value, hya] at hstrong
    simp [profile.bundle_b, value, profile.pair_b_ne] at hr
    linarith
  have hAD : value v profile.b {profile.alpha, profile.d} ≤ v profile.b profile.y := by
    have hbdY := (hpair profile.beta (by simp) profile.d (by simp)).trans_le hmaxB
    have hcompare : value v profile.b {profile.alpha, profile.d} ≤
        value v profile.b {profile.beta, profile.d} := by
      simpa [value, had, hbd] using add_le_add_right hAlphaBeta.le (v profile.b profile.d)
    exact hcompare.trans hbdY.le
  have hAE : value v profile.b {profile.alpha, profile.e} ≤ v profile.b profile.y := by
    have hbeY := (hpair profile.beta (by simp) profile.e (by simp)).trans_le hmaxB
    have hcompare : value v profile.b {profile.alpha, profile.e} ≤
        value v profile.b {profile.beta, profile.e} := by
      simpa [value, hae, hbe] using add_le_add_right hAlphaBeta.le (v profile.b profile.e)
    exact hcompare.trans hbeY.le
  have hDE := ((hpair profile.d (by simp) profile.e (by simp)).trans_le hmaxB).le
  exact triple_deletion_bound_at_observer v profile.b profile.alpha profile.d profile.e _
    had hae profile.pair_c_ne hAD hAE hDE

/-- When q has shared a/c ancestry, the actual original two suffixes
put the safe triple at s and complete the allocation. No old guard path
or old guard priority is used in this allocation. -/
theorem shared_anchor_safe_alternative_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hcQ : Relation.ReflTransGen (Envy v X) profile.c data.q)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) {profile.alpha, profile.d, profile.e}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hQAD, _⟩ := shared_safe_alternative_triple_forces_holder v hv X hXd hXe hmax p profile
    data hnone hTsafe
  obtain ⟨_, hmaxP, _⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  obtain ⟨hpart, hdisj⟩ := (profile.shared_core_triple_geometry data.r data.h
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)).2
  have hQK : ({p, profile.y} : Finset Good) ⊆ profile.core :=
    Finset.insert_subset_iff.mpr ⟨by simp [ThreePairProfile.core],
      Finset.singleton_subset_iff.mpr (by simp [ThreePairProfile.core])⟩
  have hJK := profile.shared_residual_geometry.2.2.2.2.1
  have hQsafe := profile.core_small_safe v hv hXd hXe hmax _ Finset.card_le_two hQK
  have hJsafe := profile.core_small_safe v hv hXd hXe hmax _ Finset.card_le_two hJK
  have hcases : ∀ k : Fin 5,
      (![({data.r} : Finset Good), {p, profile.y}, {data.h},
        {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] k) = {profile.alpha, profile.d, profile.e} ∨
      (![({data.r} : Finset Good), {p, profile.y}, {data.h},
        {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] k) = {p, profile.y} ∨
      (![({data.r} : Finset Good), {p, profile.y}, {data.h},
        {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] k) = {profile.x, profile.beta} ∨
      (![({data.r} : Finset Good), {p, profile.y}, {data.h},
        {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] k) = {data.r} ∨
      (![({data.r} : Finset Good), {p, profile.y}, {data.h},
        {profile.alpha, profile.d, profile.e}, {profile.x, profile.beta}] k) = {data.h} := by
    intro k
    fin_cases k <;> simp
  refine shared_two_singletons_core_menu_completion v hv X hXd hXe hmax p profile data hTsafe
    {data.r} {p, profile.y} {data.h} {profile.alpha, profile.d, profile.e} hpart hdisj hcases
    ?_ ?_ ?_ ?_
  · exact accepts_three_of_old_floor v _ _ _ _ _ hTsafe hQsafe hJsafe profile.a
      (by simpa only [value_singleton] using data.gain_r_a.le)
  · have hyOwn : v profile.b profile.y ≤ value v profile.b {p, profile.y} := by
      simpa only [Finset.pair_comm profile.y p] using
        individual_le_pair_left v hnonneg profile.b profile.y p
    apply accepts_triple_and_core_pairs v hnonneg X p profile profile.b {p, profile.y}
      {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta}
      Finset.card_le_two Finset.card_le_two hQK hJK
    · intro g hg
      exact (shared_anchor_b_alternative_triple_bound v hv X hXd hXe hmax p profile data hnone hcQ g hg).trans hyOwn
    · exact fun g hg => (data.favourite_b g hg).trans hyOwn
  · exact accepts_three_of_old_floor v _ _ _ _ _ hTsafe hQsafe hJsafe profile.c
      (by simpa only [value_singleton] using data.gain_h_c.le)
  · have hADT : ({profile.alpha, profile.d} : Finset Good) ⊆ {profile.alpha, profile.d, profile.e} := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      tauto
    have hPT := (individual_le_pair_left v hnonneg data.s p profile.y).trans
      (hQAD.le.trans (value_mono v hnonneg data.s hADT))
    apply accepts_triple_and_core_pairs v hnonneg X p profile data.s {profile.alpha, profile.d, profile.e}
      {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta}
      Finset.card_le_two Finset.card_le_two hQK hJK
    · intro g _
      exact value_mono v hnonneg data.s (Finset.erase_subset g _)
    · intro g hg
      exact (profile.individual_le_coreMaximum v data.s g hg).trans (hmaxP.symm ▸ hPT)

/-- The final r-supported deletion is excluded by an actual opposite
target in A. The alpha case uses three detached paths; the x case is
closed by the fixed cut or the complete shared-anchor menu. -/
theorem shared_r_y_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i) : value v i {profile.y, profile.e} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainI
  have hbDead : DeadSource v X p profile.swapBC profile.swapBC.c := by
    change DeadSource v X p profile.swapBC profile.b
    simpa only [DeadSource, CoreActive, profile.allocatedCore_swapBC] using data.dead_b
  obtain ⟨hCA, _⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p profile.swapBC
    data.source_a data.source_c hbDead
  obtain ⟨t, g, ht, hgA, _, hgainT⟩ := source_edge_best_target v X p profile.free
    profile.c profile.a hCA
  have hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t := by
    intro hAt
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨t, g, hAt, hgA, hgainT⟩
  have hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t := by
    intro hBt
    exact data.dead_b t hBt ⟨g, (profile.mem_allocatedCore_iff g).mpr
      ⟨profile.a, by simp, hgA⟩, hgainT⟩
  simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hgA
  rcases hgA with hgx | hga
  · subst g
    have hTsafe := shared_opposite_x_alternative_triple_safe v hv X hXd hXe hmax p profile data hnone
      t ht hnotAt hnotBt hgainT i hi hgainI
    by_cases hcQ : Relation.ReflTransGen (Envy v X) profile.c data.q
    · exact hnone (shared_anchor_safe_alternative_completion v hv X hXd hXe hmax p profile
        data hnone hcQ hTsafe)
    · have hholder := (shared_safe_alternative_triple_forces_holder v hv X hXd hXe hmax p profile
        data hnone hTsafe).1
      have hsCut := data.s_in_cut hv hXd hXe hmax hnone
      obtain ⟨hthreshold, _⟩ := data.later_threshold hv hXd hXe hmax data.s hsCut
        (data.q_lt_s hv hXd hXe hmax hnone)
      obtain ⟨_, hmaxP, _⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
      obtain ⟨cVertices, pc⟩ := exists_simple_directed_path (Envy v X) data.c_reaches_guard
      have hnames := profile.distinct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        not_false_eq_true, and_true, not_or] at hnames
      have had : profile.alpha ≠ profile.d := by tauto
      have hsub : ({profile.alpha, profile.d} : Finset Good) ⊆ {profile.alpha, profile.d, profile.e} := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        tauto
      have hcut := disjoint_guard_complementary_pair_bound v hv X hXd hXe hmax p profile
        data.source_a data.source_b data.source_c data.q data.j data.anchorVertices cVertices
        data.anchorPath pc (Or.inl hcQ) data.gain_q data.gain_j {profile.alpha, profile.d}
        hsub (by simp [had]) data.s hsCut
      change value v data.s {profile.alpha, profile.d} < data.threshold data.s at hcut
      rw [hthreshold, hmaxP] at hcut
      have hpQ := individual_le_pair_left v (positive_nonnegative v hv) data.s p profile.y
      exact not_lt_of_ge (hcut.le.trans hpQ) hholder
  · subst g
    exact not_lt_of_ge (shared_r_y_e_opposite_alpha_bound v hv X hXd hXe hmax p profile data
      hnone t ht hnotAt hnotBt hgainT i hi) hgainI

theorem shared_r_residual_triple_deletions
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i) :
    ∀ g ∈ profile.sharedResidual,
      value v i (profile.sharedResidual.erase g) ≤ value v i (X i) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  exact triple_deletion_bound_at_observer v i profile.alpha profile.y profile.e _
    (by tauto) (by tauto) (by tauto)
    (shared_r_alpha_y_bound v hv X hXd hXe hmax p profile data hnone i hi)
    (shared_r_alpha_e_bound v hv X hXd hXe hmax p profile data hnone i hi)
    (shared_r_y_e_bound v hv X hXd hXe hmax p profile data hnone i hi)

theorem shared_r_residual_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i) (D : Finset Good)
    (hD : D ⊆ profile.sharedResidual) (hcard : D.card ≤ 2) :
    value v i D ≤ value v i (X i) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hay : profile.alpha ≠ profile.y := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have hTcard : profile.sharedResidual.card = 3 := by simp [ThreePairProfile.sharedResidual, hay, hae, hye]
  have hdiff : (profile.sharedResidual \ D).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hD, hTcard]
    omega
  obtain ⟨g, hg⟩ := hdiff
  have hgT := (Finset.mem_sdiff.mp hg).1
  have hgD := (Finset.mem_sdiff.mp hg).2
  have hsub : D ⊆ profile.sharedResidual.erase g := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun heq => hgD (heq ▸ hz), hD hz⟩
  exact (value_mono v (positive_nonnegative v hv) i hsub).trans
    (shared_r_residual_triple_deletions v hv X hXd hXe hmax p profile data hnone i hi g hgT)

end EFXExcessFour

#print axioms EFXExcessFour.shared_two_singletons_core_menu_completion
#print axioms EFXExcessFour.shared_b_alternative_triple_below_entry
#print axioms EFXExcessFour.shared_opposite_x_holder_concentration
#print axioms EFXExcessFour.shared_r_residual_pair_bound
