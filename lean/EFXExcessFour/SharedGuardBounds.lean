module

public import EFXExcessFour.SharedHolderTests
public import EFXExcessFour.RegionalBounds

/-! Old-region and old-deletion bounds in the fixed shared-entry setting. -/

@[expose] public section

namespace EFXExcessFour

theorem three_reachable_small_improvement
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n)
    (hra : Relation.ReflTransGen (Envy v X) profile.a ra)
    (hrb : Relation.ReflTransGen (Envy v X) profile.b rb)
    (hrc : Relation.ReflTransGen (Envy v X) profile.c rc)
    (hab : (¬ Relation.ReflTransGen (Envy v X) profile.a rb) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.b ra))
    (hac : (¬ Relation.ReflTransGen (Envy v X) profile.a rc) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.c ra))
    (hbc : (¬ Relation.ReflTransGen (Envy v X) profile.b rc) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.c rb))
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAK : A ⊆ profile.core) (hBK : B ⊆ profile.core) (hCK : C ⊆ profile.core)
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2) (hCc : C.card ≤ 2)
    (hgainA : value v ra (X ra) < value v ra A)
    (hweakB : value v rb (X rb) ≤ value v rb B)
    (hweakC : value v rc (X rc) ≤ value v rc C) : False := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hra
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hrb
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hrc
  have hab' : ∀ i, i ∈ left → i ∈ middle → False := by
    rcases hab with hab | hab
    · exact simple_paths_disjoint_of_unreachable pa pb hab
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pb pa hab i hj hi
  have hac' : ∀ i, i ∈ left → i ∈ right → False := by
    rcases hac with hac | hac
    · exact simple_paths_disjoint_of_unreachable pa pc hac
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pc pa hac i hj hi
  have hbc' : ∀ i, i ∈ middle → i ∈ right → False := by
    rcases hbc with hbc | hbc
    · exact simple_paths_disjoint_of_unreachable pb pc hbc
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pc pb hbc i hj hi
  have hsafeA := profile.core_small_safe v hv hXd hXe hmax A hAc hAK
  have hsafeB := profile.core_small_safe v hv hXd hXe hmax B hBc hBK
  have hsafeC := profile.core_small_safe v hv hXd hXe hmax C hCc hCK
  exact three_path_menu_priority_contradiction v (positive_nonnegative v hv) X hXd hXe hmax
    p profile ra rb rc left middle right pa pb pc hab' hac' hbc' A B C hAB hAC hBC
    (Finset.union_subset (Finset.union_subset hAK hBK) hCK) hsafeA hsafeB hsafeC
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeA hsafeB hsafeC ra hgainA.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeA hsafeB hsafeC rb hweakB)
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeA hsafeB hsafeC rc hweakC)
    ra (fun _ => hgainA.le) (fun _ => hweakB) (fun _ => hweakC) (Or.inl ⟨rfl, hgainA⟩)

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

def RSupported (data : SharedEntryData v X p profile) (i : Fin n) : Prop :=
  Relation.ReflTransGen (Envy v X) data.entryR i

theorem r_supported_a_reached (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : data.RSupported i) : Relation.ReflTransGen (Envy v X) profile.a i := by
  have hedge : Envy v X profile.a data.entryR := by
    change value v profile.a (X profile.a) < value v profile.a (X data.entryR)
    simpa only [data.r_singleton, value_singleton] using data.gain_r_a
  exact Relation.ReflTransGen.head hedge hi

theorem r_supported_not_source (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : data.RSupported i) : i ≠ profile.a ∧ i ≠ profile.b ∧ i ≠ profile.c := by
  obtain ⟨left, path⟩ := exists_simple_directed_path (Envy v X) hi
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
  exact ⟨fun heq => simple_path_avoids_distinct_source path data.source_a hra (heq ▸ path.finish_mem),
    fun heq => simple_path_avoids_distinct_source path data.source_b hrb (heq ▸ path.finish_mem),
    fun heq => simple_path_avoids_distinct_source path data.source_c hrc (heq ▸ path.finish_mem)⟩

theorem r_supported_path_disjoint_h [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (left : List (Fin n)) (path : SimpleDirectedPath (Envy v X) data.entryR i left) :
    ∀ k, k ∈ left → k ∈ data.hVertices → False := by
  intro k hkL hkH
  exact data.h_path_outside hv hXd hXe hmax k hkH
    (data.r_descendant_in_cut hv hXd hXe hmax hnone k (path.reaches_mem k hkL))

theorem not_b_guard (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X) :
    ¬ Relation.ReflTransGen (Envy v X) profile.b data.j := by
  intro hjB
  have hqActive : CoreActive v X p profile data.q :=
    ⟨profile.y, by simp [ThreePairProfile.allocatedCore], data.gain_q⟩
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b data.q :=
    fun h => data.dead_b data.q h hqActive
  exact data.h_path_outside hv hXd hXe hmax data.j data.hPath.finish_mem
    (target_region_subset_original_cut v hv X hXd hXe hmax p profile data.source_a
      data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q hnotBq hjB)

end SharedEntryData

/-- An arbitrary old r-supported preferred pair may replace the first
fixed terminal. The new path is derived and separated from the h suffix
using the original alternating cut. -/
theorem shared_r_supported_small_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i) (D : Finset Good)
    (hDcard : D.card ≤ 2) (hDcore : D ⊆ profile.core)
    (hgainD : value v i (X i) < value v i D) (A B C : Finset Good)
    (hpartition : A ∪ B ∪ C ∪ D ∪ {profile.x, profile.beta} = profile.core ∪ {data.r, data.h})
    (hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![A, B, C, D, {profile.x, profile.beta}] k)
        (![A, B, C, D, {profile.x, profile.beta}] l))
    (hshapeA : (∃ g, A = {g}) ∨ A.card ≤ 2 ∧ A ⊆ profile.core ∪ {data.r})
    (hshapeB : (∃ g, B = {g}) ∨ B.card ≤ 2 ∧ B ⊆ profile.core ∪ {data.r})
    (hshapeC : (∃ g, C = {g}) ∨ C.card ≤ 2 ∧ C ⊆ profile.core ∪ {data.r})
    (hcoverA : ∀ g ∈ profile.core ∪ {data.r}, v profile.a g ≤ value v profile.a A)
    (hcoverB : ∀ g ∈ profile.core ∪ {data.r}, v profile.b g ≤ value v profile.b B)
    (hcoverC : ∀ g ∈ profile.core ∪ {data.r}, v profile.c g ≤ value v profile.c C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨left, path⟩ := exists_simple_directed_path (Envy v X) hi
  have hdisj := data.r_supported_path_disjoint_h hv hXd hXe hmax hnone i left path
  have hshape : ∀ k : Fin 5,
      (∃ g, (![A, B, C, D, {profile.x, profile.beta}] k) = {g}) ∨
      (![A, B, C, D, {profile.x, profile.beta}] k).card ≤ 2 ∧
      (![A, B, C, D, {profile.x, profile.beta}] k) ⊆ profile.core ∪ {data.r} := by
    intro k
    fin_cases k
    · exact hshapeA
    · exact hshapeB
    · exact hshapeC
    · exact Or.inr ⟨hDcard, hDcore.trans Finset.subset_union_left⟩
    · exact small_pair_tail_shape _ profile.x profile.beta
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hremaining : ∀ k, k ≠ profile.a → k ≠ profile.b → k ≠ profile.c → k ≠ i → k ≠ data.j →
      ∀ g ∈ profile.core ∪ {data.r}, v k g ≤ value v k (X k) := by
    intro k hka _ _ _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile k (X k) data.r le_rfl
      (data.private_r k hka)
  have hcover : ∀ k : Fin 5, ∀ g ∈ profile.core ∪ {data.r},
      v (![profile.a, profile.b, profile.c, i, data.j] k) g ≤
        value v (![profile.a, profile.b, profile.c, i, data.j] k)
          (![A, B, C, D, {profile.x, profile.beta}] k) := by
    intro k
    fin_cases k
    · exact hcoverA
    · exact hcoverB
    · exact hcoverC
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile i D data.r hgainD.le
        ((data.private_r i (data.r_supported_not_source i hi).1).trans hgainD.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j
        {profile.x, profile.beta} data.r data.gain_j.le
        ((data.private_r data.j data.j_not_source.1).trans data.gain_j.le)
  exact two_detached_small_menu_completion v (positive_nonnegative v hv) X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH i data.j data.r data.h
    data.r_singleton data.h_singleton left data.hVertices path data.hPath hdisj A B C D
    {profile.x, profile.beta} (profile.core ∪ {data.r}) hpartition hdisjoint hshape hremaining hcover

theorem ThreePairProfile.shared_r_alpha_y_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    ({h} : Finset Good) ∪ {r, p} ∪ X profile.c ∪ {profile.alpha, profile.y} ∪
      {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({h} : Finset Good), {r, p}, X profile.c,
        {profile.alpha, profile.y}, {profile.x, profile.beta}] k)
        (![({h} : Finset Good), {r, p}, X profile.c,
        {profile.alpha, profile.y}, {profile.x, profile.beta}] l)) := by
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

/-- The first old deletion is impossible on every r-supported suffix,
including suffixes with additional c ancestry and zero-length suffixes. -/
theorem shared_r_alpha_y_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i) :
    value v i {profile.alpha, profile.y} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgain
  have hnonneg := positive_nonnegative v hv
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  obtain ⟨hpart, hdisj⟩ := profile.shared_r_alpha_y_geometry data.r data.h
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  apply hnone
  refine shared_r_supported_small_completion v hv X hXd hXe hmax p profile data hnone i hi
    {profile.alpha, profile.y} Finset.card_le_two
    (Finset.insert_subset_iff.mpr ⟨by simp [ThreePairProfile.core],
      Finset.singleton_subset_iff.mpr (by simp [ThreePairProfile.core])⟩) hgain
    {data.h} {data.r, p} (X profile.c) hpart hdisj (Or.inl ⟨data.h, rfl⟩)
    (small_pair_tail_shape _ data.r p (by simp) (by simp [ThreePairProfile.core])) ?_ ?_ ?_ ?_
  · rw [profile.bundle_c]
    exact small_pair_tail_shape _ profile.d profile.e
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
    · simpa only [value_singleton] using data.gain_h_a.le
    · simpa only [value_singleton] using horder.le
  · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r p
    exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, p} data.r
      (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
        (hrB.le.trans hrOwn)) hrOwn
  · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c (X profile.c) data.r
      le_rfl (data.private_r profile.c profile.ac.symm)

def ThreePairProfile.sharedResidual
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) : Finset Good :=
  {profile.alpha, profile.y, profile.e}

theorem ThreePairProfile.shared_residual_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint ({p, profile.d} : Finset Good) {profile.x, profile.beta} ∧
      Disjoint ({p, profile.d} : Finset Good) profile.sharedResidual ∧
      Disjoint ({profile.x, profile.beta} : Finset Good) profile.sharedResidual ∧
      ({p, profile.d} : Finset Good) ⊆ profile.core ∧
      ({profile.x, profile.beta} : Finset Good) ⊆ profile.core ∧
      profile.sharedResidual ⊆ profile.core := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [ThreePairProfile.sharedResidual, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [ThreePairProfile.sharedResidual, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  all_goals
    intro g hg
    simp only [ThreePairProfile.sharedResidual, ThreePairProfile.core,
      Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto

/-- Every pair in the residual triple is old-unpreferred on b's whole
old region. The contradiction uses three actual disjoint source paths. -/
theorem shared_b_residual_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (D : Finset Good) (hD : D ⊆ profile.sharedResidual) (hDcard : D.card ≤ 2) :
    value v i D ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainD
  obtain ⟨hQJ, hQT, hJT, hQK, hJK, hTK⟩ := profile.shared_residual_geometry
  exact three_reachable_small_improvement v hv X hXd hXe hmax p profile data.s i data.j
    data.a_reaches_holder hi data.c_reaches_guard (Or.inr data.not_b_s)
    (Or.inr data.not_c_s) (Or.inl (data.not_b_guard hv hXd hXe hmax))
    {p, profile.d} D {profile.x, profile.beta} (hQT.mono_right hD) hQJ
    (hJT.symm.mono_left hD) hQK (hD.trans hTK) hJK
    Finset.card_le_two hDcard Finset.card_le_two data.gain_s hgainD.le data.gain_j.le

/-- The original active pair at s forbids the alpha,e switch on the
whole c region, including its source. -/
theorem shared_c_alpha_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i) :
    value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hsub : ({profile.alpha, profile.e} : Finset Good) ⊆ X profile.c ∪ X profile.a := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact Finset.mem_union_right _ (by simp [profile.bundle_a])
    · subst g
      exact Finset.mem_union_left _ (by simp [profile.bundle_c])
  have hnotD : profile.d ∉ ({profile.alpha, profile.e} : Finset Good) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  exact regional_residual_pair_bound_without_third_source v hv X hXd hXe hmax p
    profile.rotate.rotate data.s data.a_reaches_holder profile.d (by
      change profile.d ∈ X profile.c
      simp [profile.bundle_c]) data.gain_s i hi {profile.alpha, profile.e}
    hsub Finset.card_le_two hnotD

theorem shared_r_alpha_e_after_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : data.RSupported i)
    (hgain : value v i (X i) < value v i {profile.alpha, profile.e}) : profile.b < i := by
  have hnonneg := positive_nonnegative v hv
  have hDsub : ({profile.alpha, profile.e} : Finset Good) ⊆ profile.sharedResidual := by
    intro g hg
    simp only [ThreePairProfile.sharedResidual, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hnotBi : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hiB
    exact not_lt_of_ge (shared_b_residual_pair_bound v hv X hXd hXe hmax p profile data
      i hiB {profile.alpha, profile.e} hDsub Finset.card_le_two) hgain
  have hnotCi : ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
    intro hiC
    exact not_lt_of_ge (shared_c_alpha_e_bound v hv X hXd hXe hmax p profile data i hiC) hgain
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) (data.r_supported_a_reached i hi)
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) data.c_reaches_guard
  have hbL := simple_path_avoids_distinct_source pa data.source_b profile.ab
  have hbR := simple_path_avoids_distinct_source pc data.source_b profile.bc.symm
  have hpaths : ∀ k, k ∈ left → k ∈ right → False :=
    fun k hkL hkR => simple_paths_disjoint_of_unreachable pc pa hnotCi k hkR hkL
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hDY : Disjoint ({profile.alpha, profile.e} : Finset Good) {profile.y} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_singleton]
    aesop
  have hDJ : Disjoint ({profile.alpha, profile.e} : Finset Good) {profile.x, profile.beta} :=
    profile.shared_residual_geometry.2.2.1.symm.mono_left hDsub
  have hYJ : Disjoint ({profile.y} : Finset Good) {profile.x, profile.beta} := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hDK := hDsub.trans profile.shared_residual_geometry.2.2.2.2.2
  have hYK : ({profile.y} : Finset Good) ⊆ profile.core := by simp [ThreePairProfile.core]
  have hJK := profile.shared_residual_geometry.2.2.2.2.1
  have hDsafe := profile.core_small_safe v hv hXd hXe hmax _ Finset.card_le_two hDK
  have hYsafe := singleton_safe v _ (fun k => value_nonnegative v hnonneg k (X k)) profile.y
  have hJsafe := profile.core_small_safe v hv hXd hXe hmax _ Finset.card_le_two hJK
  have haccB : AcceptsThree v profile.b {profile.y}
      {profile.alpha, profile.e} {profile.y} {profile.x, profile.beta} := by
    apply accepts_three_of_small_tails v hnonneg profile.b {profile.y}
      {profile.alpha, profile.e} {profile.y} {profile.x, profile.beta} profile.core
    · intro k
      fin_cases k
      · exact Or.inr ⟨Finset.card_le_two, hDK⟩
      · exact Or.inl ⟨profile.y, rfl⟩
      · exact Or.inr ⟨Finset.card_le_two, hJK⟩
    · simpa only [value_singleton] using data.favourite_b
  by_contra hnot
  have hib : i < profile.b := lt_of_le_of_ne (le_of_not_gt hnot)
    (data.r_supported_not_source i hi).2.1
  exact three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    i profile.b data.j left [profile.b] right pa (SimpleDirectedPath.single _) pc
    (fun k hkL hkB => hbL ((List.mem_singleton.mp hkB) ▸ hkL)) hpaths
    (fun k hkB hkR => hbR ((List.mem_singleton.mp hkB) ▸ hkR))
    {profile.alpha, profile.e} {profile.y} {profile.x, profile.beta} hDY hDJ hYJ
    (Finset.union_subset (Finset.union_subset hDK hYK) hJK) hDsafe hYsafe hJsafe
    (accepts_three_of_old_floor v _ _ _ _ _ hDsafe hYsafe hJsafe i hgain.le) haccB
    (accepts_three_of_old_floor v _ _ _ _ _ hDsafe hYsafe hJsafe data.j data.gain_j.le)
    i (fun _ => hgain.le) (fun h => (lt_asymm hib h).elim) (fun _ => data.gain_j.le)
    (Or.inl ⟨rfl, hgain⟩)

/-- The second old deletion is excluded only after its original-priority
gate has made the later core threshold applicable. -/
theorem shared_r_alpha_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i) :
    value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgain
  have hbi := shared_r_alpha_e_after_b v hv X hXd hXe hmax p profile data i hi hgain
  have hiCut := data.r_descendant_in_cut hv hXd hXe hmax hnone i hi
  obtain ⟨_, hmaxI⟩ := data.later_threshold hv hXd hXe hmax i hiCut (data.q_before_b.trans hbi)
  have hreturn : value v i {p, profile.alpha} ≤ value v i (X i) := by
    apply le_of_not_gt
    intro hg
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨i, profile.alpha, data.r_supported_a_reached i hi, by simp [profile.bundle_a], hg⟩
  have hpa := profile.pool_pair_value v i profile.a profile.alpha (by simp [profile.bundle_a])
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hae : profile.alpha ≠ profile.e := by tauto
  have hay : profile.alpha ≠ profile.y := by tauto
  have hPe : v i p < v i profile.e := by
    rw [hpa] at hreturn
    have hAE : value v i {profile.alpha, profile.e} = v i profile.alpha + v i profile.e := by
      simp [value, hae]
    have hgain' := hgain
    rw [hAE] at hgain'
    linarith
  have hEy : v i profile.e ≤ v i profile.y := by
    have heMax := profile.individual_le_coreMaximum v i profile.e (by simp [ThreePairProfile.core])
    rw [hmaxI] at heMax
    rcases le_total (v i p) (v i profile.y) with hpy | hyp
    · simpa only [max_eq_right hpy] using heMax
    · rw [max_eq_left hyp] at heMax
      exact (not_le_of_gt hPe heMax).elim
  have hpair : value v i {profile.alpha, profile.e} ≤ value v i {profile.alpha, profile.y} := by
    simpa [value, hae, hay] using add_le_add_left hEy (v i profile.alpha)
  exact not_lt_of_ge (shared_r_alpha_y_bound v hv X hXd hXe hmax p profile data hnone i hi)
    (hgain.trans_le hpair)

end EFXExcessFour

#print axioms EFXExcessFour.shared_r_alpha_y_bound
#print axioms EFXExcessFour.shared_b_residual_pair_bound
#print axioms EFXExcessFour.shared_r_alpha_e_bound
