module

public import EFXExcessFour.ForkBranches

/-!
# All three old pair owners are sources

The two-source contradiction constructs the opposing-path fork from actual
preferred pool pairs. The third old pair is allowed to move intact along a
path until its owner's source property has been proved.
-/

@[expose] public section

namespace EFXExcessFour

theorem two_source_region_cover
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcEnvied : ∃ w, Envy v X w profile.c) (i : Fin n) :
    Relation.ReflTransGen (Envy v X) profile.a i ∨
    Relation.ReflTransGen (Envy v X) profile.b i := by
  obtain ⟨s, hs, hsi⟩ := maximal_source_ancestor v X hXd hXe hmax i
  rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile s hs
      with hsa | hsb | hsc
  · exact Or.inl (hsa ▸ hsi)
  · exact Or.inr (hsb ▸ hsi)
  · obtain ⟨w, hw⟩ := hcEnvied
    exact (hs w (hsc.symm ▸ hw)).elim

/-- Two paths release their old starting pairs, while the third old pair
is assigned to its actual predecessor under the same physical permutation.
This remains valid when its owner lies on a path or is an endpoint. -/
theorem two_path_menu_retaining_third_pair
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (ra rb : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pb : SimpleDirectedPath (Envy v X) profile.b rb right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (A B : Finset Good) (hAB : Disjoint A B)
    (hAC : Disjoint A (X profile.c)) (hBC : Disjoint B (X profile.c))
    (hpart : A ∪ B ∪ X profile.c = profile.core)
    (hAsafe : DeletionSafe v (fun i => value v i (X i)) A)
    (hBsafe : DeletionSafe v (fun i => value v i (X i)) B)
    (haccA : AcceptsThree v ra A A B (X profile.c))
    (haccB : AcceptsThree v rb B A B (X profile.c)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨perm, hpa, hpb, hedgeL, hedgeR, hfixed⟩ := disjoint_path_permutation pa pb hpaths
  let rc := perm.symm profile.c
  have hpc : perm rc = profile.c := perm.apply_symm_apply profile.c
  have hrca : rc ≠ ra := by
    intro heq
    have hca : profile.c = profile.a := hpc.symm.trans ((congrArg perm heq).trans hpa)
    exact profile.ac hca.symm
  have hrcb : rc ≠ rb := by
    intro heq
    have hcb : profile.c = profile.b := hpc.symm.trans ((congrArg perm heq).trans hpb)
    exact profile.bc hcb.symm
  have hbaseFloor : ∀ i, i ≠ ra → i ≠ rb → value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hia hib
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hia).le
    · by_cases hiR : i ∈ right
      · exact (hedgeR i hiR hib).le
      · rw [hfixed i hiL hiR]
  have hfloorC : value v rc (X rc) ≤ value v rc (X profile.c) := by
    simpa only [hpc] using hbaseFloor rc hrca hrcb
  have hCsafe := old_bundle_safe v X hXe profile.c
  obtain ⟨Y, hYd, hYcomplete, hYe, _, _, _, _⟩ :=
    three_block_menu_completion v hv X hXd hXe p profile perm ra rb rc hpa hpb hpc
      A B (X profile.c) hAB hAC hBC hpart hAsafe hBsafe hCsafe haccA haccB
      (accepts_three_of_old_floor v _ A B (X profile.c) (X profile.c)
        hAsafe hBsafe hCsafe rc hfloorC)
      (fun i hia hib _ => hbaseFloor i hia hib)
  exact ⟨Y, hYd, hYcomplete, hYe⟩

/-- The first two menu exits do not require the third pair owner to be a
source or off the paths. They force the opposing endpoint to accept only
the third pair in the actual three-block menu. -/
theorem first_two_fork_exits_without_third_source
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (xi zeta : Fin n)
    (hAz : Relation.ReflTransGen (Envy v X) profile.a zeta)
    (hBxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi)
    (hgainP : value v zeta (X zeta) < value v zeta {p, profile.y})
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple) :
    ¬ AcceptsThree v xi profile.forkTriple profile.forkTriple {p, profile.y} (X profile.c) ∧
    ¬ AcceptsThree v xi {p, profile.y} profile.forkTriple {p, profile.y} (X profile.c) ∧
    AcceptsThree v xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c) := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hAz
  obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) hBxi
  have hpaths := simple_paths_disjoint_of_unreachable pa pb hnotAxi
  have haR := simple_path_avoids_unreachable pb hnotAxi
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hPsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hCsafe := old_bundle_safe v X hXe profile.c
  have hgainA : value v profile.a (X profile.a) ≤ value v profile.a profile.forkTriple :=
    value_mono v hnonneg profile.a (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)
  have hswapPart : ({p, profile.y} : Finset Good) ∪ profile.forkTriple ∪ X profile.c = profile.core := by
    rw [Finset.union_comm {p, profile.y} profile.forkTriple]
    exact profile.fork_partition
  have hreorder {i : Fin n} {D : Finset Good}
      (h : AcceptsThree v i D profile.forkTriple {p, profile.y} (X profile.c)) :
      AcceptsThree v i D {p, profile.y} profile.forkTriple (X profile.c) :=
    accepts_three_reorder v i D profile.forkTriple {p, profile.y} (X profile.c)
      {p, profile.y} profile.forkTriple (X profile.c) h (by
        intro S hS
        rcases hS with hS | hS | hS
        · exact Or.inr (Or.inl hS)
        · exact Or.inl hS
        · exact Or.inr (Or.inr hS))
  have hnoT : ¬ AcceptsThree v xi profile.forkTriple profile.forkTriple {p, profile.y} (X profile.c) := by
    intro hacc
    exact hnone (two_path_menu_retaining_third_pair v hnonneg X hXd hXe p profile
      zeta xi left right pa pb hpaths {p, profile.y} profile.forkTriple hTP.symm hPC hTC
      hswapPart hPsafe hTsafe
      (hreorder (accepts_three_of_old_floor v _ _ _ _ _ hTsafe hPsafe hCsafe zeta hgainP.le))
      (hreorder hacc))
  have hnoP : ¬ AcceptsThree v xi {p, profile.y} profile.forkTriple {p, profile.y} (X profile.c) := by
    intro hacc
    apply hnone
    apply two_path_menu_retaining_third_pair v hnonneg X hXd hXe p profile
      profile.a xi [profile.a] right (SimpleDirectedPath.single profile.a) pb _
      profile.forkTriple {p, profile.y} hTP hTC hPC profile.fork_partition hTsafe hPsafe
      (accepts_three_of_old_floor v _ _ _ _ _ hTsafe hPsafe hCsafe profile.a hgainA) hacc
    intro i hiA hiR
    exact haR ((List.mem_singleton.mp hiA) ▸ hiR)
  refine ⟨hnoT, hnoP, ?_⟩
  rcases accepts_one_of_three v hnonneg xi profile.forkTriple {p, profile.y} (X profile.c)
      with hT | hP | hC
  · exact (hnoT hT).elim
  · exact (hnoP hP).elim
  · exact hC

theorem pool_pair_improves_with_larger_good
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (p x f : Good) (hpx : p ≠ x) (hpf : p ≠ f)
    (hxf : v i x < v i f) : value v i {p, x} < value v i {p, f} := by
  simpa [value, hpx, hpf] using add_lt_add_left hxf (v i p)

/-- The unique accepted pair supplies a preferred pool pair at the third
old owner. A return path from that owner is therefore impossible, without
assuming it is a source. -/
theorem unique_third_pair_excludes_third_ancestry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (xi : Fin n) (hgainQ : value v xi (X xi) < value v xi {p, profile.x})
    (hnoT : ¬ AcceptsThree v xi profile.forkTriple profile.forkTriple {p, profile.y} (X profile.c))
    (hnoP : ¬ AcceptsThree v xi {p, profile.y} profile.forkTriple {p, profile.y} (X profile.c)) :
    ¬ Relation.ReflTransGen (Envy v X) profile.c xi := by
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hpx : p ≠ profile.x := by
    intro heq
    exact profile.free profile.a (Eq.mp (congrArg (fun g : Good => g ∈ X profile.a) heq.symm) hxA)
  have hxT : v xi profile.x ≤ value v xi profile.forkTriple := by
    have hsub : ({profile.x} : Finset Good) ⊆ profile.forkTriple :=
      Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hxA)
    simpa only [value_singleton] using value_mono v hnonneg xi hsub
  have hexists : ∃ f, f ∈ X profile.c ∧ value v xi (X xi) < value v xi {p, f} := by
    rcases lt_or_gt_of_ne
        (generic_individual_values_ne v hgeneric xi profile.d profile.e profile.pair_c_ne)
        with hother | hdesired
    · have hCswap : X profile.c = {profile.e, profile.d} :=
        profile.bundle_c.trans (Finset.pair_comm _ _)
      have hdom := unique_pair_acceptance_dominance v hnonneg xi profile.forkTriple
        {p, profile.y} profile.e profile.d profile.pair_c_ne.symm hother
        (by simpa only [hCswap] using hnoT) (by simpa only [hCswap] using hnoP)
      have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
      have hpe : p ≠ profile.e := by
        intro heq
        exact profile.free profile.c (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) heq.symm) heC)
      exact ⟨profile.e, heC, hgainQ.trans
        (pool_pair_improves_with_larger_good v xi p profile.x profile.e hpx hpe (hxT.trans_lt hdom.1))⟩
    · have hdom := unique_pair_acceptance_dominance v hnonneg xi profile.forkTriple
        {p, profile.y} profile.d profile.e profile.pair_c_ne hdesired
        (by simpa only [profile.bundle_c] using hnoT) (by simpa only [profile.bundle_c] using hnoP)
      have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
      have hpd : p ≠ profile.d := by
        intro heq
        exact profile.free profile.c (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) heq.symm) hdC)
      exact ⟨profile.d, hdC, hgainQ.trans
        (pool_pair_improves_with_larger_good v xi p profile.x profile.d hpx hpd (hxT.trans_lt hdom.1))⟩
  intro hCxi
  obtain ⟨f, hfC, hgainF⟩ := hexists
  exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.c profile.d profile.e
    profile.pair_c_ne profile.bundle_c ⟨xi, f, hCxi, hfC, hgainF⟩

/-- If the other endpoint were c-reached, the actual menu T,C,P on three
disjoint old paths would complete the allocation. -/
theorem accepted_third_pair_excludes_other_third_ancestry
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ w, ¬ Envy v X w profile.a)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (xi zeta : Fin n) (hBxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (hgainP : value v zeta (X zeta) < value v zeta {p, profile.y})
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple)
    (haccXi : AcceptsThree v xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c)) :
    ¬ Relation.ReflTransGen (Envy v X) profile.c zeta := by
  intro hCz
  have hnonneg := positive_nonnegative v hv
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hBxi
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hCz
  have haB := simple_path_avoids_distinct_source pb haSource profile.ab.symm
  have haC := simple_path_avoids_distinct_source pc haSource profile.ac.symm
  have hBCpaths : ∀ i, i ∈ middle → i ∈ right → False := by
    intro i hiB hiC
    exact simple_paths_disjoint_of_unreachable pc pb hnotCxi i hiC hiB
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hPsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hCsafe := old_bundle_safe v X hXe profile.c
  have hpart : profile.forkTriple ∪ X profile.c ∪ {p, profile.y} = profile.core := by
    rw [← profile.fork_partition]
    ac_rfl
  have hgainA : value v profile.a (X profile.a) ≤ value v profile.a profile.forkTriple :=
    value_mono v hnonneg profile.a (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)
  have haccXi' : AcceptsThree v xi (X profile.c) profile.forkTriple (X profile.c) {p, profile.y} :=
    accepts_three_reorder v xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c)
      profile.forkTriple (X profile.c) {p, profile.y} haccXi (by
        intro S hS
        rcases hS with hS | hS | hS
        · exact Or.inl hS
        · exact Or.inr (Or.inr hS)
        · exact Or.inr (Or.inl hS))
  have hABpaths : ∀ i, i ∈ [profile.a] → i ∈ middle → False := by
    intro i hiA hiB
    exact haB ((List.mem_singleton.mp hiA) ▸ hiB)
  have hACpaths : ∀ i, i ∈ [profile.a] → i ∈ right → False := by
    intro i hiA hiC
    exact haC ((List.mem_singleton.mp hiA) ▸ hiC)
  obtain ⟨Y, hYd, hYe, hYcomplete, _, _, _, _, _, _, _⟩ :=
    three_path_menu_reassignment v hnonneg X hXd hXe p profile profile.a xi zeta
      [profile.a] middle right (SimpleDirectedPath.single profile.a) pb pc
      hABpaths hACpaths hBCpaths profile.forkTriple (X profile.c) {p, profile.y}
      hTC hTP hPC.symm hpart.le hTsafe hCsafe hPsafe
      (accepts_three_of_old_floor v _ _ _ _ _ hTsafe hCsafe hPsafe profile.a hgainA)
      haccXi'
      (accepts_three_of_old_floor v _ _ _ _ _ hTsafe hCsafe hPsafe zeta hgainP.le)
  exact hnone ⟨Y, hYd, hYcomplete hpart, hYe⟩

structure OpposingPoolPairs
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  xi : Fin n
  zeta : Fin n
  source_a : ∀ w, ¬ Envy v X w profile.a
  source_b : ∀ w, ¬ Envy v X w profile.b
  reach_b_xi : Relation.ReflTransGen (Envy v X) profile.b xi
  reach_a_zeta : Relation.ReflTransGen (Envy v X) profile.a zeta
  not_a_xi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi
  not_b_zeta : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta
  gain_q : value v xi (X xi) < value v xi {p, profile.x}
  gain_p : value v zeta (X zeta) < value v zeta {p, profile.y}

def OpposingPoolPairs.swapAB
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (pre : OpposingPoolPairs v X p profile) : OpposingPoolPairs v X p profile.swapAB where
  xi := pre.zeta
  zeta := pre.xi
  source_a := pre.source_b
  source_b := pre.source_a
  reach_b_xi := pre.reach_a_zeta
  reach_a_zeta := pre.reach_b_xi
  not_a_xi := pre.not_b_zeta
  not_b_zeta := pre.not_a_xi
  gain_q := pre.gain_p
  gain_p := pre.gain_q

theorem opposing_pool_alpha_region_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (g : Good) (hg : g ∈ X profile.b) :
    value v i {profile.alpha, g} ≤ value v i (X i) := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hxg := goods_ne_of_distinct_bundles X hXd profile.ab hxA hg
  have hDsub : ({profile.alpha, g} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ haA, Finset.mem_union_right _ hg⟩
  have hxNot : profile.x ∉ ({profile.alpha, g} : Finset Good) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro profile.pair_a_ne hxg
  exact regional_residual_pair_bound_without_third_source v hv X hXd hXe hmax p profile
    pre.xi pre.reach_b_xi profile.x hxA pre.gain_q i hi {profile.alpha, g} hDsub
    Finset.card_le_two hxNot

theorem opposing_pool_beta_region_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (g : Good) (hg : g ∈ X profile.a) :
    value v i {profile.beta, g} ≤ value v i (X i) :=
  opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile.swapAB pre.swapAB i hi g hg

theorem opposing_pool_residual_pair_unenvied
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile) (hcEnvied : ∃ w, Envy v X w profile.c) :
    ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i) := by
  intro i
  rcases two_source_region_cover v hv X hXd hXe hmax p profile hcEnvied i with hiA | hiB
  · exact opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre i hiA
      profile.beta (by simp [profile.bundle_b])
  · simpa only [Finset.pair_comm profile.alpha profile.beta] using
      opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre i hiB
        profile.alpha (by simp [profile.bundle_a])

theorem ThreePairProfile.cross_pairs_disjoint
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint ({profile.x, profile.beta} : Finset Good) {profile.alpha, profile.y} := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  aesop

/-- The two complementary crossed pairs cannot both be preferred. Their
regional bounds force their observers onto opposing disjoint old paths. -/
theorem opposing_crosses_not_both_preferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile) (hcEnvied : ∃ w, Envy v X w profile.c)
    (hD : ∃ i, value v i (X i) < value v i {profile.x, profile.beta})
    (hE : ∃ i, value v i (X i) < value v i {profile.alpha, profile.y}) : False := by
  obtain ⟨i, hgainD⟩ := hD
  obtain ⟨j, hgainE⟩ := hE
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hnotBi : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hBi
    have hbound := opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre i hBi profile.x hxA
    exact not_lt_of_ge (by simpa only [Finset.pair_comm profile.x profile.beta] using hbound) hgainD
  have hnotAj : ¬ Relation.ReflTransGen (Envy v X) profile.a j := by
    intro hAj
    exact not_lt_of_ge
      (opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre j hAj profile.y hyB) hgainE
  have hAi : Relation.ReflTransGen (Envy v X) profile.a i := by
    rcases two_source_region_cover v hv X hXd hXe hmax p profile hcEnvied i with hAi | hBi
    · exact hAi
    · exact (hnotBi hBi).elim
  have hBj : Relation.ReflTransGen (Envy v X) profile.b j := by
    rcases two_source_region_cover v hv X hXd hXe hmax p profile hcEnvied j with hAj | hBj
    · exact (hnotAj hAj).elim
    · exact hBj
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hAi
  obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) hBj
  have hpaths := simple_paths_disjoint_of_unreachable pa pb hnotAj
  have hstock : ({profile.x, profile.beta} : Finset Good) ∪ {profile.alpha, profile.y} ⊆
      X profile.a ∪ X profile.b ∪ {p} := by
    intro g hg
    apply Finset.mem_union_left
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with (h | h) | (h | h)
    · exact Finset.mem_union_left _ (h.symm ▸ hxA)
    · exact Finset.mem_union_right _ (h.symm ▸ hbB)
    · exact Finset.mem_union_left _ (h.symm ▸ haA)
    · exact Finset.mem_union_right _ (h.symm ▸ hyB)
  exact two_path_safe_improvement v X hXd hXe hmax p profile.free profile.a profile.b
    i j left right pa pb hpaths {profile.x, profile.beta} {profile.alpha, profile.y}
    profile.cross_pairs_disjoint hstock
    (profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
      (profile.pair_a_subset_core hxA) (profile.pair_b_subset_core hbB))
    (profile.core_pair_safe v hv hXd hXe hmax profile.alpha profile.y
      (profile.pair_a_subset_core haA) (profile.pair_b_subset_core hyB)) hgainD hgainE.le

theorem opposing_pool_xi_ne_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile) : pre.xi ≠ profile.b := by
  intro heq
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hbx := (goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB).symm
  have hpx : p ≠ profile.x := Finset.card_pair_eq_two_iff.mp profile.swapAB.fork_pair_card
  have hpBound := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
    profile.b profile.y profile.beta profile.pair_b_ne profile.bundle_b
  have hcompare : value v profile.b {p, profile.x} ≤ value v profile.b {profile.beta, profile.x} := by
    simpa [value, hpx, hbx] using add_le_add_right hpBound (v profile.b profile.x)
  have hregional := opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre
    profile.b Relation.ReflTransGen.refl profile.x hxA
  have hgain : value v profile.b (X profile.b) < value v profile.b {p, profile.x} := by
    simpa only [heq] using pre.gain_q
  exact not_lt_of_ge (hcompare.trans hregional) hgain

theorem opposing_pool_safe_triple
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile) (hcEnvied : ∃ w, Envy v X w profile.c)
    (hCross : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)) :
    DeletionSafe v (fun i => value v i (X i)) profile.forkTriple := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hT : profile.forkTriple = {profile.x, profile.alpha, profile.beta} := by
    ext g
    simp only [ThreePairProfile.forkTriple, profile.bundle_a, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, or_assoc]
  rw [hT]
  apply triple_safe v _ profile.x profile.alpha profile.beta profile.pair_a_ne hxb hab
  · intro i
    simpa only [profile.bundle_a] using le_of_not_gt (pre.source_a i)
  · exact hCross
  · exact opposing_pool_residual_pair_unenvied v hv X hXd hXe hmax p profile pre hcEnvied

/-- A safe choice of crossed pair supplies every hypothesis of the full
fork. The endpoint singleton facts and both exclusions from c's region
are conclusions of the earlier physical menu exits. -/
theorem two_source_safe_cross_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile) (hcEnvied : ∃ w, Envy v X w profile.c)
    (hCross : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hTsafe := opposing_pool_safe_triple v hv X hXd hXe hmax p profile pre hcEnvied hCross
  obtain ⟨hnoT, hnoP, haccC⟩ := first_two_fork_exits_without_third_source v hv X hXd hXe hmax
    p profile hnone pre.xi pre.zeta pre.reach_a_zeta pre.reach_b_xi pre.not_a_xi pre.gain_p hTsafe
  have hnotCxi := unique_third_pair_excludes_third_ancestry v hv hgeneric X hXd hXe hmax
    p profile pre.xi pre.gain_q hnoT hnoP
  have hnotCzeta := accepted_third_pair_excludes_other_third_ancestry v hv X hXd hXe hmax
    p profile pre.source_a hnone pre.xi pre.zeta pre.reach_b_xi hnotCxi pre.gain_p hTsafe haccC
  have hxiA : pre.xi ≠ profile.a := by
    intro heq
    apply pre.not_a_xi
    rw [heq]
  have hxiB := opposing_pool_xi_ne_b v hv X hXd hXe hmax p profile pre
  have hxiC : pre.xi ≠ profile.c := by
    intro heq
    apply hnotCxi
    rw [heq]
  have hzetaA : pre.zeta ≠ profile.a :=
    opposing_pool_xi_ne_b v hv X hXd hXe hmax p profile.swapAB pre.swapAB
  have hzetaB : pre.zeta ≠ profile.b := by
    intro heq
    apply pre.not_b_zeta
    rw [heq]
  have hzetaC : pre.zeta ≠ profile.c := by
    intro heq
    apply hnotCzeta
    rw [heq]
  have hcrossObserver :
      (∃ i, value v i (X i) < value v i {profile.alpha, profile.y}) →
      ∃ t, Relation.ReflTransGen (Envy v X) profile.b t ∧
        ¬ Relation.ReflTransGen (Envy v X) profile.a t ∧
        value v t (X t) < value v t {profile.alpha, profile.y} := by
    rintro ⟨i, hgain⟩
    have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
      intro hAi
      exact not_lt_of_ge (opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre
        i hAi profile.y (by simp [profile.bundle_b])) hgain
    have hBi : Relation.ReflTransGen (Envy v X) profile.b i := by
      rcases two_source_region_cover v hv X hXd hXe hmax p profile hcEnvied i with hAi | hBi
      · exact (hnotA hAi).elim
      · exact hBi
    exact ⟨i, hBi, hnotA, hgain⟩
  let cfg : ForkConfiguration v X p profile := {
    xi := pre.xi, zeta := pre.zeta,
    source_a := pre.source_a, source_b := pre.source_b,
    xi_singleton := profile.singletons pre.xi hxiA hxiB hxiC,
    zeta_singleton := profile.singletons pre.zeta hzetaA hzetaB hzetaC,
    reach_b_xi := pre.reach_b_xi, reach_a_zeta := pre.reach_a_zeta,
    not_a_xi := pre.not_a_xi, not_c_xi := hnotCxi,
    not_b_zeta := pre.not_b_zeta, not_c_zeta := hnotCzeta,
    gain_q := pre.gain_q, gain_p := pre.gain_p,
    safe_triple := hTsafe, cross_observer := hcrossObserver }
  exact hnone (fork_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg)

theorem opposing_pool_pairs_force_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile) (hcEnvied : ∃ w, Envy v X w profile.c) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_cases hCross : ∃ i, value v i (X i) < value v i {profile.x, profile.beta}
  · have hOther : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i) := by
      intro i
      exact le_of_not_gt (fun h => opposing_crosses_not_both_preferred v hv X hXd hXe hmax
        p profile pre hcEnvied hCross ⟨i, h⟩)
    apply two_source_safe_cross_completion v hv hgeneric X hXd hXe hmax p profile.swapAB
      pre.swapAB hcEnvied
    intro i
    simpa only [ThreePairProfile.swapAB, Finset.pair_comm profile.y profile.alpha] using hOther i
  · apply two_source_safe_cross_completion v hv hgeneric X hXd hXe hmax p profile pre hcEnvied
    intro i
    exact le_of_not_gt (fun h => hCross ⟨i, h⟩)

/-- Two unenvied pair owners and an envied third pair force completion.
The two active physical goods are chosen from actual failed pool offers,
then oriented by relabelling inside their unchanged old pairs. -/
theorem two_sources_force_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ w, ¬ Envy v X w profile.a)
    (hbSource : ∀ w, ¬ Envy v X w profile.b)
    (hcEnvied : ∃ w, Envy v X w profile.c) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨xi, gx, hgx, hgainQ⟩ := unenvied_pair_has_active_observer v hv X hXd hXe hmax
    p profile.free profile.a profile.x profile.alpha profile.pair_a_ne profile.bundle_a haSource
  obtain ⟨zeta, gy, hgy, hgainP⟩ := unenvied_pair_has_active_observer v hv X hXd hXe hmax
    p profile.free profile.b profile.y profile.beta profile.pair_b_ne profile.bundle_b hbSource
  have hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hAxi
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.a profile.x profile.alpha
      profile.pair_a_ne profile.bundle_a ⟨xi, gx, hAxi, hgx, hgainQ⟩
  have hnotBzeta : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta := by
    intro hBzeta
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b profile.y profile.beta
      profile.pair_b_ne profile.bundle_b ⟨zeta, gy, hBzeta, hgy, hgainP⟩
  have hBxi : Relation.ReflTransGen (Envy v X) profile.b xi := by
    rcases two_source_region_cover v hv X hXd hXe hmax p profile hcEnvied xi with hAxi | hBxi
    · exact (hnotAxi hAxi).elim
    · exact hBxi
  have hAzeta : Relation.ReflTransGen (Envy v X) profile.a zeta := by
    rcases two_source_region_cover v hv X hXd hXe hmax p profile hcEnvied zeta with hAz | hBz
    · exact hAz
    · exact (hnotBzeta hBz).elim
  have finish (q : ThreePairProfile X p) (qa : q.a = profile.a) (qb : q.b = profile.b)
      (qc : q.c = profile.c) (qx : q.x = gx) (qy : q.y = gy) :
      ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
    let pre : OpposingPoolPairs v X p q := {
      xi := xi, zeta := zeta,
      source_a := by simpa only [qa] using haSource,
      source_b := by simpa only [qb] using hbSource,
      reach_b_xi := by simpa only [qb] using hBxi,
      reach_a_zeta := by simpa only [qa] using hAzeta,
      not_a_xi := by simpa only [qa] using hnotAxi,
      not_b_zeta := by simpa only [qb] using hnotBzeta,
      gain_q := by simpa only [qx] using hgainQ,
      gain_p := by simpa only [qy] using hgainP }
    exact opposing_pool_pairs_force_completion v hv hgeneric X hXd hXe hmax p q pre
      (by simpa only [qc] using hcEnvied)
  have hxCases : gx = profile.x ∨ gx = profile.alpha := by
    simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hgx
  have hyCases : gy = profile.y ∨ gy = profile.beta := by
    simpa only [profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] using hgy
  rcases hxCases with hx | hx <;> rcases hyCases with hy | hy
  · exact finish profile rfl rfl rfl hx.symm hy.symm
  · exact finish profile.swapWithinB rfl rfl rfl hx.symm hy.symm
  · exact finish profile.swapWithinA rfl rfl rfl hx.symm hy.symm
  · exact finish profile.swapWithinA.swapWithinB rfl rfl rfl hx.symm hy.symm

theorem third_pair_owner_is_source
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (haSource : ∀ w, ¬ Envy v X w profile.a)
    (hbSource : ∀ w, ¬ Envy v X w profile.b) :
    ∀ w, ¬ Envy v X w profile.c := by
  intro w hw
  exact hnone (two_sources_force_completion v hv hgeneric X hXd hXe hmax p profile
    haSource hbSource ⟨w, hw⟩)

/-- In the contradiction branch with no complete EFX allocation, all three
physical pair owners are old-envy sources. The two initial sources are
derived from maximality and the free good; no pair-owner source hypothesis
is assumed in this statement. -/
theorem three_pair_owners_are_sources
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    (∀ w, ¬ Envy v X w profile.a) ∧ (∀ w, ¬ Envy v X w profile.b) ∧
    (∀ w, ¬ Envy v X w profile.c) := by
  have hn : 1 ≤ n := by have h := profile.a.isLt; omega
  obtain ⟨s, t, hst, hs, ht, _, _⟩ :=
    exists_two_nonsingleton_sources hn v hv X hXd hXe hmax p profile.free
  have hab (ha : ∀ w, ¬ Envy v X w profile.a) (hb : ∀ w, ¬ Envy v X w profile.b) :
      ∀ w, ¬ Envy v X w profile.c :=
    third_pair_owner_is_source v hv hgeneric X hXd hXe hmax p profile hnone ha hb
  have hac (ha : ∀ w, ¬ Envy v X w profile.a) (hc : ∀ w, ¬ Envy v X w profile.c) :
      ∀ w, ¬ Envy v X w profile.b :=
    third_pair_owner_is_source v hv hgeneric X hXd hXe hmax p profile.swapBC hnone ha hc
  have hbc (hb : ∀ w, ¬ Envy v X w profile.b) (hc : ∀ w, ¬ Envy v X w profile.c) :
      ∀ w, ¬ Envy v X w profile.a :=
    third_pair_owner_is_source v hv hgeneric X hXd hXe hmax p profile.rotate hnone hb hc
  rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile s hs
      with hsa | hsb | hsc <;>
    rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile t ht
      with hta | htb | htc
  · exact (hst (hsa.trans hta.symm)).elim
  · have ha : ∀ w, ¬ Envy v X w profile.a := by simpa only [hsa] using hs
    have hb : ∀ w, ¬ Envy v X w profile.b := by simpa only [htb] using ht
    exact ⟨ha, hb, hab ha hb⟩
  · have ha : ∀ w, ¬ Envy v X w profile.a := by simpa only [hsa] using hs
    have hc : ∀ w, ¬ Envy v X w profile.c := by simpa only [htc] using ht
    exact ⟨ha, hac ha hc, hc⟩
  · have hb : ∀ w, ¬ Envy v X w profile.b := by simpa only [hsb] using hs
    have ha : ∀ w, ¬ Envy v X w profile.a := by simpa only [hta] using ht
    exact ⟨ha, hb, hab ha hb⟩
  · exact (hst (hsb.trans htb.symm)).elim
  · have hb : ∀ w, ¬ Envy v X w profile.b := by simpa only [hsb] using hs
    have hc : ∀ w, ¬ Envy v X w profile.c := by simpa only [htc] using ht
    exact ⟨hbc hb hc, hb, hc⟩
  · have hc : ∀ w, ¬ Envy v X w profile.c := by simpa only [hsc] using hs
    have ha : ∀ w, ¬ Envy v X w profile.a := by simpa only [hta] using ht
    exact ⟨ha, hac ha hc, hc⟩
  · have hc : ∀ w, ¬ Envy v X w profile.c := by simpa only [hsc] using hs
    have hb : ∀ w, ¬ Envy v X w profile.b := by simpa only [htb] using ht
    exact ⟨hbc hb hc, hb, hc⟩
  · exact (hst (hsc.trans htc.symm)).elim

end EFXExcessFour

#print axioms EFXExcessFour.two_path_menu_retaining_third_pair
#print axioms EFXExcessFour.first_two_fork_exits_without_third_source
#print axioms EFXExcessFour.unique_third_pair_excludes_third_ancestry
#print axioms EFXExcessFour.accepted_third_pair_excludes_other_third_ancestry
#print axioms EFXExcessFour.opposing_pool_residual_pair_unenvied
#print axioms EFXExcessFour.opposing_crosses_not_both_preferred
#print axioms EFXExcessFour.two_source_safe_cross_completion
#print axioms EFXExcessFour.opposing_pool_pairs_force_completion
#print axioms EFXExcessFour.two_sources_force_completion
#print axioms EFXExcessFour.three_pair_owners_are_sources
