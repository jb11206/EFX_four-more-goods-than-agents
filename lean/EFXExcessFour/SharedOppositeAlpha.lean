module

public import EFXExcessFour.SharedOppositeTests

/-! The opposite-alpha completion, with the physical singleton r at source c. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_opposite_alpha_residual_test
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (hgainT : value v t (X t) < value v t {profile.y, profile.alpha})
    (E : Finset Good) (hE : E ⊆ {profile.x, profile.beta, profile.e}) (hcard : E.card = 2) :
    value v profile.c E < max (profile.coreMaximum v profile.c) (v profile.c data.r) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  refine shared_h_residual_source_test v hv X hXd hXe hmax p profile data hnone t ht
    {profile.y, profile.alpha} {profile.x, profile.beta, profile.e}
    Finset.card_le_two hgainT ?_ ?_ ?_ ?_ ?_ E hE hcard
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · have hxb : profile.x ≠ profile.beta := by aesop
    have hxe : profile.x ≠ profile.e := by aesop
    have hbe : profile.beta ≠ profile.e := by aesop
    simp [hxb, hxe, hbe]

/-- The residual tests force r above the entire core at c, and above
all three deletions of A+e. Each test is a separate complete allocation. -/
theorem shared_opposite_alpha_singleton_threshold
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (hgainT : value v t (X t) < value v t {profile.y, profile.alpha})
    (hfavourite : (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.e) ∨
      (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.beta)) :
    (∀ g ∈ profile.core, v profile.c g < v profile.c data.r) ∧
      (∀ g ∈ insert profile.e (X profile.a),
        value v profile.c ((insert profile.e (X profile.a)).erase g) < v profile.c data.r) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hxe : profile.x ≠ profile.e := by aesop
  have hbe : profile.beta ≠ profile.e := by aesop
  have hae : profile.alpha ≠ profile.e := by aesop
  have htestBE := shared_opposite_alpha_residual_test v hv X hXd hXe hmax p profile data hnone
    t ht hgainT {profile.beta, profile.e} (by simp) (by simp [hbe])
  have hnonneg := positive_nonnegative v hv
  have hmaxPair : profile.coreMaximum v profile.c ≤ value v profile.c {profile.beta, profile.e} := by
    rcases hfavourite with hf | hf
    · exact ((profile.coreMaximum_le_iff v profile.c _).mpr hf).trans
        (by simpa only [Finset.pair_comm profile.e profile.beta] using
          individual_le_pair_left v hnonneg profile.c profile.e profile.beta)
    · exact ((profile.coreMaximum_le_iff v profile.c _).mpr hf).trans
        (individual_le_pair_left v hnonneg profile.c profile.beta profile.e)
  have hmaxR : profile.coreMaximum v profile.c < v profile.c data.r := by
    apply lt_of_not_ge
    intro hr
    rw [max_eq_left hr] at htestBE
    exact (not_lt_of_ge hmaxPair) htestBE
  have hmaxeq : max (profile.coreMaximum v profile.c) (v profile.c data.r) = v profile.c data.r :=
    max_eq_right hmaxR.le
  rw [hmaxeq] at htestBE
  have htestXE := shared_opposite_alpha_residual_test v hv X hXd hXe hmax p profile data hnone
    t ht hgainT {profile.x, profile.e} (by simp) (by simp [hxe])
  rw [hmaxeq] at htestXE
  have htestAE := shared_original_triple_source_test v hv X hXd hXe hmax p profile data hnone
    {profile.alpha, profile.e} (by simp) (by simp [hae])
  rw [hmaxeq] at htestAE
  have hA : value v profile.c (X profile.a) < v profile.c data.r := by
    rcases hfavourite with hf | hf
    · have haE := hf profile.alpha (by simp [ThreePairProfile.core])
      have hAXE : value v profile.c (X profile.a) ≤ value v profile.c {profile.x, profile.e} := by
        rw [profile.bundle_a]
        simpa [value, profile.pair_a_ne, hxe] using add_le_add_left haE (v profile.c profile.x)
      exact hAXE.trans_lt htestXE
    · have hAC : value v profile.c (X profile.a) ≤ value v profile.c (X profile.c) :=
        le_of_not_gt (data.source_a profile.c)
      have hdB := hf profile.d (by simp [ThreePairProfile.core])
      have hCBE : value v profile.c (X profile.c) ≤ value v profile.c {profile.beta, profile.e} := by
        rw [profile.bundle_c]
        simpa [value, profile.pair_c_ne, hbe] using add_le_add_right hdB (v profile.c profile.e)
      exact (hAC.trans hCBE).trans_lt htestBE
  refine ⟨fun g hg => (profile.individual_le_coreMaximum v profile.c g hg).trans_lt hmaxR, ?_⟩
  have htriple : insert profile.e (X profile.a) = {profile.x, profile.alpha, profile.e} := by
    rw [profile.bundle_a]
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [htriple]
  intro g hg
  have hbound := triple_deletion_bound_at_observer v profile.c profile.x profile.alpha profile.e
    (max (value v profile.c (X profile.a))
      (max (value v profile.c {profile.x, profile.e}) (value v profile.c {profile.alpha, profile.e})))
    profile.pair_a_ne hxe hae
    (by
      simpa only [profile.bundle_a] using
        (le_max_left (value v profile.c (X profile.a))
          (max (value v profile.c {profile.x, profile.e}) (value v profile.c {profile.alpha, profile.e}))))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) g hg
  exact hbound.trans_lt (max_lt_iff.mpr ⟨hA, max_lt_iff.mpr ⟨htestXE, htestAE⟩⟩)

theorem accepts_indexed_with_first_triple
    {Agent Good : Type*} [DecidableEq Good] {k : ℕ}
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (blocks : Fin (k + 1) → Finset Good) (tails : Finset Good)
    (hshape : ∀ j, j ≠ 0 → (∃ g, blocks j = {g}) ∨ (blocks j).card ≤ 2 ∧ blocks j ⊆ tails)
    (i : Agent) (D : Finset Good)
    (htriple : ∀ g ∈ blocks 0, value v i ((blocks 0).erase g) ≤ value v i D)
    (hcover : ∀ g ∈ tails, v i g ≤ value v i D) : AcceptsIndexed v i D blocks := by
  intro j g hg
  by_cases hj : j = 0
  · subst j
    exact htriple g hg
  · rcases hshape j hj with ⟨z, hz⟩ | ⟨hcard, hsub⟩
    · have heq : g = z := by simpa only [hz, Finset.mem_singleton] using hg
      subst g
      simpa only [hz, Finset.erase_singleton, value_empty] using value_nonnegative v hv i D
    · exact deletion_bound_card_le_two v i (blocks j) (value v i D)
        (value_nonnegative v hv i D) hcard (fun u hu => hcover u (hsub hu)) g hg

theorem ThreePairProfile.opposite_alpha_final_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    insert profile.e (X profile.a) ∪ X profile.b ∪ {r} ∪ {p, profile.d} ∪ {h} =
      profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![insert profile.e (X profile.a), X profile.b, {r}, {p, profile.d}, {h}] k)
        (![insert profile.e (X profile.a), X profile.b, {r}, {p, profile.d}, {h}] l)) := by
  constructor
  · ext g
    simp only [profile.bundle_a, profile.bundle_b, ThreePairProfile.core,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
    rw [profile.bundle_a, profile.bundle_b]
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop

/-- Only the original r suffix is shifted. The h owner is included as a
zero-length second path and receives its own singleton, so no old h shift
or anchor assignment is retained in this complete allocation. -/
theorem shared_one_suffix_alpha_triple_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hold : ∀ i, i ≠ profile.a → i ≠ profile.c →
      ∀ g ∈ insert profile.e (X profile.a),
        value v i ((insert profile.e (X profile.a)).erase g) ≤ value v i (X i))
    (hcCore : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c data.r)
    (hcTriple : ∀ g ∈ insert profile.e (X profile.a),
      value v profile.c ((insert profile.e (X profile.a)).erase g) ≤ v profile.c data.r) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hpart, hdisj⟩ := profile.opposite_alpha_final_geometry data.r data.h
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  let blocks : Fin 5 → Finset Good :=
    ![insert profile.e (X profile.a), X profile.b, {data.r}, {p, profile.d}, {data.h}]
  have hstock : ∀ k, blocks k ⊆ profile.core ∪ {data.r, data.h} := by
    have hstockAll : Finset.univ.biUnion blocks = profile.core ∪ {data.r, data.h} := by
      rw [biUnion_fin_five]
      exact hpart
    intro k g hg
    rw [← hstockAll]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  have hshape : ∀ k, k ≠ (0 : Fin 5) → (∃ g, blocks k = {g}) ∨
      (blocks k).card ≤ 2 ∧ blocks k ⊆ profile.core := by
    intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · refine Or.inr ⟨?_, profile.pair_b_subset_core⟩
      change (X profile.b).card ≤ 2
      rw [profile.bundle_b]
      exact Finset.card_le_two
    · exact Or.inl ⟨data.r, rfl⟩
    · exact small_pair_tail_shape profile.core p profile.d
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact Or.inl ⟨data.h, rfl⟩
  have hsafe : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ data.s → i ≠ data.entryH → ∀ k g, g ∈ blocks k →
        value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i hia _ hic _ _
    exact accepts_indexed_with_first_triple v hnonneg blocks profile.core hshape i (X i)
      (hold i hia hic) (profile.core_individual_bound v hv hXd hXe hmax i)
  have hcoverA : ∀ g ∈ profile.core, v profile.a g ≤
      value v profile.a (insert profile.e (X profile.a)) := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans
      (value_mono v hnonneg profile.a (Finset.subset_insert _ _))
  obtain ⟨hha, _, hhc⟩ := profile.singleton_owner_distinct data.entryH data.h data.h_singleton
  have haccept : ∀ k : Fin 5,
      AcceptsIndexed v (![profile.a, profile.b, profile.c, data.s, data.entryH] k) (blocks k) blocks := by
    intro k
    fin_cases k
    · exact accepts_indexed_with_first_triple v hnonneg blocks profile.core hshape profile.a
        (insert profile.e (X profile.a))
        (fun g _ => value_mono v hnonneg profile.a (Finset.erase_subset g _)) hcoverA
    · exact accepts_indexed_with_first_triple v hnonneg blocks profile.core hshape profile.b
        (X profile.b) (hold profile.b profile.ab.symm profile.bc)
        (profile.core_individual_bound v hv hXd hXe hmax profile.b)
    · exact accepts_indexed_with_first_triple v hnonneg blocks profile.core hshape profile.c {data.r}
        (by
          change ∀ g ∈ insert profile.e (X profile.a),
            value v profile.c ((insert profile.e (X profile.a)).erase g) ≤ value v profile.c {data.r}
          simpa only [value_singleton] using hcTriple)
        (by simpa only [value_singleton] using hcCore)
    · exact accepts_indexed_with_first_triple v hnonneg blocks profile.core hshape data.s {p, profile.d}
        (fun g hg => (hold data.s data.s_not_source.1 data.s_not_source.2.2 g hg).trans data.gain_s.le)
        (fun g hg => (profile.core_individual_bound v hv hXd hXe hmax data.s g hg).trans data.gain_s.le)
    · exact accepts_indexed_with_first_triple v hnonneg blocks profile.core hshape data.entryH {data.h}
        (by
          change ∀ g ∈ insert profile.e (X profile.a),
            value v data.entryH ((insert profile.e (X profile.a)).erase g) ≤ value v data.entryH {data.h}
          simpa only [data.h_singleton] using hold data.entryH hha hhc)
        (by simpa only [data.h_singleton] using
          profile.core_individual_bound v hv hXd hXe hmax data.entryH)
  have hpaths : ∀ i, i ∈ data.rVertices → i ∈ [data.entryH] → False := by
    intro i hiR hiH
    have heq : i = data.entryH := by simpa only [List.mem_singleton] using hiH
    subst i
    exact data.paths_disjoint data.entryH hiR data.hPath.start_mem
  obtain ⟨Y, hYd, hYe, hcomplete, _⟩ := two_detached_suffix_menu v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s data.entryH
    data.r data.h data.r_singleton data.h_singleton data.rVertices [data.entryH]
    data.rPath (SimpleDirectedPath.single _) hpaths
    (insert profile.e (X profile.a)) (X profile.b) {data.r} {p, profile.d} {data.h}
    hstock hdisj hsafe haccept
  exact ⟨Y, hYd, hcomplete hpart, hYe⟩

/-- The opposite-alpha branch closes from the two earlier Section 13
conclusions: alpha,e is unpreferred at old nonsources, and c favours e or
beta. All new region, singleton-threshold and complete-allocation claims
are derived here. -/
theorem shared_opposite_alpha_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (t w : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (hgainT : value v t (X t) < value v t {profile.y, profile.alpha})
    (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.alpha})
    (hAlphaE : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      value v i {profile.alpha, profile.e} ≤ value v i (X i))
    (hfavourite : (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.e) ∨
      (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.beta)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  by_contra hnone
  obtain ⟨hcCore, hcTriple⟩ := shared_opposite_alpha_singleton_threshold v hv X hXd hXe hmax p
    profile data hnone t ht hgainT hfavourite
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hxe : profile.x ≠ profile.e := by aesop
  have hae : profile.alpha ≠ profile.e := by aesop
  have htriple : insert profile.e (X profile.a) = {profile.x, profile.alpha, profile.e} := by
    rw [profile.bundle_a]
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hold : ∀ i, i ≠ profile.a → i ≠ profile.c →
      ∀ g ∈ insert profile.e (X profile.a),
        value v i ((insert profile.e (X profile.a)).erase g) ≤ value v i (X i) := by
    intro i hia hic
    have hA : value v i (X profile.a) ≤ value v i (X i) := le_of_not_gt (data.source_a i)
    have hXE := shared_opposite_alpha_x_e_bound v hv X hXd hXe hmax p profile data t w
      ht hgainT hcW hnaW hgainW i
    have hAE : value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
      by_cases hib : i = profile.b
      · subst i
        exact shared_b_residual_pair_bound v hv X hXd hXe hmax p profile data profile.b
          Relation.ReflTransGen.refl {profile.alpha, profile.e}
          (by simp [ThreePairProfile.sharedResidual]) Finset.card_le_two
      · exact hAlphaE i hia hib hic
    rw [htriple]
    exact triple_deletion_bound_at_observer v i profile.x profile.alpha profile.e (value v i (X i))
      profile.pair_a_ne hxe hae (by simpa only [profile.bundle_a] using hA) hXE hAE
  exact hnone (shared_one_suffix_alpha_triple_completion v hv X hXd hXe hmax p profile data
    hold (fun g hg => (hcCore g hg).le) (fun g hg => (hcTriple g hg).le))

end EFXExcessFour

#print axioms EFXExcessFour.shared_opposite_alpha_singleton_threshold
#print axioms EFXExcessFour.shared_opposite_alpha_completion
