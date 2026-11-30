module

public import EFXExcessFour.CutAncestors
public import EFXExcessFour.PrivateAnchorMenus

/-!
# Complete allocations from private initial entries

The original active path is used only to establish the strict cut bound
at the target source. The complete allocations shift the displayed entry
suffixes, so an intersection with that earlier active path is harmless.
-/

@[expose] public section

namespace EFXExcessFour

theorem three_paths_four_pairs_from_tail_bounds
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q w entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (left middle right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pb : SimpleDirectedPath (Envy v X) profile.b w middle)
    (pe : SimpleDirectedPath (Envy v X) entry j right)
    (hab : ∀ i, i ∈ left → i ∈ middle → False)
    (hae : ∀ i, i ∈ left → i ∈ right → False)
    (hbe : ∀ i, i ∈ middle → i ∈ right → False)
    (A B D C : Finset Good)
    (hpartition : A ∪ B ∪ D ∪ C = profile.core ∪ {rho})
    (hdisjoint : ∀ k l : Fin 4, k ≠ l →
      Disjoint (![A, B, D, C] k) (![A, B, D, C] l))
    (hcard : ∀ k : Fin 4, (![A, B, D, C] k).card ≤ 2)
    (hremaining : ∀ i, i ≠ q → i ≠ w → i ≠ j → i ≠ profile.c →
      ∀ g ∈ profile.core ∪ {rho}, v i g ≤ value v i (X i))
    (hcover : ∀ k : Fin 4, ∀ g ∈ profile.core ∪ {rho},
      v (![q, w, j, profile.c] k) g ≤ value v (![q, w, j, profile.c] k) (![A, B, D, C] k)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  let blocks : Fin 4 → Finset Good := ![A, B, D, C]
  have hsub : ∀ k, blocks k ⊆ profile.core ∪ {rho} := by
    have hcover' : Finset.univ.biUnion blocks = profile.core ∪ {rho} := by
      rw [biUnion_fin_four]
      exact hpartition
    intro k g hg
    rw [← hcover']
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  apply three_paths_private_four_menu_completion v hv X hXd p profile hcSource
    q w entry j rho hentry left middle right pa pb pe hab hae hbe A B D C hpartition hdisjoint
  · intro i hiq hiw hij hic k
    exact deletion_bound_card_le_two v i (blocks k) (value v i (X i))
      (value_nonnegative v hv i (X i)) (hcard k)
      (fun g hg => hremaining i hiq hiw hij hic g (hsub k hg))
  · intro k
    exact accepts_indexed_of_small_tails v hv blocks (profile.core ∪ {rho})
      (fun l => Or.inr ⟨hcard l, hsub l⟩)
      (![q, w, j, profile.c] k) (blocks k) (hcover k)

theorem ThreePairProfile.private_initial_a_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (rho : Good) (hrho : rho ∉ profile.core) :
    ({rho, profile.alpha} : Finset Good) ∪ {p, profile.y} ∪ {profile.x, profile.beta} ∪
      X profile.c = profile.core ∪ {rho} ∧
    (∀ k l : Fin 4, k ≠ l →
      Disjoint (![({rho, profile.alpha} : Finset Good), {p, profile.y},
        {profile.x, profile.beta}, X profile.c] k)
        (![({rho, profile.alpha} : Finset Good), {p, profile.y},
        {profile.x, profile.beta}, X profile.c] l)) := by
  constructor
  · ext g
    simp only [profile.bundle_c, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hrho
    rw [profile.bundle_c]
    apply four_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto

/-- A private a-entry gives a complete four-pair allocation. The guard
may be the original active endpoint: that old active path is not shifted. -/
theorem private_a_initial_entry_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hentryJ : Relation.ReflTransGen (Envy v X) entry j)
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨anchorPath, pw⟩ := exists_simple_directed_path (Envy v X) hw
  have hrhoB := original_guard_ancestor_good_low_at_target v hv X hXd hXe hmax p profile
    haSource hbSource hcSource w anchorPath pw hactive hbeforeB hfavoriteB j hguard
    entry rho hentry hentryJ
  obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) hentryJ
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have haR : profile.a ∉ right := simple_path_avoids_distinct_source pe haSource hea
  have hbR : profile.b ∉ right := simple_path_avoids_distinct_source pe hbSource heb
  have hja : j ≠ profile.a := fun h => haR (h ▸ pe.finish_mem)
  have hpartition := profile.private_initial_a_geometry rho
    (profile.singleton_outside_core hXd entry rho hentry)
  have hCcard : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    exact Finset.card_le_two
  let blocks : Fin 4 → Finset Good := ![{rho, profile.alpha}, {p, profile.y},
    {profile.x, profile.beta}, X profile.c]
  have hcard : ∀ k, (blocks k).card ≤ 2 := by
    intro k
    fin_cases k
    · exact Finset.card_le_two
    · exact Finset.card_le_two
    · exact Finset.card_le_two
    · exact hCcard
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ j → i ≠ profile.c →
      ∀ g ∈ profile.core ∪ {rho}, v i g ≤ value v i (X i) := by
    intro i hia _ _ _ g hg
    rcases Finset.mem_union.mp hg with hgK | hgr
    · exact profile.core_individual_bound v hv hXd hXe hmax i g hgK
    · have hgrho := Finset.mem_singleton.mp hgr
      subst g
      exact hprivate i hia
  have hcover : ∀ k : Fin 4, ∀ g ∈ profile.core ∪ {rho},
      v (![profile.a, profile.b, j, profile.c] k) g ≤
        value v (![profile.a, profile.b, j, profile.c] k) (blocks k) := by
    intro k g hg
    fin_cases k
    · have hrhoOwn := individual_le_pair_left v hnonneg profile.a rho profile.alpha
      rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hgK).trans
          (hgainA.le.trans hrhoOwn)
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact hrhoOwn
    · have hyOwn : v profile.b profile.y ≤ value v profile.b {p, profile.y} := by
        simpa only [Finset.pair_comm profile.y p] using
          individual_le_pair_left v hnonneg profile.b profile.y p
      rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (hfavoriteB g hgK).trans hyOwn
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact hrhoB.le.trans hyOwn
    · rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (profile.core_individual_bound v hv hXd hXe hmax j g hgK).trans hguard.le
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact (hprivate j hja).trans hguard.le
    · rcases Finset.mem_union.mp hg with hgK | hgr
      · exact profile.core_individual_bound v hv hXd hXe hmax profile.c g hgK
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact hprivate profile.c profile.ac.symm
  apply three_paths_four_pairs_from_tail_bounds v hnonneg X hXd p profile hcSource
    profile.a profile.b entry j rho hentry [profile.a] [profile.b] right
    (SimpleDirectedPath.single _) (SimpleDirectedPath.single _) pe _ _ _
    {rho, profile.alpha} {p, profile.y} {profile.x, profile.beta} (X profile.c)
    hpartition.1 hpartition.2 hcard hremaining hcover
  · intro i hia hib
    exact profile.ab ((List.mem_singleton.mp hia).symm.trans (List.mem_singleton.mp hib))
  · intro i hia hiR
    exact haR ((List.mem_singleton.mp hia) ▸ hiR)
  · intro i hib hiR
    exact hbR ((List.mem_singleton.mp hib) ▸ hiR)

theorem ThreePairProfile.private_initial_c_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (rho : Good) (hrho : rho ∉ profile.core) :
    ({p, profile.d} : Finset Good) ∪ {profile.y, profile.alpha} ∪ {profile.x, profile.beta} ∪
      {rho, profile.e} = profile.core ∪ {rho} ∧
    (∀ k l : Fin 4, k ≠ l →
      Disjoint (![({p, profile.d} : Finset Good), {profile.y, profile.alpha},
        {profile.x, profile.beta}, {rho, profile.e}] k)
        (![({p, profile.d} : Finset Good), {profile.y, profile.alpha},
        {profile.x, profile.beta}, {rho, profile.e}] l)) := by
  constructor
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hrho
    apply four_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto

/-- The private-c complete assignment for a specified preferred C target.
The active path to that target avoids the full c-entry path by old
ancestry; it need not avoid the original anchor path. -/
theorem private_c_initial_entry_completion_at_d
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hentryJ : Relation.ReflTransGen (Envy v X) entry j)
    (hgainC : value v profile.c (X profile.c) < v profile.c rho)
    (hprivate : ∀ i, i ≠ profile.c → v i rho ≤ value v i (X i))
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (s : Fin n) (hgainS : value v s (X s) < value v s {p, profile.d}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨anchorPath, pw⟩ := exists_simple_directed_path (Envy v X) hw
  have hrhoB := original_guard_ancestor_good_low_at_target v hv X hXd hXe hmax p profile
    haSource hbSource hcSource w anchorPath pw hactive hbeforeB hfavoriteB j hguard
    entry rho hentry hentryJ
  have hsActive : CoreActive v X p profile s :=
    ⟨profile.d, by simp [ThreePairProfile.allocatedCore], hgainS⟩
  have hnotBs : ¬ Relation.ReflTransGen (Envy v X) profile.b s :=
    fun h => hbDead s h hsActive
  have hnotCs : ¬ Relation.ReflTransGen (Envy v X) profile.c s := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c
      (by simp) ⟨s, profile.d, hreturn, by simp [profile.bundle_c], hgainS⟩
  have hAs : Relation.ReflTransGen (Envy v X) profile.a s := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile s with hA | hB | hC
    · exact hA
    · exact (hnotBs hB).elim
    · exact (hnotCs hC).elim
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hAs
  obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) hentryJ
  obtain ⟨_, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hCentry : Envy v X profile.c entry := by
    change value v profile.c (X profile.c) < value v profile.c (X entry)
    simpa only [hentry, value_singleton] using hgainC
  have hnotEntryS : ¬ Relation.ReflTransGen (Envy v X) entry s :=
    fun h => hnotCs (Relation.ReflTransGen.head hCentry h)
  have hpaths : ∀ i, i ∈ left → i ∈ right → False :=
    fun i hiL hiR => simple_paths_disjoint_of_unreachable pe pa hnotEntryS i hiR hiL
  have hbL : profile.b ∉ left := simple_path_avoids_distinct_source pa hbSource profile.ab
  have hbR : profile.b ∉ right := simple_path_avoids_distinct_source pe hbSource heb
  have hcR : profile.c ∉ right := simple_path_avoids_distinct_source pe hcSource hec
  have hsc : s ≠ profile.c := by
    intro hsc
    apply hnotCs
    rw [hsc]
  have hjc : j ≠ profile.c := fun h => hcR (h ▸ pe.finish_mem)
  have hpartition := profile.private_initial_c_geometry rho
    (profile.singleton_outside_core hXd entry rho hentry)
  let blocks : Fin 4 → Finset Good := ![{p, profile.d}, {profile.y, profile.alpha},
    {profile.x, profile.beta}, {rho, profile.e}]
  have hcard : ∀ k, (blocks k).card ≤ 2 := by
    intro k
    fin_cases k <;> exact Finset.card_le_two
  have hremaining : ∀ i, i ≠ s → i ≠ profile.b → i ≠ j → i ≠ profile.c →
      ∀ g ∈ profile.core ∪ {rho}, v i g ≤ value v i (X i) := by
    intro i _ _ _ hic g hg
    rcases Finset.mem_union.mp hg with hgK | hgr
    · exact profile.core_individual_bound v hv hXd hXe hmax i g hgK
    · have hgrho := Finset.mem_singleton.mp hgr
      subst g
      exact hprivate i hic
  have hcover : ∀ k : Fin 4, ∀ g ∈ profile.core ∪ {rho},
      v (![s, profile.b, j, profile.c] k) g ≤
        value v (![s, profile.b, j, profile.c] k) (blocks k) := by
    intro k g hg
    fin_cases k
    · rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (profile.core_individual_bound v hv hXd hXe hmax s g hgK).trans hgainS.le
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact (hprivate s hsc).trans hgainS.le
    · have hyOwn := individual_le_pair_left v hnonneg profile.b profile.y profile.alpha
      rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (hfavoriteB g hgK).trans hyOwn
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact hrhoB.le.trans hyOwn
    · rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (profile.core_individual_bound v hv hXd hXe hmax j g hgK).trans hguard.le
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact (hprivate j hjc).trans hguard.le
    · have hrhoOwn := individual_le_pair_left v hnonneg profile.c rho profile.e
      rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (profile.core_individual_bound v hv hXd hXe hmax profile.c g hgK).trans
          (hgainC.le.trans hrhoOwn)
      · have hgrho := Finset.mem_singleton.mp hgr
        subst g
        exact hrhoOwn
  apply three_paths_four_pairs_from_tail_bounds v hnonneg X hXd p profile hcSource
    s profile.b entry j rho hentry left [profile.b] right pa (SimpleDirectedPath.single _)
    pe _ hpaths _ {p, profile.d} {profile.y, profile.alpha} {profile.x, profile.beta}
    {rho, profile.e} hpartition.1 hpartition.2 hcard hremaining hcover
  · intro i hiL hib
    exact hbL ((List.mem_singleton.mp hib) ▸ hiL)
  · intro i hib hiR
    exact hbR ((List.mem_singleton.mp hib) ▸ hiR)

/-- A private c-entry with dead target b always gives complete EFX.
The preferred C target is obtained from maximality, then its actual good
is named d. No old anchor path is moved in the final construction. -/
theorem private_c_initial_entry_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hentryJ : Relation.ReflTransGen (Envy v X) entry j)
    (hgainC : value v profile.c (X profile.c) < v profile.c rho)
    (hprivate : ∀ i, i ≠ profile.c → v i rho ≤ value v i (X i))
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨s, f, hfC, hgainS⟩ := unenvied_pair_has_active_observer v hv X hXd hXe hmax p
    profile.free profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c hcSource
  simp only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] at hfC
  rcases hfC with hfd | hfe
  · subst f
    exact private_c_initial_entry_completion_at_d v hv X hXd hXe hmax p profile
      haSource hbSource hcSource hbDead w hw hactive hbeforeB hfavoriteB entry j rho hentry
      hentryJ hgainC hprivate hguard s hgainS
  · subst f
    have hdead' : DeadSource v X p profile.swapWithinC profile.b := by
      simpa only [DeadSource, CoreActive, profile.allocatedCore_swapWithinC] using hbDead
    have hfavorite' : ∀ g ∈ profile.swapWithinC.core, v profile.b g ≤ v profile.b profile.y := by
      simpa only [profile.core_swapWithinC_eq] using hfavoriteB
    exact private_c_initial_entry_completion_at_d v hv X hXd hXe hmax p profile.swapWithinC
      haSource hbSource hcSource hdead' w hw hactive hbeforeB hfavorite' entry j rho hentry
      hentryJ hgainC hprivate hguard s hgainS

end EFXExcessFour

#print axioms EFXExcessFour.private_a_initial_entry_completion
#print axioms EFXExcessFour.private_c_initial_entry_completion
