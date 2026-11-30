module

public import EFXExcessFour.ActiveGraph
public import EFXExcessFour.MultiPathMenus
public import EFXExcessFour.RegionalBounds

/-!
# Consequences of physical marked-edge witnesses

The reverse-edge obstruction is derived from the actual two-path exchange.
Finite graph consequences retain the actual path/favourite definition of
markedness; no exclusion table is installed as an assumption.
-/

@[expose] public section

namespace EFXExcessFour

/-- The existing physical reverse-edge exchange applied to the graph's
existentially packaged marked witness. -/
theorem marked_ab_no_ba {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.b) :
    ¬ SourceEdge v X p profile.b profile.a := by
  intro hedge
  obtain ⟨w, f, left, leftPath, hf, hfavorite, hactiveW, earlier, hmark, hpriority⟩ := hmark
  obtain ⟨t, g, hpath, hg, hactiveT⟩ := hedge
  obtain ⟨right, rightPath⟩ := exists_simple_directed_path (Envy v X) hpath
  exact marked_reverse_edge_exclusion v hv X hXd hXe hmax p profile
    haSource hcSource w t earlier left right leftPath rightPath hmark hpriority
    f hf hfavorite hactiveW g hg hactiveT

/-- Every marked edge on the actual three-owner graph excludes its
reverse ordinary edge, independently of how the owners are named. -/
theorem markedSourceEdge_no_reverse {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (hmark : MarkedSourceEdge v X p profile r s) : ¬ SourceEdge v X p s r := by
  have hrs : r ≠ s := by
    intro heq
    subst s
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hmark)
  obtain ⟨q, hqa, hqb, hcore, howners⟩ := profile.exists_relabel_two r s hr hs hrs
  have hmarkq : MarkedSourceEdge v X p q q.a q.b := by
    simpa only [MarkedSourceEdge, hqa, hqb, hcore] using hmark
  have hqaOwner : q.a ∈ profile.pairOwners := by rw [← howners]; simp
  have hqcOwner : q.c ∈ profile.pairOwners := by rw [← howners]; simp
  have hno := marked_ab_no_ba v hv X hXd hXe hmax p q
    (hSources q.a hqaOwner) (hSources q.c hqcOwner) hmarkq
  simpa only [hqa, hqb] using hno

/-- Two marks cannot leave the same source for distinct owners: their
reverse exclusions would remove every possible incoming edge. -/
theorem markedSourceEdge_same_tail {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s t : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (ht : t ∈ profile.pairOwners)
    (hrsMark : MarkedSourceEdge v X p profile r s)
    (hrtMark : MarkedSourceEdge v X p profile r t) : s = t := by
  by_contra hst
  have hrs : r ≠ s := by
    intro heq
    subst s
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hrsMark)
  have hrt : r ≠ t := by
    intro heq
    subst t
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hrtMark)
  obtain ⟨u, hu, hur, _, hedge⟩ :=
    profile_sourceEdge_incoming v hv X hXd hXe hmax p profile r hr (hSources r hr)
  rcases profile.three_distinct_cover r s t hr hs ht hrs hrt hst u hu with hu | hu | hu
  · exact hur hu
  · subst u
    exact markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
      hSources r s hr hs hrsMark hedge
  · subst u
    exact markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
      hSources r t hr ht hrtMark hedge

/-- If two marks have a common head, the head is dead. This graph
consequence is a premise for the further physical common-head exchange. -/
theorem markedSourceEdge_same_head_dead {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s t : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (ht : t ∈ profile.pairOwners) (hrs : r ≠ s)
    (hrtMark : MarkedSourceEdge v X p profile r t)
    (hstMark : MarkedSourceEdge v X p profile s t) : DeadSource v X p profile t := by
  have hrt : r ≠ t := by
    intro heq
    subst t
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hrtMark)
  have hst : s ≠ t := by
    intro heq
    subst t
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile s hs
      (markedSourceEdge_sourceEdge v X p profile hstMark)
  apply (deadSource_iff_no_outgoing v X p profile t).mpr
  intro u hu hedge
  rcases profile.three_distinct_cover r s t hr hs ht hrs hrt hst u hu with hu | hu | hu
  · subst u
    exact markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
      hSources r t hr ht hrtMark hedge
  · subst u
    exact markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
      hSources s t hs ht hstMark hedge
  · subst u
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile t ht hedge

/-- Successive marks force a third active edge, and the three actual path
shifts produce a partial EFX allocation with an earlier strict gain. -/
theorem marked_ab_bc_exclusion {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (habMark : MarkedSourceEdge v X p profile profile.a profile.b)
    (hbcMark : MarkedSourceEdge v X p profile profile.b profile.c) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hnoBA := markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
    hSources profile.a profile.b (by simp) (by simp) habMark
  have hca : SourceEdge v X p profile.c profile.a := by
    obtain ⟨r, hr, hra, _, hedge⟩ := profile_sourceEdge_incoming
      v hv X hXd hXe hmax p profile profile.a (by simp)
        (hSources profile.a (by simp))
    rcases (profile.mem_pairOwners r).mp hr with hra' | hrb | hrc
    · exact False.elim (hra hra')
    · subst r
      exact False.elim (hnoBA hedge)
    · subst r
      exact hedge
  obtain ⟨w, f, left, pa, hf, hfavoriteW, hactiveW, earlyA, hearlyA, hpriorityA⟩ := habMark
  obtain ⟨t, h, middle, pb, hh, hfavoriteT, hactiveT, earlyB, hearlyB, hpriorityB⟩ := hbcMark
  obtain ⟨u, g, hcu, hg, hactiveU⟩ := hca
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hcu
  have hnotBW : ¬ Relation.ReflTransGen (Envy v X) profile.b w := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b
      (by simp) ⟨w, f, hpath, hf, hactiveW⟩
  have hnotCT : ¬ Relation.ReflTransGen (Envy v X) profile.c t := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c
      (by simp) ⟨t, h, hpath, hh, hactiveT⟩
  have hnotAU : ¬ Relation.ReflTransGen (Envy v X) profile.a u := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a
      (by simp) ⟨u, g, hpath, hg, hactiveU⟩
  have hab : ∀ i, i ∈ left → i ∈ middle → False := by
    intro i hiL hiM
    exact simple_paths_disjoint_of_unreachable pb pa hnotBW i hiM hiL
  have hac : ∀ i, i ∈ left → i ∈ right → False :=
    simple_paths_disjoint_of_unreachable pa pc hnotAU
  have hbc : ∀ i, i ∈ middle → i ∈ right → False := by
    intro i hiM hiR
    exact simple_paths_disjoint_of_unreachable pc pb hnotCT i hiR hiM
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hpgCore : ({p, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzp | hzg
    · subst z
      exact hpCore
    · subst z
      exact profile.pair_a_subset_core hg
  have hBg : Disjoint (X profile.b) ({p, g} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzB hzPg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzPg
    rcases hzPg with hzp | hzg
    · subst z
      exact profile.free profile.b hzB
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ab) hg hzB
  have hCg : Disjoint (X profile.c) ({p, g} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzPg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzPg
    rcases hzPg with hzp | hzg
    · subst z
      exact profile.free profile.c hzC
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ac) hg hzC
  have hsubset : X profile.b ∪ X profile.c ∪ {p, g} ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact profile.pair_b_subset_core hz
      · exact profile.pair_c_subset_core hz
    · exact hpgCore hz
  have hsafePg := profile.core_pair_safe v hv hXd hXe hmax
    p g hpCore (profile.pair_a_subset_core hg)
  have hcardB : (X profile.b).card ≤ 2 := by
    rw [profile.bundle_b]
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.y ({profile.beta} : Finset Good)
  have hcardC : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({profile.e} : Finset Good)
  have hcardPg : ({p, g} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({g} : Finset Good)
  have hwCore : ∀ z ∈ profile.core, v w z ≤ value v w (X profile.b) := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile
      (hSources profile.a (by simp)) pa earlyA hearlyA hpriorityA f hfavoriteW).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core w f hcover (X profile.b) hf
  have htCore : ∀ z ∈ profile.core, v t z ≤ value v t (X profile.c) := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile
      (hSources profile.b (by simp)) pb earlyB hearlyB hpriorityB h hfavoriteT).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core t h hcover (X profile.c) hh
  have huCore : ∀ z ∈ profile.core, v u z ≤ value v u {p, g} := by
    intro z hz
    exact (profile.core_individual_bound v hv hXd hXe hmax u z hz).trans hactiveU.le
  have haccW := accepts_three_of_core_coverage v hnonneg w profile.core
    (X profile.b) (X profile.b) (X profile.c) {p, g} hwCore hcardB hcardC hcardPg
      profile.pair_b_subset_core profile.pair_c_subset_core hpgCore
  have haccT := accepts_three_of_core_coverage v hnonneg t profile.core
    (X profile.c) (X profile.b) (X profile.c) {p, g} htCore hcardB hcardC hcardPg
      profile.pair_b_subset_core profile.pair_c_subset_core hpgCore
  have haccU := accepts_three_of_core_coverage v hnonneg u profile.core
    {p, g} (X profile.b) (X profile.c) {p, g} huCore hcardB hcardC hcardPg
      profile.pair_b_subset_core profile.pair_c_subset_core hpgCore
  have finish : ∀ gain, gain < w → gain < t →
      ((gain ∈ left ∧ gain ≠ w) ∨ (gain ∈ middle ∧ gain ≠ t)) → False := by
    intro gain hgw hgt hgain
    apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
      w t u left middle right pa pb pc hab hac hbc
      (X profile.b) (X profile.c) {p, g} (hXd profile.bc) hBg hCg hsubset
      (old_bundle_safe v X hXe profile.b) (old_bundle_safe v X hXe profile.c)
      hsafePg haccW haccT haccU gain
      (fun hwg => False.elim ((lt_asymm hgw) hwg))
      (fun htg => False.elim ((lt_asymm hgt) htg))
      (fun _ => hactiveU.le)
    rcases hgain with hgain | hgain
    · exact Or.inr (Or.inr (Or.inr (Or.inl hgain)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgain))))
  by_cases hAB : earlyA ≤ earlyB
  · exact finish earlyA hpriorityA (hAB.trans_lt hpriorityB)
      (Or.inl ⟨hearlyA, ne_of_lt hpriorityA⟩)
  · have hBA : earlyB < earlyA := lt_of_not_ge hAB
    exact finish earlyB (hBA.trans hpriorityA) hpriorityB
      (Or.inr ⟨hearlyB, ne_of_lt hpriorityB⟩)

/-- The successive-mark obstruction is independent of the labels chosen
for the three sources. -/
theorem markedSourceEdge_no_successive {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s t : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (ht : t ∈ profile.pairOwners)
    (hrsMark : MarkedSourceEdge v X p profile r s)
    (hstMark : MarkedSourceEdge v X p profile s t) : False := by
  have hrs : r ≠ s := by
    intro heq
    subst s
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hrsMark)
  have hst : s ≠ t := by
    intro heq
    subst t
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile s hs
      (markedSourceEdge_sourceEdge v X p profile hstMark)
  have hrt : r ≠ t := by
    intro heq
    subst t
    exact markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile hSources r s hr hs
      hrsMark (markedSourceEdge_sourceEdge v X p profile hstMark)
  obtain ⟨q, hqa, hqb, hcore, howners⟩ := profile.exists_relabel_two r s hr hs hrs
  have htq : t ∈ q.pairOwners := by simpa only [howners] using ht
  have hqc : q.c = t := by
    rcases (q.mem_pairOwners t).mp htq with hta | htb | htc
    · exact False.elim (hrt (hta.trans hqa).symm)
    · exact False.elim (hst (htb.trans hqb).symm)
    · exact htc.symm
  have habMark : MarkedSourceEdge v X p q q.a q.b := by
    simpa only [MarkedSourceEdge, hqa, hqb, hcore] using hrsMark
  have hbcMark : MarkedSourceEdge v X p q q.b q.c := by
    simpa only [MarkedSourceEdge, hqb, hqc, hcore] using hstMark
  have hSourcesQ : ∀ u ∈ q.pairOwners, ∀ i, ¬ Envy v X i u := by
    intro u hu
    apply hSources u
    simpa only [howners] using hu
  exact marked_ab_bc_exclusion v hv X hXd hXe hmax p q hSourcesQ habMark hbcMark

/-- An a-to-c mark forces the missing incoming edge b-to-a. -/
theorem marked_ac_forces_ba {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c) :
    SourceEdge v X p profile.b profile.a := by
  obtain ⟨r, hr, hra, _, hedge⟩ := profile_sourceEdge_incoming v hv X hXd hXe hmax p profile
    profile.a (by simp) (hSources profile.a (by simp))
  rcases (profile.mem_pairOwners r).mp hr with hra' | hrb | hrc
  · exact False.elim (hra hra')
  · subst r
    exact hedge
  · subst r
    exact False.elim (markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
      hSources profile.a profile.c (by simp) (by simp) hmark hedge)

/-- If the head of the mark is dead, incomingness of b forces a-to-b. -/
theorem marked_ac_dead_forces_ab {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hcDead : DeadSource v X p profile profile.c) :
    SourceEdge v X p profile.a profile.b := by
  obtain ⟨r, hr, hrb, _, hedge⟩ := profile_sourceEdge_incoming v hv X hXd hXe hmax p profile
    profile.b (by simp) (hSources profile.b (by simp))
  rcases (profile.mem_pairOwners r).mp hr with hra | hrb' | hrc
  · subst r
    exact hedge
  · exact False.elim (hrb hrb')
  · subst r
    exact False.elim ((deadSource_iff_no_outgoing v X p profile profile.c).mp
      hcDead profile.b (by simp) hedge)

/-- If the marked head is nondead, its only possible outgoing target is b. -/
theorem marked_ac_nondead_forces_cb {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcLive : ¬ DeadSource v X p profile profile.c) :
    SourceEdge v X p profile.c profile.b := by
  obtain ⟨s, hs, hedge⟩ := (not_deadSource_iff_outgoing v X p profile profile.c).mp hcLive
  rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
  · subst s
    exact False.elim (markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile
      hSources profile.a profile.c (by simp) (by simp) hmark hedge)
  · subst s
    exact hedge
  · subst s
    exact False.elim (profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile
      profile.c (by simp) hedge)

/-- The dead third region satisfies the same residual-pair bound as the
first region. A marked path supplies a safe favourite-containing C row;
its earlier participant protects that row's possible loss. -/
theorem marked_dead_third_region_residual_bound {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ j, ¬ Envy v X j profile.a)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (g : Good) (hg : g ∈ X profile.a)
    (hactiveXi : value v xi (X xi) < value v xi {p, g})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (D : Finset Good) (hDsub : D ⊆ X profile.a ∪ X profile.b)
    (hDcard : D.card ≤ 2) (hgNot : g ∉ D) :
    value v i D ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hprefer : value v i (X i) < value v i D := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  obtain ⟨w, f, left, pa, hf, hfavorite, hactiveW, earlier, hearlier, hpriority⟩ := hmark
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hxi
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hi
  have hxiNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a
      (by simp) ⟨xi, g, hpath, hg, hactiveXi⟩
  have hwNotC : ¬ Relation.ReflTransGen (Envy v X) profile.c w := by
    intro hpath
    exact hcDead w hpath ⟨f,
      (profile.mem_allocatedCore_iff f).mpr ⟨profile.c, by simp, hf⟩, hactiveW⟩
  have hxiNotC : ¬ Relation.ReflTransGen (Envy v X) profile.c xi := by
    intro hpath
    exact hcDead xi hpath ⟨g,
      (profile.mem_allocatedCore_iff g).mpr ⟨profile.a, by simp, hg⟩, hactiveXi⟩
  have hab : ∀ j, j ∈ left → j ∈ middle → False :=
    simple_paths_disjoint_of_unreachable pa pb hxiNotA
  have hac : ∀ j, j ∈ left → j ∈ right → False := by
    intro j hjL hjR
    exact simple_paths_disjoint_of_unreachable pc pa hwNotC j hjR hjL
  have hbc : ∀ j, j ∈ middle → j ∈ right → False := by
    intro j hjM hjR
    exact simple_paths_disjoint_of_unreachable pc pb hxiNotC j hjR hjM
  have hDCore : D ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp (hDsub hz) with hza | hzb
    · exact profile.pair_a_subset_core hza
    · exact profile.pair_b_subset_core hzb
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hQCore : ({p, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzp | hzg
    · subst z
      exact hpCore
    · subst z
      exact profile.pair_a_subset_core hg
  have hpNot : p ∉ D := by
    intro hpD
    rcases Finset.mem_union.mp (hDsub hpD) with hpa | hpb
    · exact profile.free profile.a hpa
    · exact profile.free profile.b hpb
  have hCQ : Disjoint (X profile.c) ({p, g} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzg
    · subst z
      exact profile.free profile.c hzC
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ac) hg hzC
  have hCD : Disjoint (X profile.c) D := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzD
    rcases Finset.mem_union.mp (hDsub hzD) with hzA | hzB
    · exact Finset.disjoint_left.mp (hXd profile.ac) hzA hzC
    · exact Finset.disjoint_left.mp (hXd profile.bc) hzB hzC
  have hQD : Disjoint ({p, g} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzg
    · subst z
      exact hpNot hzD
    · subst z
      exact hgNot hzD
  have hsubset : X profile.c ∪ {p, g} ∪ D ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact profile.pair_c_subset_core hz
      · exact hQCore hz
    · exact hDCore hz
  have hQsafe := profile.core_pair_safe v hv hXd hXe hmax
    p g hpCore (profile.pair_a_subset_core hg)
  have hDsafe : DeletionSafe v (fun j => value v j (X j)) D := by
    intro j z hz
    exact deletion_bound_card_le_two v j D _ (value_nonnegative v hnonneg j (X j))
      hDcard (fun f hf => profile.core_individual_bound v hv hXd hXe hmax j f (hDCore hf))
      z hz
  have hcardC : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({profile.e} : Finset Good)
  have hcardQ : ({p, g} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({g} : Finset Good)
  have hwCore : ∀ z ∈ profile.core, v w z ≤ value v w (X profile.c) := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile
      haSource pa earlier hearlier hpriority f hfavorite).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core w f hcover (X profile.c) hf
  have hxiCore : ∀ z ∈ profile.core, v xi z ≤ value v xi {p, g} := by
    intro z hz
    exact (profile.core_individual_bound v hv hXd hXe hmax xi z hz).trans hactiveXi.le
  have hiCore : ∀ z ∈ profile.core, v i z ≤ value v i D := by
    intro z hz
    exact (profile.core_individual_bound v hv hXd hXe hmax i z hz).trans hprefer.le
  have haccW := accepts_three_of_core_coverage v hnonneg w profile.core
    (X profile.c) (X profile.c) {p, g} D hwCore hcardC hcardQ hDcard
      profile.pair_c_subset_core hQCore hDCore
  have haccXi := accepts_three_of_core_coverage v hnonneg xi profile.core
    {p, g} (X profile.c) {p, g} D hxiCore hcardC hcardQ hDcard
      profile.pair_c_subset_core hQCore hDCore
  have haccI := accepts_three_of_core_coverage v hnonneg i profile.core
    D (X profile.c) {p, g} D hiCore hcardC hcardQ hDcard
      profile.pair_c_subset_core hQCore hDCore
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    w xi i left middle right pa pb pc hab hac hbc
    (X profile.c) {p, g} D hCQ hCD hQD hsubset
    (old_bundle_safe v X hXe profile.c) hQsafe hDsafe haccW haccXi haccI earlier
    (fun hwe => False.elim ((lt_asymm hpriority) hwe))
    (fun _ => hactiveXi.le) (fun _ => hprefer.le)
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hearlier, ne_of_lt hpriority⟩)))

/-- In the marked-dead configuration, every alpha cross pair is tolerated
throughout both the a-region and the dead c-region. -/
theorem marked_dead_alpha_cross_bound {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ j, ¬ Envy v X j profile.a)
    (hcSource : ∀ j, ¬ Envy v X j profile.c)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hactiveXi : value v xi (X xi) < value v xi {p, profile.x})
    (i : Fin n)
    (hi : Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i)
    (z : Good) (hz : z ∈ X profile.b) :
    value v i {profile.alpha, z} ≤ value v i (X i) := by
  have hx : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have halpha : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hsub : ({profile.alpha, z} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hga | hgz
    · subst g
      exact Finset.mem_union_left _ halpha
    · subst g
      exact Finset.mem_union_right _ hz
  have hcard : ({profile.alpha, z} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.alpha ({z} : Finset Good)
  have hxNot : profile.x ∉ ({profile.alpha, z} : Finset Good) := by
    intro hxD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
    rcases hxD with hxa | hxz
    · exact profile.pair_a_ne hxa
    · have hxb : profile.x ∈ X profile.b := hxz.symm ▸ hz
      exact Finset.disjoint_left.mp (hXd profile.ab) hx hxb
  rcases hi with hi | hi
  · exact regional_residual_pair_bound v hv X hXd hXe hmax p profile hcSource
      xi hxi profile.x hx hactiveXi i hi {profile.alpha, z} hsub hcard hxNot
  · exact marked_dead_third_region_residual_bound v hv X hXd hXe hmax p profile
      haSource hmark hcDead xi hxi profile.x hx hactiveXi i hi
      {profile.alpha, z} hsub hcard hxNot

/-- Two marks into c force both third-region cross-pair bounds, each using
its own marked path; the two marked endpoints need not coincide. -/
theorem common_head_cross_bounds {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (haMark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hbMark : MarkedSourceEdge v X p profile profile.b profile.c)
    (xi zeta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hzeta : Relation.ReflTransGen (Envy v X) profile.a zeta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hzetaGain : value v zeta (X zeta) < value v zeta {p, profile.y}) :
    (∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i)) ∧
    (∀ i, (Relation.ReflTransGen (Envy v X) profile.b i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i)) := by
  have hcDead := markedSourceEdge_same_head_dead v hv X hXd hXe hmax p profile hSources
    profile.a profile.b profile.c (by simp) (by simp) (by simp) profile.ab haMark hbMark
  constructor
  · intro i hi z hz
    exact marked_dead_alpha_cross_bound v hv X hXd hXe hmax p profile
      (hSources profile.a (by simp)) (hSources profile.c (by simp)) haMark hcDead
      xi hxi hxiGain i hi z hz
  · have hmarkSwap : MarkedSourceEdge v X p profile.swapAB profile.swapAB.a profile.swapAB.c := by
      unfold MarkedSourceEdge
      rw [profile.allocatedCore_swapAB]
      have ha : profile.swapAB.a = profile.b := rfl
      have hc : profile.swapAB.c = profile.c := rfl
      rw [ha, hc]
      exact hbMark
    have hdeadSwap : DeadSource v X p profile.swapAB profile.swapAB.c := by
      unfold DeadSource CoreActive
      rw [profile.allocatedCore_swapAB]
      have hc : profile.swapAB.c = profile.c := rfl
      rw [hc]
      exact hcDead
    intro i hi z hz
    exact marked_dead_alpha_cross_bound v hv X hXd hXe hmax p profile.swapAB
      (hSources profile.b (by simp)) (hSources profile.c (by simp)) hmarkSwap hdeadSwap
      zeta hzeta hzetaGain i hi z hz

end EFXExcessFour

#print axioms EFXExcessFour.markedSourceEdge_no_reverse
#print axioms EFXExcessFour.markedSourceEdge_same_tail
#print axioms EFXExcessFour.markedSourceEdge_same_head_dead
#print axioms EFXExcessFour.markedSourceEdge_no_successive
#print axioms EFXExcessFour.marked_dead_third_region_residual_bound
