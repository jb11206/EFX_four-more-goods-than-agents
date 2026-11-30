module

public import EFXExcessFour.DetachedMenus
public import EFXExcessFour.EarlyDead

/-!
# Actual shared and private entries

This interface records old paths and physical singleton labels. Stronger
source comparisons and alternating-cut conclusions are derived later;
they are not fields of the entry data.
-/

@[expose] public section

namespace EFXExcessFour

structure SharedEntryData
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  q : Fin n
  s : Fin n
  j : Fin n
  entryR : Fin n
  entryH : Fin n
  r : Good
  h : Good
  source_a : ∀ i, ¬ Envy v X i profile.a
  source_b : ∀ i, ¬ Envy v X i profile.b
  source_c : ∀ i, ¬ Envy v X i profile.c
  dead_b : DeadSource v X p profile profile.b
  anchorVertices : List (Fin n)
  anchorPath : SimpleDirectedPath (Envy v X) profile.a q anchorVertices
  gain_q : value v q (X q) < value v q {p, profile.y}
  q_before_b : q < profile.b
  earliest_q : ∀ w, CoreActive v X p profile w → q ≤ w
  favourite_b : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y
  gain_j : value v j (X j) < value v j {profile.x, profile.beta}
  r_singleton : X entryR = {r}
  h_singleton : X entryH = {h}
  gain_r_a : value v profile.a (X profile.a) < v profile.a r
  gain_h_a : value v profile.a (X profile.a) < v profile.a h
  gain_h_c : value v profile.c (X profile.c) < v profile.c h
  private_r : ∀ i, i ≠ profile.a → v i r ≤ value v i (X i)
  shared_h : ∀ i, i ≠ profile.a → i ≠ profile.c → v i h ≤ value v i (X i)
  rVertices : List (Fin n)
  hVertices : List (Fin n)
  rPath : SimpleDirectedPath (Envy v X) entryR s rVertices
  hPath : SimpleDirectedPath (Envy v X) entryH j hVertices
  paths_disjoint : ∀ i, i ∈ rVertices → i ∈ hVertices → False
  not_b_s : ¬ Relation.ReflTransGen (Envy v X) profile.b s
  not_c_s : ¬ Relation.ReflTransGen (Envy v X) profile.c s
  gain_s : value v s (X s) < value v s {p, profile.d}

/-- The initial incoming edge may choose the better C good. The base
entry interface above deliberately omits this ranking, because the final
source-swap construction uses an active target without a new ranking. -/
structure RankedSharedEntryData
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) extends SharedEntryData v X p profile where
  favourite_c_at_s : v s profile.e ≤ v s profile.d

/-- Opposing pool preferences exclude an active source endpoint before
any private-entry selection is made. This uses the physical ordinary
residual exchange and the source pool-bottom bound. -/
theorem active_c_target_not_source_a
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (s : Fin n) (F : Good) (hfC : F ∈ X profile.c)
    (hs : Relation.ReflTransGen (Envy v X) profile.a s)
    (hgain : value v s (X s) < value v s {p, F}) : s ≠ profile.a := by
  let base := profile.swapBC
  have hdead : DeadSource v X p base base.c := by
    change DeadSource v X p profile.swapBC profile.b
    simpa only [DeadSource, CoreActive, profile.allocatedCore_swapBC] using hbDead
  obtain ⟨hCA, _⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p base
    haSource hcSource hdead
  obtain ⟨t, z, hCt, hzA, _, hgainT⟩ := source_edge_best_target v X p profile.free
    profile.c profile.a hCA
  obtain ⟨named, hna, hnb, _, hnx, hny, _, _⟩ :=
    base.exists_named_first_two_goods z F hzA hfC
  change named.a = profile.a at hna
  change named.b = profile.c at hnb
  have hnotAt : ¬ Relation.ReflTransGen (Envy v X) named.a t := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a
      (by simp) ⟨t, z, by simpa only [hna] using hreturn, hzA, hgainT⟩
  have hnotCs : ¬ Relation.ReflTransGen (Envy v X) named.b s := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c
      (by simp) ⟨s, F, by simpa only [hnb] using hreturn, hfC, hgain⟩
  let pre : OpposingPoolPairs v X p named := {
    xi := t
    zeta := s
    source_a := by simpa only [hna] using haSource
    source_b := by simpa only [hnb] using hcSource
    reach_b_xi := by simpa only [hnb] using hCt
    reach_a_zeta := by simpa only [hna] using hs
    not_a_xi := hnotAt
    not_b_zeta := hnotCs
    gain_q := by simpa only [hnx] using hgainT
    gain_p := by simpa only [hny] using hgain }
  have hne := opposing_pool_xi_ne_b v hv X hXd hXe hmax p named.swapAB pre.swapAB
  change s ≠ named.a at hne
  simpa only [hna] using hne

theorem shared_entry_data_at_d
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hgainQ : value v q (X q) < value v q {p, profile.y})
    (hbeforeB : q < profile.b)
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j entryH : Fin n) (h : Good) (hH : X entryH = {h})
    (hentryJ : Relation.ReflTransGen (Envy v X) entryH j)
    (hgainHA : value v profile.a (X profile.a) < v profile.a h)
    (hgainHC : value v profile.c (X profile.c) < v profile.c h)
    (hshared : ∀ i, i ≠ profile.a → i ≠ profile.c → v i h ≤ value v i (X i))
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (s : Fin n) (hs : Relation.ReflTransGen (Envy v X) profile.a s)
    (hgainS : value v s (X s) < value v s {p, profile.d})
    (hfavoriteS : v s profile.e ≤ v s profile.d) :
    Nonempty (RankedSharedEntryData v X p profile) := by
  have hsActive : CoreActive v X p profile s :=
    ⟨profile.d, by simp [ThreePairProfile.allocatedCore], hgainS⟩
  have hnotBs : ¬ Relation.ReflTransGen (Envy v X) profile.b s :=
    fun h => hbDead s h hsActive
  have hnotCs : ¬ Relation.ReflTransGen (Envy v X) profile.c s := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c
      (by simp) ⟨s, profile.d, hreturn, by simp [profile.bundle_c], hgainS⟩
  have hsa := active_c_target_not_source_a v hv X hXd hXe hmax p profile
    haSource hcSource hbDead s profile.d (by simp [profile.bundle_c]) hs hgainS
  have hsb : s ≠ profile.b := by
    intro heq
    apply hnotBs
    rw [heq]
  have hsc : s ≠ profile.c := by
    intro heq
    apply hnotCs
    rw [heq]
  obtain ⟨g, hXs⟩ := profile.singletons s hsa hsb hsc
  have henvied := singleton_has_envier v hv X hXd hXe hmax p profile.free s g hXs
  obtain ⟨entryR, r, hR, hgainRA, hprivateR, hentryS, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile haSource hbSource
      s henvied hnotBs hnotCs
  obtain ⟨anchorVertices, anchorPath⟩ := exists_simple_directed_path (Envy v X) hq
  obtain ⟨rVertices, rPath⟩ := exists_simple_directed_path (Envy v X) hentryS
  obtain ⟨hVertices, hPath⟩ := exists_simple_directed_path (Envy v X) hentryJ
  have hCentry : Envy v X profile.c entryH := by
    change value v profile.c (X profile.c) < value v profile.c (X entryH)
    simpa only [hH, value_singleton] using hgainHC
  have hnotHs : ¬ Relation.ReflTransGen (Envy v X) entryH s :=
    fun h => hnotCs (Relation.ReflTransGen.head hCentry h)
  have hpaths : ∀ i, i ∈ rVertices → i ∈ hVertices → False :=
    fun i hiR hiH => simple_paths_disjoint_of_unreachable hPath rPath hnotHs i hiH hiR
  exact ⟨{
    q := q, s := s, j := j, entryR := entryR, entryH := entryH, r := r, h := h
    source_a := haSource, source_b := hbSource, source_c := hcSource, dead_b := hbDead
    anchorVertices := anchorVertices, anchorPath := anchorPath, gain_q := hgainQ
    q_before_b := hbeforeB, earliest_q := hearliest, favourite_b := hfavoriteB
    gain_j := hguard, r_singleton := hR, h_singleton := hH
    gain_r_a := hgainRA, gain_h_a := hgainHA, gain_h_c := hgainHC
    private_r := hprivateR, shared_h := hshared
    rVertices := rVertices, hVertices := hVertices, rPath := rPath, hPath := hPath
    paths_disjoint := hpaths, not_b_s := hnotBs, not_c_s := hnotCs
    gain_s := hgainS, favourite_c_at_s := hfavoriteS }⟩

/-- The active C target and its best-good orientation are selected from
the actual incoming source edge. Only the two names within C may change. -/
theorem exists_shared_entry_data
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hgainQ : value v q (X q) < value v q {p, profile.y})
    (hbeforeB : q < profile.b)
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j entryH : Fin n) (h : Good) (hH : X entryH = {h})
    (hentryJ : Relation.ReflTransGen (Envy v X) entryH j)
    (hgainHA : value v profile.a (X profile.a) < v profile.a h)
    (hgainHC : value v profile.c (X profile.c) < v profile.c h)
    (hshared : ∀ i, i ≠ profile.a → i ≠ profile.c → v i h ≤ value v i (X i))
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) :
    Nonempty (RankedSharedEntryData v X p profile) ∨
      Nonempty (RankedSharedEntryData v X p profile.swapWithinC) := by
  have hdead' : DeadSource v X p profile.swapBC profile.b := by
    simpa only [DeadSource, CoreActive, profile.allocatedCore_swapBC] using hbDead
  obtain ⟨_, hAC⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p profile.swapBC
    haSource hcSource hdead'
  obtain ⟨s, F, hAs, hfC, hbest, hgainS⟩ := source_edge_best_target v X p profile.free
    profile.a profile.c hAC
  simp only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] at hfC
  rcases hfC with hfd | hfe
  · subst F
    exact Or.inl (shared_entry_data_at_d v hv X hXd hXe hmax p profile
      haSource hbSource hcSource hbDead q hq hgainQ hbeforeB hearliest hfavoriteB
      j entryH h hH hentryJ hgainHA hgainHC hshared hguard s hAs hgainS
      (hbest profile.e (by simp [profile.bundle_c])))
  · subst F
    have hbDeadS : DeadSource v X p profile.swapWithinC profile.b := by
      simpa only [DeadSource, CoreActive, profile.allocatedCore_swapWithinC] using hbDead
    have hearliestS : ∀ w, CoreActive v X p profile.swapWithinC w → q ≤ w := by
      simpa only [CoreActive, profile.allocatedCore_swapWithinC] using hearliest
    have hfavoriteS : ∀ g ∈ profile.swapWithinC.core, v profile.b g ≤ v profile.b profile.y := by
      simpa only [profile.core_swapWithinC_eq] using hfavoriteB
    exact Or.inr (shared_entry_data_at_d v hv X hXd hXe hmax p profile.swapWithinC
      haSource hbSource hcSource hbDeadS q hq hgainQ hbeforeB hearliestS hfavoriteS
      j entryH h hH hentryJ hgainHA hgainHC hshared hguard s hAs hgainS
      (hbest profile.d (by simp [profile.bundle_c])))

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem s_not_source (data : SharedEntryData v X p profile) :
    data.s ≠ profile.a ∧ data.s ≠ profile.b ∧ data.s ≠ profile.c := by
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
  have ha := simple_path_avoids_distinct_source data.rPath data.source_a hra
  have hb := simple_path_avoids_distinct_source data.rPath data.source_b hrb
  have hc := simple_path_avoids_distinct_source data.rPath data.source_c hrc
  exact ⟨fun h => ha (h ▸ data.rPath.finish_mem), fun h => hb (h ▸ data.rPath.finish_mem),
    fun h => hc (h ▸ data.rPath.finish_mem)⟩

theorem j_not_source (data : SharedEntryData v X p profile) :
    data.j ≠ profile.a ∧ data.j ≠ profile.b ∧ data.j ≠ profile.c := by
  obtain ⟨hha, hhb, hhc⟩ := profile.singleton_owner_distinct data.entryH data.h data.h_singleton
  have ha := simple_path_avoids_distinct_source data.hPath data.source_a hha
  have hb := simple_path_avoids_distinct_source data.hPath data.source_b hhb
  have hc := simple_path_avoids_distinct_source data.hPath data.source_c hhc
  exact ⟨fun h => ha (h ▸ data.hPath.finish_mem), fun h => hb (h ▸ data.hPath.finish_mem),
    fun h => hc (h ▸ data.hPath.finish_mem)⟩

theorem entries_distinct (data : SharedEntryData v X p profile) : data.entryR ≠ data.entryH := by
  intro heq
  exact data.paths_disjoint data.entryH (heq ▸ data.rPath.start_mem) data.hPath.start_mem

theorem goods_distinct (data : SharedEntryData v X p profile) (hXd : DisjointBundles X) :
    data.r ≠ data.h := by
  simpa only [data.r_singleton, data.h_singleton, Finset.disjoint_singleton_left,
    Finset.mem_singleton] using hXd data.entries_distinct

theorem h_low_at_b (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X) :
    v profile.b data.h < v profile.b profile.y :=
  original_guard_ancestor_good_low_at_target v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices data.anchorPath
    data.gain_q data.q_before_b data.favourite_b data.j data.gain_j data.entryH data.h
    data.h_singleton data.hPath.reachable

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.active_c_target_not_source_a
#print axioms EFXExcessFour.shared_entry_data_at_d
#print axioms EFXExcessFour.exists_shared_entry_data
#print axioms EFXExcessFour.SharedEntryData.h_low_at_b
