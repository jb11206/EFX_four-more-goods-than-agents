module

public import EFXExcessFour.ThreeSources
public import EFXExcessFour.DeadSpokes
public import EFXExcessFour.Anchor
public import EFXExcessFour.AnchorExchanges
public import EFXExcessFour.DirectGuardMenus

/-!
# Excluding a dead source before the earliest active row

All priorities refer to the original allocation. The dead region may
overlap another source region; path disjointness below follows from the
actual absence of active descendants of the dead source.
-/

@[expose] public section

namespace EFXExcessFour

theorem early_dead_region_precedes_active
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (q : Fin n) (hmin : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hcDead : DeadSource v X p profile profile.c) (hbefore : profile.c < q)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (w : Fin n) (hw : CoreActive v X p profile w) : i < w := by
  have hSources : ∀ s ∈ profile.pairOwners, ∀ j, ¬ Envy v X j s := by
    intro s hs
    rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
    · subst s
      exact haSource
    · subst s
      exact hbSource
    · subst s
      exact hcSource
  have hleast : ∀ s, (∀ j, ¬ Envy v X j s) → profile.c ≤ s := by
    intro s hs
    have hsOwner : s ∈ profile.pairOwners := (profile.mem_pairOwners s).mpr
      (ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile s hs)
    by_cases hsDead : DeadSource v X p profile s
    · have hsc := at_most_one_deadSource v hv X hXd hXe hmax p profile hSources
        s profile.c hsOwner (by simp) hsDead hcDead
      exact hsc.symm.le
    · exact hbefore.le.trans (earliest_active_le_nondead_source v hv X hXd hXe hmax p
        profile hNoMarks q hmin s hs hsDead)
  have hic := descendant_precedes_all_sources v hv X hXd hXe hmax p profile
    haSource hbSource hcSource profile.c hleast hi profile.c hcSource
  exact hic.trans_lt (hbefore.trans_le (hmin w hw))

/-- Three actual source paths give a partial EFX contradiction when the
third source improves before either of the two potentially losing rows.
The third source may improve internally or receive its endpoint block. -/
theorem early_dead_three_path_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n)
    (ha : Relation.ReflTransGen (Envy v X) profile.a ra)
    (hb : Relation.ReflTransGen (Envy v X) profile.b rb)
    (hc : Relation.ReflTransGen (Envy v X) profile.c rc)
    (hab : (¬ Relation.ReflTransGen (Envy v X) profile.b ra) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.a rb))
    (hac : ¬ Relation.ReflTransGen (Envy v X) profile.c ra)
    (hbc : ¬ Relation.ReflTransGen (Envy v X) profile.c rb)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAK : A ⊆ profile.core) (hBK : B ⊆ profile.core) (hCK : C ⊆ profile.core)
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2) (hCc : C.card ≤ 2)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (hbeforeA : profile.c < ra)
    (hbeforeB : profile.c < rb ∨ value v rb (X rb) ≤ value v rb B)
    (hgainC : value v rc (X rc) < value v rc C) : False := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) ha
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hb
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hc
  have hab' : ∀ i, i ∈ left → i ∈ middle → False := by
    rcases hab with h | h
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pb pa h i hj hi
    · exact simple_paths_disjoint_of_unreachable pa pb h
  have hac' : ∀ i, i ∈ left → i ∈ right → False :=
    fun i hi hj => simple_paths_disjoint_of_unreachable pc pa hac i hj hi
  have hbc' : ∀ i, i ∈ middle → i ∈ right → False :=
    fun i hi hj => simple_paths_disjoint_of_unreachable pc pb hbc i hj hi
  refine three_path_menu_priority_contradiction v (positive_nonnegative v hv) X hXd hXe hmax
    p profile ra rb rc left middle right pa pb pc hab' hac' hbc' A B C hAB hAC hBC
    (Finset.union_subset (Finset.union_subset hAK hBK) hCK)
    (profile.core_small_safe v hv hXd hXe hmax A hAc hAK)
    (profile.core_small_safe v hv hXd hXe hmax B hBc hBK)
    (profile.core_small_safe v hv hXd hXe hmax C hCc hCK)
    haccA haccB haccC profile.c
    (fun h => (lt_asymm hbeforeA h).elim) ?_ (fun _ => hgainC.le) ?_
  · intro h
    rcases hbeforeB with hbeforeB | hfloor
    · exact (lt_asymm hbeforeB h).elim
    · exact hfloor
  · by_cases heq : rc = profile.c
    · exact Or.inr (Or.inr (Or.inl ⟨heq.symm, hgainC⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc.start_mem, Ne.symm heq⟩))))

/-- A favourite of the opposing active endpoint lies at the chosen best
good of A or in C. A favourite in its own source pair would be an active
return. Equal values cause no choice problem: the chosen A-good is used. -/
theorem opposing_endpoint_favourite_in_first_or_third
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hgain : value v xi (X xi) < value v xi {p, profile.x})
    (hbestA : ∀ g ∈ X profile.a, v xi g ≤ v xi profile.x) :
    ∃ f, (f = profile.x ∨ f ∈ X profile.c) ∧
      (∀ g ∈ profile.allocatedCore, v xi g ≤ v xi f) ∧
      value v xi (X xi) < value v xi {p, f} := by
  have hxCore : profile.x ∈ profile.allocatedCore := by simp [ThreePairProfile.allocatedCore]
  obtain ⟨f, hf, hfavorite, hactive⟩ := coreActive_exists_favorite v X p profile xi
    ⟨profile.x, hxCore, hgain⟩
  rw [profile.allocatedCore_eq_pair_union] at hf
  rcases Finset.mem_union.mp hf with hfAB | hfC
  · rcases Finset.mem_union.mp hfAB with hfA | hfB
    · exact ⟨profile.x, Or.inl rfl, fun g hg => (hfavorite g hg).trans (hbestA f hfA), hgain⟩
    · exact False.elim (profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile
        profile.b (by simp) ⟨xi, f, hxi, hfB, hactive⟩)
  · exact ⟨f, Or.inr hfC, hfavorite, hactive⟩

theorem ThreePairProfile.core_eq_pool_allocated
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.core = {p} ∪ profile.allocatedCore := by
  ext g
  simp only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- An active favourite in the dead pair forces the ordinary residual
pair bound throughout the dead region. Both alternatives for the pool
value are realized by physical three-path assignments. -/
theorem early_dead_c_favourite_residual_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcDead : DeadSource v X p profile profile.c)
    (w xi : Fin n) (f : Good)
    (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hfC : f ∈ X profile.c)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f)
    (hwActive : CoreActive v X p profile w)
    (hgainXi : value v xi (X xi) < value v xi {p, profile.x})
    (hbestXiA : ∀ g ∈ X profile.a, v xi g ≤ v xi profile.x)
    (hbeforeW : profile.c < w) (hbeforeXi : profile.c < xi)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (D : Finset Good) (hDsub : D ⊆ X profile.a ∪ X profile.b)
    (hDcard : D.card ≤ 2) (hxNot : profile.x ∉ D) :
    value v i D ≤ value v i (X i) := by
  classical
  apply le_of_not_gt
  intro hgainD
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hxAllocated : profile.x ∈ profile.allocatedCore := by
    simp [ThreePairProfile.allocatedCore]
  have hxiActive : CoreActive v X p profile xi := ⟨profile.x, hxAllocated, hgainXi⟩
  have hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a
      (by simp) ⟨xi, profile.x, hreturn, hxA, hgainXi⟩
  have hnotCw : ¬ Relation.ReflTransGen (Envy v X) profile.c w :=
    fun h => hcDead w h hwActive
  have hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi :=
    fun h => hcDead xi h hxiActive
  have hDallocated : D ⊆ profile.allocatedCore := by
    intro g hg
    rw [profile.allocatedCore_eq_pair_union]
    exact Finset.mem_union_left _ (hDsub hg)
  have hDcore : D ⊆ profile.core := by
    intro g hg
    rw [profile.core_eq_pool_allocated]
    exact Finset.mem_union_right _ (hDallocated hg)
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hQcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hpCore, profile.pair_a_subset_core hxA⟩
  have hpNot : p ∉ D := by
    intro hpD
    rcases Finset.mem_union.mp (hDsub hpD) with hpA | hpB
    · exact profile.free profile.a hpA
    · exact profile.free profile.b hpB
  have hCQ : Disjoint (X profile.c) ({p, profile.x} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgC hgQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgx
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hxA hgC
  have hCD : Disjoint (X profile.c) D := by
    apply Finset.disjoint_left.mpr
    intro g hgC hgD
    rcases Finset.mem_union.mp (hDsub hgD) with hgA | hgB
    · exact Finset.disjoint_left.mp (hXd profile.ac) hgA hgC
    · exact Finset.disjoint_left.mp (hXd profile.bc) hgB hgC
  have hQD : Disjoint ({p, profile.x} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgx
    · subst g
      exact hpNot hgD
    · subst g
      exact hxNot hgD
  have hCcard : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    exact Finset.card_le_two
  have hQsafe := profile.core_small_safe v hv hXd hXe hmax
    {p, profile.x} Finset.card_le_two hQcore
  have hDsafe := profile.core_small_safe v hv hXd hXe hmax D hDcard hDcore
  have hCsafe := old_bundle_safe v X hXe profile.c
  have hcoverAllocated := marked_endpoint_bundle_coverage v hnonneg profile.allocatedCore
    w f hfavorite (X profile.c) hfC
  by_cases hpool : v w p ≤ value v w (X profile.c)
  · have hcoverCore : ∀ g ∈ profile.core, v w g ≤ value v w (X profile.c) := by
      intro g hg
      rw [profile.core_eq_pool_allocated] at hg
      rcases Finset.mem_union.mp hg with hgp | hg
      · have heq := Finset.mem_singleton.mp hgp
        subst g
        exact hpool
      · exact hcoverAllocated g hg
    apply early_dead_three_path_contradiction v hv X hXd hXe hmax p profile
      w xi i hw hxi hi (Or.inr hnotAxi) hnotCw hnotCxi
      (X profile.c) {p, profile.x} D hCQ hCD hQD
      profile.pair_c_subset_core hQcore hDcore hCcard Finset.card_le_two hDcard
      (accepts_three_of_core_coverage v hnonneg w profile.core (X profile.c)
        (X profile.c) {p, profile.x} D hcoverCore hCcard Finset.card_le_two hDcard
        profile.pair_c_subset_core hQcore hDcore)
      (accepts_three_of_old_floor v _ _ _ _ _ hCsafe hQsafe hDsafe xi hgainXi.le)
      (accepts_three_of_old_floor v _ _ _ _ _ hCsafe hQsafe hDsafe i hgainD.le)
      hbeforeW (Or.inr hgainXi.le) hgainD
  · have hpoolStrict : value v w (X profile.c) < v w p := lt_of_not_ge hpool
    obtain ⟨fXi, hfXi, hfavoriteXi, _⟩ := opposing_endpoint_favourite_in_first_or_third
      v hv X hXd hXe hmax p profile xi hxi hgainXi hbestXiA
    have hfAllocated : fXi ∈ profile.allocatedCore := by
      rcases hfXi with hfx | hfC'
      · subst fXi
        exact hxAllocated
      · rw [profile.allocatedCore_eq_pair_union]
        exact Finset.mem_union_right _ hfC'
    have hpf := profile.pool_ne_allocatedCore fXi hfAllocated
    have hfNotD : fXi ∉ D := by
      intro hfD
      rcases hfXi with hfx | hfC'
      · exact hxNot (hfx ▸ hfD)
      · exact Finset.disjoint_left.mp hCD hfC' hfD
    have hPcore : ({p} : Finset Good) ⊆ profile.core := Finset.singleton_subset_iff.mpr hpCore
    have hFcore : ({fXi} : Finset Good) ⊆ profile.core := by
      apply Finset.singleton_subset_iff.mpr
      rw [profile.core_eq_pool_allocated]
      exact Finset.mem_union_right _ hfAllocated
    have hPF : Disjoint ({p} : Finset Good) {fXi} := by simp [hpf]
    have hPD : Disjoint ({p} : Finset Good) D := by simpa using hpNot
    have hFD : Disjoint ({fXi} : Finset Good) D := by simpa using hfNotD
    have hPcard : ({p} : Finset Good).card ≤ 2 := by simp
    have hFcard : ({fXi} : Finset Good).card ≤ 2 := by simp
    have hPsafe := profile.core_small_safe v hv hXd hXe hmax {p} hPcard hPcore
    have hFsafe := profile.core_small_safe v hv hXd hXe hmax {fXi} hFcard hFcore
    have hcoverP : ∀ g ∈ profile.core, v w g ≤ value v w {p} := by
      intro g hg
      rw [value_singleton]
      rw [profile.core_eq_pool_allocated] at hg
      rcases Finset.mem_union.mp hg with hgp | hg
      · have heq := Finset.mem_singleton.mp hgp
        subst g
        exact le_rfl
      · exact (hcoverAllocated g hg).trans hpoolStrict.le
    have haccXi : AcceptsThree v xi {fXi} {p} {fXi} D := by
      intro S hS g hg
      rcases hS with hS | hS | hS
      · subst S
        exact singleton_safe v (fun j => value v j {fXi})
          (fun j => value_nonnegative v hnonneg j {fXi}) p xi g hg
      · subst S
        exact singleton_safe v (fun j => value v j {fXi})
          (fun j => value_nonnegative v hnonneg j {fXi}) fXi xi g hg
      · subst S
        apply deletion_bound_card_le_two v xi D (value v xi {fXi})
          (value_nonnegative v hnonneg xi {fXi}) hDcard _ g hg
        intro z hz
        simpa only [value_singleton] using hfavoriteXi z (hDallocated hz)
    exact early_dead_three_path_contradiction v hv X hXd hXe hmax p profile
      w xi i hw hxi hi (Or.inr hnotAxi) hnotCw hnotCxi
      {p} {fXi} D hPF hPD hFD hPcore hFcore hDcore hPcard hFcard hDcard
      (accepts_three_of_core_coverage v hnonneg w profile.core {p} {p} {fXi} D
        hcoverP hPcard hFcard hDcard hPcore hFcore hDcore) haccXi
      (accepts_three_of_old_floor v _ _ _ _ _ hPsafe hFsafe hDsafe i hgainD.le)
      hbeforeW (Or.inl hbeforeXi) hgainD

/-- The two crossed pairs cannot both be preferred when an active row
reached from a has an allocated favourite in the dead pair. A c-region
observer is handled by a physical three-path exchange protected at c. -/
theorem early_dead_crosses_not_both_preferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i))
    (hBeta : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i))
    (w : Fin n) (f : Good) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hwActive : CoreActive v X p profile w) (hbeforeW : profile.c < w)
    (hfC : f ∈ X profile.c)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f) :
    ¬ ((∃ i, value v i (X i) < value v i {profile.x, profile.beta}) ∧
      (∃ t, value v t (X t) < value v t {profile.alpha, profile.y})) := by
  rintro ⟨⟨i, hgainI⟩, ⟨t, hgainT⟩⟩
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  obtain ⟨hBt, hnotAt, hnotCt⟩ := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile
    hAlpha t profile.y hyB hgainT
  have hnotBi : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hBi
    have hbound := hBeta i hBi profile.x hxA
    exact (not_le_of_gt hgainI) (by simpa only [Finset.pair_comm profile.beta profile.x] using hbound)
  have hDsub : ({profile.x, profile.beta} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ hxA, Finset.mem_union_right _ hbB⟩
  have hHsub : ({profile.alpha, profile.y} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ haA, Finset.mem_union_right _ hyB⟩
  by_cases hAi : Relation.ReflTransGen (Envy v X) profile.a i
  · exact opposing_disjoint_core_pairs_exclusion v hv X hXd hXe hmax p profile hcSource
      i t hAi hBt hnotAt {profile.x, profile.beta} {profile.alpha, profile.y}
      hDsub hHsub Finset.card_le_two Finset.card_le_two profile.cross_pairs_disjoint
      hgainI hgainT
  · have hCi : Relation.ReflTransGen (Envy v X) profile.c i := by
      rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hiA | hiB | hiC
      · exact (hAi hiA).elim
      · exact (hnotBi hiB).elim
      · exact hiC
    have hnotCw : ¬ Relation.ReflTransGen (Envy v X) profile.c w :=
      fun h => hcDead w h hwActive
    have hABallocated : X profile.a ∪ X profile.b ⊆ profile.allocatedCore := by
      intro g hg
      rw [profile.allocatedCore_eq_pair_union]
      exact Finset.mem_union_left _ hg
    have hCallocated : X profile.c ⊆ profile.allocatedCore := by
      intro g hg
      rw [profile.allocatedCore_eq_pair_union]
      exact Finset.mem_union_right _ hg
    have hAllocatedCore : profile.allocatedCore ⊆ profile.core := by
      rw [profile.core_eq_pool_allocated]
      exact Finset.subset_union_right
    have hDallocated := hDsub.trans hABallocated
    have hHallocated := hHsub.trans hABallocated
    have hDcore := hDallocated.trans hAllocatedCore
    have hHcore := hHallocated.trans hAllocatedCore
    have hdisjointC : ∀ S : Finset Good, S ⊆ X profile.a ∪ X profile.b →
        Disjoint (X profile.c) S := by
      intro S hS
      apply Finset.disjoint_left.mpr
      intro g hgC hgS
      rcases Finset.mem_union.mp (hS hgS) with hgA | hgB
      · exact Finset.disjoint_left.mp (hXd profile.ac) hgA hgC
      · exact Finset.disjoint_left.mp (hXd profile.bc) hgB hgC
    have hCcard : (X profile.c).card ≤ 2 := by
      rw [profile.bundle_c]
      exact Finset.card_le_two
    have hDsafe := profile.core_small_safe v hv hXd hXe hmax
      {profile.x, profile.beta} Finset.card_le_two hDcore
    have hHsafe := profile.core_small_safe v hv hXd hXe hmax
      {profile.alpha, profile.y} Finset.card_le_two hHcore
    have hCsafe := old_bundle_safe v X hXe profile.c
    have hcover := marked_endpoint_bundle_coverage v hnonneg profile.allocatedCore
      w f hfavorite (X profile.c) hfC
    exact early_dead_three_path_contradiction v hv X hXd hXe hmax p profile
      w t i hw hBt hCi (Or.inr hnotAt) hnotCw hnotCt
      (X profile.c) {profile.alpha, profile.y} {profile.x, profile.beta}
      (hdisjointC _ hHsub) (hdisjointC _ hDsub) profile.cross_pairs_disjoint.symm
      profile.pair_c_subset_core hHcore hDcore hCcard Finset.card_le_two Finset.card_le_two
      (accepts_three_of_core_coverage v hnonneg w profile.allocatedCore (X profile.c)
        (X profile.c) {profile.alpha, profile.y} {profile.x, profile.beta}
        hcover hCcard Finset.card_le_two Finset.card_le_two hCallocated hHallocated hDallocated)
      (accepts_three_of_old_floor v _ _ _ _ _ hCsafe hHsafe hDsafe t hgainT.le)
      (accepts_three_of_old_floor v _ _ _ _ _ hCsafe hHsafe hDsafe i hgainI.le)
      hbeforeW (Or.inr hgainT.le) hgainI

theorem ThreePairProfile.forkTriple_safe_of_cross_bounds
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hCross : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i))
    (hResidual : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i)) :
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
    simpa only [profile.bundle_a] using le_of_not_gt (haSource i)
  · exact hCross
  · exact hResidual

theorem dead_opposing_endpoint_facts
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcDead : DeadSource v X p profile profile.c) :
    (¬ Relation.ReflTransGen (Envy v X) profile.c pre.xi) ∧
    (¬ Relation.ReflTransGen (Envy v X) profile.c pre.zeta) ∧
    (∃ g, X pre.xi = {g}) ∧ (∃ g, X pre.zeta = {g}) := by
  have hxiActive : CoreActive v X p profile pre.xi :=
    ⟨profile.x, by simp [ThreePairProfile.allocatedCore], pre.gain_q⟩
  have hzetaActive : CoreActive v X p profile pre.zeta :=
    ⟨profile.y, by simp [ThreePairProfile.allocatedCore], pre.gain_p⟩
  have hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c pre.xi :=
    fun h => hcDead pre.xi h hxiActive
  have hnotCzeta : ¬ Relation.ReflTransGen (Envy v X) profile.c pre.zeta :=
    fun h => hcDead pre.zeta h hzetaActive
  have hxiNeB := opposing_pool_xi_ne_b v hv X hXd hXe hmax p profile pre
  have hzetaNeA := opposing_pool_xi_ne_b v hv X hXd hXe hmax p profile.swapAB pre.swapAB
  refine ⟨hnotCxi, hnotCzeta, ?_, ?_⟩
  · refine profile.singletons pre.xi ?_ hxiNeB ?_
    · intro h
      exact pre.not_a_xi (h.symm ▸ Relation.ReflTransGen.refl)
    · intro h
      exact hnotCxi (h.symm ▸ Relation.ReflTransGen.refl)
  · refine profile.singletons pre.zeta hzetaNeA ?_ ?_
    · intro h
      exact pre.not_b_zeta (h.symm ▸ Relation.ReflTransGen.refl)
    · intro h
      exact hnotCzeta (h.symm ▸ Relation.ReflTransGen.refl)

/-- The first half of Appendix C: a reached active favourite cannot lie
in the early dead pair. The two final alternatives invoke the full fork
and asymmetric completion theorems, after deriving their regional bounds. -/
theorem early_dead_active_favourite_not_c_from_a
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (hbefore : ∀ w, CoreActive v X p profile w → profile.c < w)
    (hbestXiA : ∀ g ∈ X profile.a, v pre.xi g ≤ v pre.xi profile.x)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (w : Fin n) (f : Good) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hwActive : CoreActive v X p profile w)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f) :
    f ∉ X profile.c := by
  intro hfC
  have hxiActive : CoreActive v X p profile pre.xi :=
    ⟨profile.x, by simp [ThreePairProfile.allocatedCore], pre.gain_q⟩
  have hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i) := by
    intro i hi z hzB
    rcases hi with hiA | hiC
    · exact opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre i hiA z hzB
    · have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
      have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
      have hxz := goods_ne_of_distinct_bundles X hXd profile.ab hxA hzB
      refine early_dead_c_favourite_residual_bound v hv X hXd hXe hmax p profile hcDead
        w pre.xi f hw pre.reach_b_xi hfC hfavorite hwActive pre.gain_q hbestXiA
        (hbefore w hwActive) (hbefore pre.xi hxiActive) i hiC {profile.alpha, z} ?_
        Finset.card_le_two ?_
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_union_left _ haA, Finset.mem_union_right _ hzB⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
          And.intro profile.pair_a_ne hxz
  have hBeta := opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre
  have hResidual := cross_bounds_alpha_beta v hv X hXd hXe hmax p profile hAlpha hBeta
  have hNotBoth := early_dead_crosses_not_both_preferred v hv X hXd hXe hmax p profile
    hcSource hcDead hAlpha hBeta w f hw hwActive (hbefore w hwActive) hfC hfavorite
  obtain ⟨hnotCxi, hnotCzeta, hxiSingleton, hzetaSingleton⟩ :=
    dead_opposing_endpoint_facts v hv X hXd hXe hmax p profile pre hcDead
  by_cases hD : ∃ i, value v i (X i) < value v i {profile.x, profile.beta}
  · have hHsafe : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i) := by
      intro i
      apply le_of_not_gt
      intro hgain
      exact hNotBoth ⟨hD, ⟨i, hgain⟩⟩
    have hSafeSwapped := profile.swapAB.forkTriple_safe_of_cross_bounds v X hXd p
      pre.source_b (fun i => by
        change value v i {profile.y, profile.alpha} ≤ value v i (X i)
        simpa only [Finset.pair_comm] using hHsafe i)
      (fun i => by
        change value v i {profile.beta, profile.alpha} ≤ value v i (X i)
        simpa only [Finset.pair_comm] using hResidual i)
    have hsafeT' : DeletionSafe v (fun i => value v i (X i))
        (insert profile.alpha (X profile.b)) := by
      simpa only [ThreePairProfile.forkTriple, ThreePairProfile.swapAB,
        Finset.union_singleton] using hSafeSwapped
    let cfg : AsymmetricMenuConfiguration v X p profile := {
      xi := pre.xi
      zeta := pre.zeta
      source_a := pre.source_a
      source_b := pre.source_b
      source_c := hcSource
      xi_singleton := hxiSingleton
      zeta_singleton := hzetaSingleton
      reach_b_xi := pre.reach_b_xi
      reach_a_zeta := pre.reach_a_zeta
      not_a_xi := pre.not_a_xi
      not_c_xi := hnotCxi
      not_b_zeta := pre.not_b_zeta
      not_c_zeta := hnotCzeta
      gain_q := pre.gain_q
      gain_p := pre.gain_p
      alpha_regional := hAlpha
      beta_regional := hBeta
      safe_triple := hsafeT' }
    exact hnone (asymmetric_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg)
  · have hDsafe : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i) :=
      fun i => le_of_not_gt (fun h => hD ⟨i, h⟩)
    have hsafeT := profile.forkTriple_safe_of_cross_bounds v X hXd p
      pre.source_a hDsafe hResidual
    let cfg : ForkConfiguration v X p profile := {
      xi := pre.xi
      zeta := pre.zeta
      source_a := pre.source_a
      source_b := pre.source_b
      xi_singleton := hxiSingleton
      zeta_singleton := hzetaSingleton
      reach_b_xi := pre.reach_b_xi
      reach_a_zeta := pre.reach_a_zeta
      not_a_xi := pre.not_a_xi
      not_c_xi := hnotCxi
      not_b_zeta := pre.not_b_zeta
      not_c_zeta := hnotCzeta
      gain_q := pre.gain_q
      gain_p := pre.gain_p
      safe_triple := hsafeT
      cross_observer := by
        rintro ⟨t, ht⟩
        obtain ⟨hBt, hnotAt, _⟩ := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile
          hAlpha t profile.y (by simp [profile.bundle_b]) ht
        exact ⟨t, hBt, hnotAt, ht⟩ }
    exact hnone (fork_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg)

/-- Relabelling the two live source pairs covers every active row, so
the allocated favourite of any active row avoids the early dead pair. -/
theorem early_dead_active_favourite_not_c
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (hbefore : ∀ w, CoreActive v X p profile w → profile.c < w)
    (hbestXiA : ∀ g ∈ X profile.a, v pre.xi g ≤ v pre.xi profile.x)
    (hbestZetaB : ∀ g ∈ X profile.b, v pre.zeta g ≤ v pre.zeta profile.y)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (w : Fin n) (f : Good) (hwActive : CoreActive v X p profile w)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f) :
    f ∉ X profile.c := by
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile w with hwA | hwB | hwC
  · exact early_dead_active_favourite_not_c_from_a v hv hgeneric X hXd hXe hmax p profile
      pre hcSource hcDead hbefore hbestXiA hnone w f hwA hwActive hfavorite
  · have hdead' : DeadSource v X p profile.swapAB profile.c := by
      simpa only [DeadSource, CoreActive, profile.allocatedCore_swapAB] using hcDead
    have hbefore' : ∀ z, CoreActive v X p profile.swapAB z → profile.c < z := by
      simpa only [CoreActive, profile.allocatedCore_swapAB] using hbefore
    have hactive' : CoreActive v X p profile.swapAB w := by
      simpa only [CoreActive, profile.allocatedCore_swapAB] using hwActive
    have hfavorite' : ∀ g ∈ profile.swapAB.allocatedCore, v w g ≤ v w f := by
      simpa only [profile.allocatedCore_swapAB] using hfavorite
    exact early_dead_active_favourite_not_c_from_a v hv hgeneric X hXd hXe hmax p
      profile.swapAB pre.swapAB hcSource hdead' hbefore' hbestZetaB hnone
      w f hwB hactive' hfavorite'
  · exact (hcDead w hwC hwActive).elim

/-- Once active favourites avoid C, a b-reached active row values the
free good above its whole favourite-containing A pair. The earlier anchor
protects the only possible loss in the actual two-path assignment. -/
theorem early_dead_pool_dominance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hgainQ : value v q (X q) < value v q {p, profile.y})
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hNoC : ∀ w f, CoreActive v X p profile w →
      (∀ g ∈ profile.allocatedCore, v w g ≤ v w f) → f ∉ X profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hwActive : CoreActive v X p profile w) :
    q < w ∧ value v w (X profile.a) < v w p ∧
      ∀ g ∈ profile.allocatedCore, v w g < v w p := by
  have hnonneg := positive_nonnegative v hv
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b
      (by simp) ⟨q, profile.y, hreturn, by simp [profile.bundle_b], hgainQ⟩
  have hbefore : q < w := lt_of_le_of_ne (hearliest w hwActive) (by
    intro heq
    exact hnotBq (heq.symm ▸ hw))
  obtain ⟨f, hfAllocated, hfavorite, hgainF⟩ := coreActive_exists_favorite v X p profile w hwActive
  have hfNotC := hNoC w f hwActive hfavorite
  have hfNotB : f ∉ X profile.b := by
    intro hfB
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b
      (by simp) ⟨w, f, hw, hfB, hgainF⟩
  have hfA : f ∈ X profile.a := by
    rw [profile.allocatedCore_eq_pair_union] at hfAllocated
    have hfAB := (Finset.mem_union.mp hfAllocated).resolve_right hfNotC
    exact (Finset.mem_union.mp hfAB).resolve_right hfNotB
  have hQcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    simp [ThreePairProfile.core]
  have hQA : Disjoint ({p, profile.y} : Finset Good) (X profile.a) := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgy
    · subst g
      exact profile.free profile.a hgA
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ab) hgA (by simp [profile.bundle_b])
  have hQC := (profile.fork_disjoint hXd).2.2
  have hAcard : (X profile.a).card ≤ 2 := by
    rw [profile.bundle_a]
    exact Finset.card_le_two
  have hpairPool : value v w (X profile.a) < v w p := by
    by_contra hbad
    have hcover := allocated_favourite_bundle_covers_core v hnonneg X p profile
      w f (X profile.a) hfA hfavorite (le_of_not_gt hbad)
    exact active_two_path_exceptional_row_contradiction v hv X hXd hXe hmax p profile
      hcSource q w hq hw hnotBq hbefore {p, profile.y} (X profile.a)
      hQA hQC (hXd profile.ac) hQcore profile.pair_a_subset_core Finset.card_le_two hAcard
      hgainQ hcover
  refine ⟨hbefore, hpairPool, ?_⟩
  have hfPair : v w f < value v w (X profile.a) := by
    rw [profile.bundle_a] at hfA ⊢
    exact member_lt_positive_pair v hv w profile.x profile.alpha f profile.pair_a_ne hfA
  intro g hg
  exact (hfavorite g hg).trans_lt (hfPair.trans hpairPool)

theorem accepts_three_of_small_tails
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (i : Agent) (own A B C tails : Finset Good)
    (hshape : ∀ j : Fin 3, (∃ g, (![A, B, C] j) = {g}) ∨
      (![A, B, C] j).card ≤ 2 ∧ (![A, B, C] j) ⊆ tails)
    (hcover : ∀ g ∈ tails, v i g ≤ value v i own) :
    AcceptsThree v i own A B C := by
  have hacc := accepts_indexed_of_small_tails v hv ![A, B, C] tails hshape i own hcover
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact hacc 0 g hg
  · subst S
    exact hacc 1 g hg
  · subst S
    exact hacc 2 g hg

/-- Direct assignment to an early dead-region guard restores all residual
pair bounds in A+beta. A singleton guard's old good is actually released;
when the guard is c itself, its old pair is released instead. -/
theorem early_dead_direct_guard_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (hpriority : ∀ i, Relation.ReflTransGen (Envy v X) profile.c i →
      ∀ w, CoreActive v X p profile w → i < w)
    (q w : Fin n)
    (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hgainQ : value v q (X q) < value v q {p, profile.y})
    (hwActive : CoreActive v X p profile w)
    (hfavoriteQ : ∀ g ∈ profile.allocatedCore, v q g ≤ v q profile.y)
    (hpoolW : ∀ g ∈ profile.allocatedCore, v w g ≤ v w p)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (D : Finset Good) (hDsub : D ⊆ X profile.a ∪ {profile.beta})
    (hDcard : D.card ≤ 2) : value v i D ≤ value v i (X i) := by
  classical
  apply le_of_not_gt
  intro hgainD
  have hnonneg := positive_nonnegative v hv
  have hyAllocated : profile.y ∈ profile.allocatedCore := by
    simp [ThreePairProfile.allocatedCore]
  have hqActive : CoreActive v X p profile q := ⟨profile.y, hyAllocated, hgainQ⟩
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b
      (by simp) ⟨q, profile.y, hreturn, by simp [profile.bundle_b], hgainQ⟩
  have hnotCq : ¬ Relation.ReflTransGen (Envy v X) profile.c q :=
    fun h => hcDead q h hqActive
  have hnotCw : ¬ Relation.ReflTransGen (Envy v X) profile.c w :=
    fun h => hcDead w h hwActive
  have hbeforeQ := hpriority i hi q hqActive
  have hbeforeW := hpriority i hi w hwActive
  have hDallocated : D ⊆ profile.allocatedCore := by
    intro g hg
    rw [profile.allocatedCore_eq_pair_union]
    refine Finset.mem_union_left _ ?_
    rcases Finset.mem_union.mp (hDsub hg) with hgA | hgB
    · exact Finset.mem_union_left _ hgA
    · have hgb := Finset.mem_singleton.mp hgB
      subst g
      exact Finset.mem_union_right _ (by simp [profile.bundle_b])
  have hAllocatedCore : profile.allocatedCore ⊆ profile.core := by
    rw [profile.core_eq_pool_allocated]
    exact Finset.subset_union_right
  have hDcore := hDallocated.trans hAllocatedCore
  have hyNotD : profile.y ∉ D := by
    intro hyD
    rcases Finset.mem_union.mp (hDsub hyD) with hyA | hyBeta
    · exact Finset.disjoint_left.mp (hXd profile.ab) hyA (by simp [profile.bundle_b])
    · exact profile.pair_b_ne (Finset.mem_singleton.mp hyBeta)
  have hpNotD : p ∉ D := fun hpD => profile.pool_ne_allocatedCore p (hDallocated hpD) rfl
  have hDC : Disjoint D (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgD hgC
    rcases Finset.mem_union.mp (hDsub hgD) with hgA | hgBeta
    · exact Finset.disjoint_left.mp (hXd profile.ac) hgA hgC
    · have hgb := Finset.mem_singleton.mp hgBeta
      subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hgC
  have hyCore := hAllocatedCore hyAllocated
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hYcore : ({profile.y} : Finset Good) ⊆ profile.core := Finset.singleton_subset_iff.mpr hyCore
  have hPcore : ({p} : Finset Good) ⊆ profile.core := Finset.singleton_subset_iff.mpr hpCore
  have hYcard : ({profile.y} : Finset Good).card ≤ 2 := by simp
  have hPcard : ({p} : Finset Good).card ≤ 2 := by simp
  have hYsafe := profile.core_small_safe v hv hXd hXe hmax {profile.y} hYcard hYcore
  have hPsafe := profile.core_small_safe v hv hXd hXe hmax {p} hPcard hPcore
  have hDsafe := profile.core_small_safe v hv hXd hXe hmax D hDcard hDcore
  have hYP : Disjoint ({profile.y} : Finset Good) {p} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using
      (profile.pool_ne_allocatedCore profile.y hyAllocated).symm
  have hYD : Disjoint ({profile.y} : Finset Good) D := by
    simpa only [Finset.disjoint_singleton_left] using hyNotD
  have hPD : Disjoint ({p} : Finset Good) D := by
    simpa only [Finset.disjoint_singleton_left] using hpNotD
  have hcoverQ : ∀ g ∈ profile.allocatedCore, v q g ≤ value v q {profile.y} := by
    simpa only [value_singleton] using hfavoriteQ
  have hcoverW : ∀ g ∈ profile.allocatedCore, v w g ≤ value v w {p} := by
    simpa only [value_singleton] using hpoolW
  by_cases hic : i = profile.c
  · subst i
    have hshape : ∀ j : Fin 3, (∃ g, (![({profile.y} : Finset Good), {p}, D] j) = {g}) ∨
        (![({profile.y} : Finset Good), {p}, D] j).card ≤ 2 ∧
        (![({profile.y} : Finset Good), {p}, D] j) ⊆ profile.allocatedCore := by
      intro j
      fin_cases j
      · exact Or.inl ⟨profile.y, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨hDcard, hDallocated⟩
    exact early_dead_three_path_contradiction v hv X hXd hXe hmax p profile
      q w profile.c hq hw Relation.ReflTransGen.refl (Or.inl hnotBq) hnotCq hnotCw
      {profile.y} {p} D hYP hYD hPD hYcore hPcore hDcore hYcard hPcard hDcard
      (accepts_three_of_small_tails v hnonneg q {profile.y} {profile.y} {p} D
        profile.allocatedCore hshape hcoverQ)
      (accepts_three_of_small_tails v hnonneg w {p} {profile.y} {p} D
        profile.allocatedCore hshape hcoverW)
      (accepts_three_of_old_floor v _ _ _ _ _ hYsafe hPsafe hDsafe profile.c hgainD.le)
      hbeforeQ (Or.inl hbeforeW) hgainD
  · have hia : i ≠ profile.a := by
      intro hia
      have hca := source_reachable_eq profile.a haSource (by simpa only [hia] using hi)
      exact profile.ac hca.symm
    have hib : i ≠ profile.b := by
      intro hib
      have hcb := source_reachable_eq profile.b hbSource (by simpa only [hib] using hi)
      exact profile.bc hcb.symm
    obtain ⟨rho, hsingleton⟩ := profile.singletons i hia hib hic
    obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hq
    obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) hw
    have hpaths : ∀ j, j ∈ left → j ∈ right → False :=
      fun j hjL hjR => simple_paths_disjoint_of_unreachable pb pa hnotBq j hjR hjL
    have hiLeft : i ∉ left := by
      intro hiL
      obtain ⟨suffix, psuffix⟩ := pa.suffix i hiL
      exact hnotCq (hi.trans psuffix.reachable)
    have hiRight : i ∉ right := by
      intro hiR
      obtain ⟨suffix, psuffix⟩ := pb.suffix i hiR
      exact hnotCw (hi.trans psuffix.reachable)
    have hCcard : (X profile.c).card ≤ 2 := by
      rw [profile.bundle_c]
      exact Finset.card_le_two
    let blocks : Fin 4 → Finset Good := ![{profile.y}, {p}, D, X profile.c]
    have hblockCore : ∀ j, blocks j ⊆ profile.core := by
      intro j
      fin_cases j
      · exact hYcore
      · exact hPcore
      · exact hDcore
      · exact profile.pair_c_subset_core
    have hblockCard : ∀ j, (blocks j).card ≤ 2 := by
      intro j
      fin_cases j
      · exact hYcard
      · exact hPcard
      · exact hDcard
      · exact hCcard
    have hsafe : ∀ j, DeletionSafe v (fun k => value v k (X k)) (blocks j) :=
      fun j => profile.core_small_safe v hv hXd hXe hmax (blocks j) (hblockCard j) (hblockCore j)
    have hdisjoint : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k) := by
      apply four_blocks_pairwise
      · exact hYP
      · exact hYD
      · apply Finset.disjoint_singleton_left.mpr
        intro hyC
        exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hyC
      · exact hPD
      · simpa only [Finset.disjoint_singleton_left] using profile.free profile.c
      · exact hDC
    have hshape : ∀ j, (∃ g, blocks j = {g}) ∨
        (blocks j).card ≤ 2 ∧ blocks j ⊆ profile.allocatedCore := by
      intro j
      fin_cases j
      · exact Or.inl ⟨profile.y, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨hDcard, hDallocated⟩
      · refine Or.inr ⟨hCcard, ?_⟩
        intro g hg
        rw [profile.allocatedCore_eq_pair_union]
        exact Finset.mem_union_right _ hg
    have haccept : ∀ j, AcceptsIndexed v (![q, w, i, profile.c] j) (blocks j) blocks := by
      intro j
      fin_cases j
      · exact accepts_indexed_of_small_tails v hnonneg blocks profile.allocatedCore hshape
          q {profile.y} hcoverQ
      · exact accepts_indexed_of_small_tails v hnonneg blocks profile.allocatedCore hshape
          w {p} hcoverW
      · exact accepts_indexed_of_old_floor v _ blocks hsafe i D hgainD.le
      · exact accepts_indexed_of_old_floor v _ blocks hsafe profile.c (X profile.c) le_rfl
    obtain ⟨Y, hYd, hYe, hYq, hYw, hYi, hYc, hfloor⟩ :=
      two_paths_direct_singleton_menu v hnonneg X hXd p profile hcSource q w i rho hsingleton
        left right pa pb hpaths hiLeft hiRight {profile.y} {p} D (X profile.c)
        (fun j => (hblockCore j).trans Finset.subset_union_left) hdisjoint hsafe haccept
    have hearly : ∀ j, j < i → value v j (X j) ≤ value v j (Y j) := by
      intro j hji
      by_cases hjc : j = profile.c
      · subst j
        rw [hYc]
      · exact hfloor j (ne_of_lt (hji.trans hbeforeQ)) (ne_of_lt (hji.trans hbeforeW))
          (ne_of_lt hji) hjc
    have hstrict : value v i (X i) < value v i (Y i) := by
      simpa only [hYi] using hgainD
    exact hmax Y hYd hYe (lex_improves_of_gain_before_losses i hearly hstrict)

/-- If the fork triple is safe, its two actual complete-allocation exits
force an allocated favourite in C at the opposing active endpoint. -/
theorem safe_fork_contradicts_no_active_c_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hNoC : ∀ w f, CoreActive v X p profile w →
      (∀ g ∈ profile.allocatedCore, v w g ≤ v w f) → f ∉ X profile.c)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple) : False := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hnoT, hnoP, _⟩ := first_two_fork_exits_without_third_source v hv X hXd hXe hmax
    p profile hnone pre.xi pre.zeta pre.reach_a_zeta pre.reach_b_xi pre.not_a_xi
    pre.gain_p hTsafe
  have hxiActive : CoreActive v X p profile pre.xi :=
    ⟨profile.x, by simp [ThreePairProfile.allocatedCore], pre.gain_q⟩
  have finish (d e : Good) (hde : d ≠ e) (hC : X profile.c = {d, e})
      (hfavorite : v pre.xi e < v pre.xi d) : False := by
    have hrejectT : ¬ AcceptsThree v pre.xi profile.forkTriple
        profile.forkTriple {p, profile.y} {d, e} := by
      simpa only [hC] using hnoT
    have hrejectP : ¬ AcceptsThree v pre.xi {p, profile.y}
        profile.forkTriple {p, profile.y} {d, e} := by
      simpa only [hC] using hnoP
    obtain ⟨hT, hP, he⟩ := unique_pair_acceptance_dominance v hnonneg pre.xi
      profile.forkTriple {p, profile.y} d e hde hfavorite hrejectT hrejectP
    have hpart : profile.forkTriple ∪ {p, profile.y} ∪ {d, e} = profile.core := by
      simpa only [hC] using profile.fork_partition
    have hcover := dominant_menu_item_bounds_inventory v hnonneg pre.xi
      profile.forkTriple {p, profile.y} profile.core d e hpart hT.le hP.le he.le
    have hfavoriteAllocated : ∀ g ∈ profile.allocatedCore, v pre.xi g ≤ v pre.xi d := by
      intro g hg
      apply hcover g
      rw [profile.core_eq_pool_allocated]
      exact Finset.mem_union_right _ hg
    exact hNoC pre.xi d hxiActive hfavoriteAllocated (by simp [hC])
  rcases lt_or_gt_of_ne (generic_individual_values_ne v hgeneric pre.xi
      profile.d profile.e profile.pair_c_ne) with hde | hed
  · exact finish profile.e profile.d profile.pair_c_ne.symm
      (by simpa only [Finset.pair_comm profile.d profile.e] using profile.bundle_c) hde
  · exact finish profile.d profile.e profile.pair_c_ne profile.bundle_c hed

/-- After the direct early guard restores beta safety in the dead
region, the last crossed-pair dichotomy is an actual protected three-path
exchange. The free singleton at xi covers all allocated pair tails. -/
theorem early_dead_last_crosses_not_both_preferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (hBeta : ∀ i, (Relation.ReflTransGen (Envy v X) profile.b i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i))
    (hbeforeXi : profile.c < pre.xi)
    (hpoolXi : ∀ g ∈ profile.allocatedCore, v pre.xi g ≤ v pre.xi p) :
    ¬ ((∃ h, value v h (X h) < value v h {profile.x, profile.beta}) ∧
      (∃ i, value v i (X i) < value v i {profile.alpha, profile.y})) := by
  rintro ⟨⟨h, hgainH⟩, ⟨i, hgainI⟩⟩
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hgainH' : value v h (X h) < value v h {profile.beta, profile.x} := by
    simpa only [Finset.pair_comm profile.x profile.beta] using hgainH
  obtain ⟨hAh, hnotBh, hnotCh⟩ := beta_cross_exclusive_a v hv X hXd hXe hmax p profile
    hBeta h profile.x hxA hgainH'
  have hnotAi : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
    intro hiA
    exact (not_le_of_gt hgainI) (opposing_pool_alpha_region_bound v hv X hXd hXe hmax
      p profile pre i hiA profile.y hyB)
  have hDsub : ({profile.x, profile.beta} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ hxA, Finset.mem_union_right _ hbB⟩
  have hHsub : ({profile.alpha, profile.y} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ haA, Finset.mem_union_right _ hyB⟩
  by_cases hiB : Relation.ReflTransGen (Envy v X) profile.b i
  · exact opposing_disjoint_core_pairs_exclusion v hv X hXd hXe hmax p profile hcSource
      h i hAh hiB hnotAi {profile.x, profile.beta} {profile.alpha, profile.y}
      hDsub hHsub Finset.card_le_two Finset.card_le_two profile.cross_pairs_disjoint hgainH hgainI
  · have hiC : Relation.ReflTransGen (Envy v X) profile.c i := by
      rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hA | hB | hC
      · exact (hnotAi hA).elim
      · exact (hiB hB).elim
      · exact hC
    have hxiActive : CoreActive v X p profile pre.xi :=
      ⟨profile.x, by simp [ThreePairProfile.allocatedCore], pre.gain_q⟩
    have hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c pre.xi :=
      fun h => hcDead pre.xi h hxiActive
    have hABallocated : X profile.a ∪ X profile.b ⊆ profile.allocatedCore := by
      rw [profile.allocatedCore_eq_pair_union]
      exact Finset.subset_union_left
    have hDallocated := hDsub.trans hABallocated
    have hHallocated := hHsub.trans hABallocated
    have hAllocatedCore : profile.allocatedCore ⊆ profile.core := by
      rw [profile.core_eq_pool_allocated]
      exact Finset.subset_union_right
    have hDcore := hDallocated.trans hAllocatedCore
    have hHcore := hHallocated.trans hAllocatedCore
    have hPcore : ({p} : Finset Good) ⊆ profile.core := by
      simp [ThreePairProfile.core]
    have hPcard : ({p} : Finset Good).card ≤ 2 := by simp
    have hPD : Disjoint ({p} : Finset Good) {profile.x, profile.beta} := by
      apply Finset.disjoint_singleton_left.mpr
      intro hp
      exact profile.pool_ne_allocatedCore p (hDallocated hp) rfl
    have hPH : Disjoint ({p} : Finset Good) {profile.alpha, profile.y} := by
      apply Finset.disjoint_singleton_left.mpr
      intro hp
      exact profile.pool_ne_allocatedCore p (hHallocated hp) rfl
    have hPsafe := profile.core_small_safe v hv hXd hXe hmax {p} hPcard hPcore
    have hDsafe := profile.core_small_safe v hv hXd hXe hmax
      {profile.x, profile.beta} Finset.card_le_two hDcore
    have hHsafe := profile.core_small_safe v hv hXd hXe hmax
      {profile.alpha, profile.y} Finset.card_le_two hHcore
    have hshape : ∀ j : Fin 3,
        (∃ g, (![({p} : Finset Good), {profile.x, profile.beta}, {profile.alpha, profile.y}] j) = {g}) ∨
        (![({p} : Finset Good), {profile.x, profile.beta}, {profile.alpha, profile.y}] j).card ≤ 2 ∧
        (![({p} : Finset Good), {profile.x, profile.beta}, {profile.alpha, profile.y}] j) ⊆
          profile.allocatedCore := by
      intro j
      fin_cases j
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨Finset.card_le_two, hDallocated⟩
      · exact Or.inr ⟨Finset.card_le_two, hHallocated⟩
    have hK := profile.core_swapAB_eq
    exact early_dead_three_path_contradiction v hv X hXd hXe hmax p profile.swapAB
      pre.xi h i pre.reach_b_xi hAh hiC (Or.inr hnotBh) hnotCxi hnotCh
      {p} {profile.x, profile.beta} {profile.alpha, profile.y}
      hPD hPH profile.cross_pairs_disjoint
      (hPcore.trans hK.symm.le) (hDcore.trans hK.symm.le) (hHcore.trans hK.symm.le)
      hPcard Finset.card_le_two Finset.card_le_two
      (accepts_three_of_small_tails v hnonneg pre.xi {p} {p} {profile.x, profile.beta}
        {profile.alpha, profile.y} profile.allocatedCore hshape
        (by simpa only [value_singleton] using hpoolXi))
      (accepts_three_of_old_floor v _ _ _ _ _ hPsafe hDsafe hHsafe h hgainH.le)
      (accepts_three_of_old_floor v _ _ _ _ _ hPsafe hDsafe hHsafe i hgainI.le)
      hbeforeXi (Or.inr hgainH.le) hgainI

/-- The final early-dead contradiction with the earliest active row named
as the a-origin endpoint and its allocated favourite named y. -/
theorem early_dead_named_anchor_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (hearliest : ∀ w, CoreActive v X p profile w → pre.zeta ≤ w)
    (hpriority : ∀ i, Relation.ReflTransGen (Envy v X) profile.c i →
      ∀ w, CoreActive v X p profile w → i < w)
    (hfavoriteQ : ∀ g ∈ profile.allocatedCore, v pre.zeta g ≤ v pre.zeta profile.y)
    (hNoC : ∀ w f, CoreActive v X p profile w →
      (∀ g ∈ profile.allocatedCore, v w g ≤ v w f) → f ∉ X profile.c)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    False := by
  have hxiActive : CoreActive v X p profile pre.xi :=
    ⟨profile.x, by simp [ThreePairProfile.allocatedCore], pre.gain_q⟩
  have hbeforeXi := hpriority profile.c Relation.ReflTransGen.refl pre.xi hxiActive
  obtain ⟨_, _, hpoolXi⟩ := early_dead_pool_dominance v hv X hXd hXe hmax p profile
    hcSource pre.zeta pre.reach_a_zeta pre.gain_p hearliest hNoC
    pre.xi pre.reach_b_xi hxiActive
  have hBeta : ∀ i, (Relation.ReflTransGen (Envy v X) profile.b i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i) := by
    intro i hi z hzA
    rcases hi with hiB | hiC
    · exact opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre i hiB z hzA
    · apply early_dead_direct_guard_bound v hv X hXd hXe hmax p profile
        pre.source_a pre.source_b hcSource hcDead hpriority pre.zeta pre.xi
        pre.reach_a_zeta pre.reach_b_xi pre.gain_p hxiActive hfavoriteQ
        (fun g hg => (hpoolXi g hg).le) i hiC {profile.beta, z} _ Finset.card_le_two
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_union_right _ (by simp), Finset.mem_union_left _ hzA⟩
  have hAlpha := opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre
  have hResidualSwapped := cross_bounds_alpha_beta v hv X hXd hXe hmax p profile.swapAB
    hBeta hAlpha
  have hResidual : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i) := by
    intro i
    have hi := hResidualSwapped i
    change value v i {profile.beta, profile.alpha} ≤ value v i (X i) at hi
    simpa only [Finset.pair_comm] using hi
  have hnotBoth := early_dead_last_crosses_not_both_preferred v hv X hXd hXe hmax p
    profile pre hcSource hcDead hBeta hbeforeXi (fun g hg => (hpoolXi g hg).le)
  by_cases hD : ∃ i, value v i (X i) < value v i {profile.x, profile.beta}
  · have hHsafe : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i) := by
      intro i
      apply le_of_not_gt
      intro hgain
      exact hnotBoth ⟨hD, ⟨i, hgain⟩⟩
    have hTsafe := profile.swapAB.forkTriple_safe_of_cross_bounds v X hXd p
      pre.source_b (fun i => by
        change value v i {profile.y, profile.alpha} ≤ value v i (X i)
        simpa only [Finset.pair_comm] using hHsafe i)
      hResidualSwapped
    have hNoC' : ∀ w f, CoreActive v X p profile.swapAB w →
        (∀ g ∈ profile.swapAB.allocatedCore, v w g ≤ v w f) → f ∉ X profile.c := by
      simpa only [CoreActive, profile.allocatedCore_swapAB] using hNoC
    exact safe_fork_contradicts_no_active_c_favourite v hv hgeneric X hXd hXe hmax p
      profile.swapAB pre.swapAB hnone hNoC' hTsafe
  · have hDsafe : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i) :=
      fun i => le_of_not_gt (fun h => hD ⟨i, h⟩)
    have hTsafe := profile.forkTriple_safe_of_cross_bounds v X hXd p
      pre.source_a hDsafe hResidual
    exact safe_fork_contradicts_no_active_c_favourite v hv hgeneric X hXd hXe hmax p
      profile pre hnone hNoC hTsafe

/-- Choose a preferred target which is also best within its actual old
source pair. The pair with the free good remains strictly preferred. -/
theorem source_edge_best_target
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (hp : Free X p) (r s : Fin n) (hedge : SourceEdge v X p r s) :
    ∃ (w : Fin n) (g : Good), Relation.ReflTransGen (Envy v X) r w ∧
      g ∈ X s ∧ (∀ h ∈ X s, v w h ≤ v w g) ∧
      value v w (X w) < value v w {p, g} := by
  obtain ⟨w, h, hrw, hh, hgain⟩ := hedge
  obtain ⟨g, hg, hbest⟩ := Finset.exists_max_image (X s) (v w) ⟨h, hh⟩
  have hph : p ≠ h := by
    intro heq
    exact hp s (heq.symm ▸ hh)
  have hpg : p ≠ g := by
    intro heq
    exact hp s (heq.symm ▸ hg)
  refine ⟨w, g, hrw, hg, hbest, ?_⟩
  have hcomparison : value v w {p, h} ≤ value v w {p, g} := by
    simpa [value, hph, hpg] using add_le_add_left (hbest h hh) (v w p)
  exact hgain.trans_le hcomparison

theorem dead_third_source_opposing_edges
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcDead : DeadSource v X p profile profile.c) :
    SourceEdge v X p profile.b profile.a ∧ SourceEdge v X p profile.a profile.b := by
  have hdeadEdges := (deadSource_iff_no_outgoing v X p profile profile.c).mp hcDead
  constructor
  · obtain ⟨r, hr, hra, _, hedge⟩ := profile_sourceEdge_incoming v hv X hXd hXe hmax p
      profile profile.a (by simp) haSource
    rcases (profile.mem_pairOwners r).mp hr with hRa | hRb | hRc
    · exact (hra hRa).elim
    · simpa only [hRb] using hedge
    · exact (hdeadEdges profile.a (by simp) (by simpa only [hRc] using hedge)).elim
  · obtain ⟨r, hr, hrb, _, hedge⟩ := profile_sourceEdge_incoming v hv X hXd hXe hmax p
      profile profile.b (by simp) hbSource
    rcases (profile.mem_pairOwners r).mp hr with hRa | hRb | hRc
    · simpa only [hRa] using hedge
    · exact (hrb hRb).elim
    · exact (hdeadEdges profile.b (by simp) (by simpa only [hRc] using hedge)).elim

/-- Actual incoming edges produce named opposing preferred pool pairs,
with the selected target best within each physical pair. -/
theorem exists_named_dead_opposing_pairs
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcDead : DeadSource v X p profile profile.c) :
    ∃ q : ThreePairProfile X p,
      q.a = profile.a ∧ q.b = profile.b ∧ q.c = profile.c ∧
      q.allocatedCore = profile.allocatedCore ∧
      ∃ pre : OpposingPoolPairs v X p q,
        (∀ g ∈ X q.a, v pre.xi g ≤ v pre.xi q.x) ∧
        (∀ g ∈ X q.b, v pre.zeta g ≤ v pre.zeta q.y) := by
  obtain ⟨hBA, hAB⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p profile
    haSource hbSource hcDead
  obtain ⟨xi, x, hBxi, hxA, hbestXi, hgainXi⟩ :=
    source_edge_best_target v X p profile.free profile.b profile.a hBA
  obtain ⟨zeta, y, hAzeta, hyB, hbestZeta, hgainZeta⟩ :=
    source_edge_best_target v X p profile.free profile.a profile.b hAB
  obtain ⟨q, hqa, hqb, hqc, hqx, hqy, hcore, _⟩ :=
    profile.exists_named_first_two_goods x y hxA hyB
  have ha' : ∀ i, ¬ Envy v X i q.a := by simpa only [hqa] using haSource
  have hb' : ∀ i, ¬ Envy v X i q.b := by simpa only [hqb] using hbSource
  have hnotAxi : ¬ Relation.ReflTransGen (Envy v X) q.a xi := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a
      (by simp) ⟨xi, x, by simpa only [hqa] using hreturn, hxA, hgainXi⟩
  have hnotBzeta : ¬ Relation.ReflTransGen (Envy v X) q.b zeta := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b
      (by simp) ⟨zeta, y, by simpa only [hqb] using hreturn, hyB, hgainZeta⟩
  let pre : OpposingPoolPairs v X p q := {
    xi := xi
    zeta := zeta
    source_a := ha'
    source_b := hb'
    reach_b_xi := by simpa only [hqb] using hBxi
    reach_a_zeta := by simpa only [hqa] using hAzeta
    not_a_xi := hnotAxi
    not_b_zeta := hnotBzeta
    gain_q := by simpa only [hqx] using hgainXi
    gain_p := by simpa only [hqy] using hgainZeta }
  refine ⟨q, hqa, hqb, hqc, hcore, pre, ?_, ?_⟩
  · simpa only [hqa, hqx] using hbestXi
  · simpa only [hqb, hqy] using hbestZeta

/-- Naming the earliest active row's allocated favourite as y supplies
the final named-anchor contradiction. All relabelling preserves the
physical allocation and the allocated core. -/
theorem early_dead_close_with_favourite_in_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (q : Fin n) (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hpriority : ∀ i, Relation.ReflTransGen (Envy v X) profile.c i →
      ∀ w, CoreActive v X p profile w → i < w)
    (hNoC : ∀ w f, CoreActive v X p profile w →
      (∀ g ∈ profile.allocatedCore, v w g ≤ v w f) → f ∉ X profile.c)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (f : Good) (hfB : f ∈ X profile.b)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v q g ≤ v q f)
    (hgain : value v q (X q) < value v q {p, f}) : False := by
  have hfCore : f ∈ profile.allocatedCore := by
    rw [profile.allocatedCore_eq_pair_union]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hfB)
  have hactive : CoreActive v X p profile q := ⟨f, hfCore, hgain⟩
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro hreturn
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b
      (by simp) ⟨q, f, hreturn, hfB, hgain⟩
  have hnotCq : ¬ Relation.ReflTransGen (Envy v X) profile.c q :=
    fun h => hcDead q h hactive
  have hAq : Relation.ReflTransGen (Envy v X) profile.a q := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile q with hA | hB | hC
    · exact hA
    · exact (hnotBq hB).elim
    · exact (hnotCq hC).elim
  obtain ⟨s, hsa, hsb, hsc, hsx, hsy, hcore, _⟩ :=
    profile.exists_named_first_two_goods profile.x f (by simp [profile.bundle_a]) hfB
  let finalPre : OpposingPoolPairs v X p s := {
    xi := pre.xi
    zeta := q
    source_a := by simpa only [hsa] using pre.source_a
    source_b := by simpa only [hsb] using pre.source_b
    reach_b_xi := by simpa only [hsb] using pre.reach_b_xi
    reach_a_zeta := by simpa only [hsa] using hAq
    not_a_xi := by simpa only [hsa] using pre.not_a_xi
    not_b_zeta := by simpa only [hsb] using hnotBq
    gain_q := by simpa only [hsx] using pre.gain_q
    gain_p := by simpa only [hsy] using hgain }
  have hcSource' : ∀ i, ¬ Envy v X i s.c := by simpa only [hsc] using hcSource
  have hcDead' : DeadSource v X p s s.c := by
    simpa only [DeadSource, CoreActive, hsc, hcore] using hcDead
  have hearliest' : ∀ w, CoreActive v X p s w → finalPre.zeta ≤ w := by
    simpa only [CoreActive, hcore] using hearliest
  have hpriority' : ∀ i, Relation.ReflTransGen (Envy v X) s.c i →
      ∀ w, CoreActive v X p s w → i < w := by
    simpa only [CoreActive, hcore, hsc] using hpriority
  have hfavorite' : ∀ g ∈ s.allocatedCore, v finalPre.zeta g ≤ v finalPre.zeta s.y := by
    simpa only [hcore, hsy] using hfavorite
  have hNoC' : ∀ w f, CoreActive v X p s w →
      (∀ g ∈ s.allocatedCore, v w g ≤ v w f) → f ∉ X s.c := by
    simpa only [CoreActive, hcore, hsc] using hNoC
  exact early_dead_named_anchor_contradiction v hv hgeneric X hXd hXe hmax p s
    finalPre hcSource' hcDead' hearliest' hpriority' hfavorite' hNoC' hnone

/-- Full Appendix C exclusion for the named third pair owner. Incoming
edges, favourite naming, dead-region priorities, both regional bridges,
and the final menu alternatives are all derived in this theorem's proof
chain. -/
theorem early_dead_third_source_exclusion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (q : Fin n) (hqActive : CoreActive v X p profile q)
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hcDead : DeadSource v X p profile profile.c)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ¬ profile.c < q := by
  intro hbefore
  have hpriority := early_dead_region_precedes_active v hv X hXd hXe hmax p profile
    haSource hbSource hcSource hNoMarks q hearliest hcDead hbefore
  obtain ⟨s, hsa, hsb, hsc, hcore, pre, hbestXi, hbestZeta⟩ :=
    exists_named_dead_opposing_pairs v hv X hXd hXe hmax p profile haSource hbSource hcDead
  have hcSource' : ∀ i, ¬ Envy v X i s.c := by simpa only [hsc] using hcSource
  have hcDead' : DeadSource v X p s s.c := by
    simpa only [DeadSource, CoreActive, hsc, hcore] using hcDead
  have hearliest' : ∀ w, CoreActive v X p s w → q ≤ w := by
    simpa only [CoreActive, hcore] using hearliest
  have hqActive' : CoreActive v X p s q := by
    simpa only [CoreActive, hcore] using hqActive
  have hpriority' : ∀ i, Relation.ReflTransGen (Envy v X) s.c i →
      ∀ w, CoreActive v X p s w → i < w := by
    simpa only [CoreActive, hcore, hsc] using hpriority
  have hbefore' : ∀ w, CoreActive v X p s w → s.c < w :=
    fun w hw => hpriority' s.c Relation.ReflTransGen.refl w hw
  have hNoC := early_dead_active_favourite_not_c v hv hgeneric X hXd hXe hmax p s
    pre hcSource' hcDead' hbefore' hbestXi hbestZeta hnone
  obtain ⟨f, hf, hfavorite, hgain⟩ := coreActive_exists_favorite v X p s q hqActive'
  have hfNotC := hNoC q f hqActive' hfavorite
  rw [s.allocatedCore_eq_pair_union] at hf
  have hfAB := (Finset.mem_union.mp hf).resolve_right hfNotC
  rcases Finset.mem_union.mp hfAB with hfA | hfB
  · have hcDeadS : DeadSource v X p s.swapAB s.c := by
      simpa only [DeadSource, CoreActive, s.allocatedCore_swapAB] using hcDead'
    have hearliestS : ∀ w, CoreActive v X p s.swapAB w → q ≤ w := by
      simpa only [CoreActive, s.allocatedCore_swapAB] using hearliest'
    have hpriorityS : ∀ i, Relation.ReflTransGen (Envy v X) s.c i →
        ∀ w, CoreActive v X p s.swapAB w → i < w := by
      simpa only [CoreActive, s.allocatedCore_swapAB] using hpriority'
    have hNoCS : ∀ w f, CoreActive v X p s.swapAB w →
        (∀ g ∈ s.swapAB.allocatedCore, v w g ≤ v w f) → f ∉ X s.c := by
      simpa only [CoreActive, s.allocatedCore_swapAB] using hNoC
    have hfavoriteS : ∀ g ∈ s.swapAB.allocatedCore, v q g ≤ v q f := by
      simpa only [s.allocatedCore_swapAB] using hfavorite
    exact early_dead_close_with_favourite_in_b v hv hgeneric X hXd hXe hmax p s.swapAB
      pre.swapAB hcSource' hcDeadS q hearliestS hpriorityS hNoCS hnone f hfA hfavoriteS hgain
  · exact early_dead_close_with_favourite_in_b v hv hgeneric X hXd hXe hmax p s
      pre hcSource' hcDead' q hearliest' hpriority' hNoC hnone f hfB hfavorite hgain

/-- Any dead old source follows or coincides with the earliest active
row. The three-source property is derived from the full terminal fork,
and relabelling reduces the arbitrary source to the proved third-source
case. This discharges the early-dead input of the anchor assembly. -/
theorem early_dead_source_exclusion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (q : Fin n) (hqActive : CoreActive v X p profile q)
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (r : Fin n) (hrSource : ∀ i, ¬ Envy v X i r)
    (hrDead : DeadSource v X p profile r) : ¬ r < q := by
  obtain ⟨haSource, hbSource, hcSource⟩ :=
    three_pair_owners_are_sources v hv hgeneric X hXd hXe hmax p profile hnone
  have hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s := by
    intro s hs
    rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
    · subst s
      exact haSource
    · subst s
      exact hbSource
    · subst s
      exact hcSource
  have finish (s : ThreePairProfile X p)
      (hcore : s.allocatedCore = profile.allocatedCore)
      (howners : s.pairOwners = profile.pairOwners) (hsc : s.c = r) : ¬ r < q := by
    have hOwner (t : Fin n) (ht : t ∈ s.pairOwners) : t ∈ profile.pairOwners := by
      simpa only [howners] using ht
    have ha : ∀ i, ¬ Envy v X i s.a := hSources s.a (hOwner s.a (by simp))
    have hb : ∀ i, ¬ Envy v X i s.b := hSources s.b (hOwner s.b (by simp))
    have hc : ∀ i, ¬ Envy v X i s.c := by simpa only [hsc] using hrSource
    have hNoMarks' : ∀ u t,
        (u = s.a ∨ u = s.b ∨ u = s.c) →
        (t = s.a ∨ t = s.b ∨ t = s.c) →
        ¬ MarkedSourceEdge v X p s u t := by
      intro u t hu ht hmark
      have huOld := (profile.mem_pairOwners u).mp (hOwner u ((s.mem_pairOwners u).mpr hu))
      have htOld := (profile.mem_pairOwners t).mp (hOwner t ((s.mem_pairOwners t).mpr ht))
      exact hNoMarks u t huOld htOld
        (markedSourceEdge_of_same_core v X p s profile hcore.symm hmark)
    have hqActive' : CoreActive v X p s q := by
      simpa only [CoreActive, hcore] using hqActive
    have hearliest' : ∀ w, CoreActive v X p s w → q ≤ w := by
      simpa only [CoreActive, hcore] using hearliest
    have hrDead' : DeadSource v X p s s.c := by
      simpa only [DeadSource, CoreActive, hcore, hsc] using hrDead
    have hnot := early_dead_third_source_exclusion v hv hgeneric X hXd hXe hmax p s
      ha hb hc hNoMarks' q hqActive' hearliest' hrDead' hnone
    simpa only [hsc] using hnot
  rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile r hrSource
      with hra | hrb | hrc
  · subst r
    exact finish profile.rotate profile.allocatedCore_rotate profile.pairOwners_rotate rfl
  · subst r
    exact finish profile.swapBC profile.allocatedCore_swapBC profile.pairOwners_swapBC rfl
  · subst r
    exact finish profile rfl rfl rfl

end EFXExcessFour

#print axioms EFXExcessFour.early_dead_region_precedes_active
#print axioms EFXExcessFour.early_dead_three_path_contradiction
#print axioms EFXExcessFour.early_dead_c_favourite_residual_bound
#print axioms EFXExcessFour.early_dead_active_favourite_not_c_from_a
#print axioms EFXExcessFour.early_dead_active_favourite_not_c
#print axioms EFXExcessFour.early_dead_pool_dominance
#print axioms EFXExcessFour.early_dead_direct_guard_bound
#print axioms EFXExcessFour.safe_fork_contradicts_no_active_c_favourite
#print axioms EFXExcessFour.early_dead_last_crosses_not_both_preferred
#print axioms EFXExcessFour.early_dead_named_anchor_contradiction
#print axioms EFXExcessFour.exists_named_dead_opposing_pairs
#print axioms EFXExcessFour.early_dead_third_source_exclusion
#print axioms EFXExcessFour.early_dead_source_exclusion
