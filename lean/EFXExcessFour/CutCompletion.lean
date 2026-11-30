module

public import EFXExcessFour.BaseAlternatingCut
public import EFXExcessFour.ForkCompletion
public import EFXExcessFour.IndexedMenus

/-!
# Completing the original cut with actual three-block menus

The two fixed blocks may include a triple. Their deletion comparisons are
checked at the actual cut thresholds and at the actual outside recipients.
This permits a source triple without incorrectly requiring its deletions
to lie below every core-individual maximum.
-/

@[expose] public section

namespace EFXExcessFour

theorem individual_le_pair_right
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent) (g h : Good) :
    v i h ≤ value v i {g, h} := by
  have hsub : ({h} : Finset Good) ⊆ {g, h} := by simp
  simpa only [value_singleton] using value_mono v hv i hsub

/-- The complete physical inventory of a three-pair profile consists of
its seven core goods and the old nonsource singleton goods. -/
theorem ThreePairProfile.core_or_nonsource_good
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (g : Good) :
    g ∈ profile.core ∨ ∃ t, t ≠ profile.a ∧ t ≠ profile.b ∧ t ≠ profile.c ∧ g ∈ X t := by
  classical
  by_cases hg : g ∈ profile.core
  · exact Or.inl hg
  · right
    have hnfree : ¬ Free X g := by
      intro hfree
      have hgp := (profile.free_iff g).mp hfree
      subst g
      exact hg (by simp [ThreePairProfile.core])
    have howner : ∃ t, g ∈ X t := by
      by_contra hnot
      apply hnfree
      intro t hgt
      exact hnot ⟨t, hgt⟩
    obtain ⟨t, hgt⟩ := howner
    have hsourceGood : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c → X s ⊆ profile.core := by
      intro s hs z hz
      rw [profile.core_eq_old_pairs]
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
    exact ⟨t, (fun h => hg (hsourceGood t (Or.inl h) hgt)),
      (fun h => hg (hsourceGood t (Or.inr (Or.inl h)) hgt)),
      (fun h => hg (hsourceGood t (Or.inr (Or.inr h)) hgt)), hgt⟩

/-- Geometry of a two-block menu with the third released row empty. The
statement includes exact old nonsource inventory and imposes no valuation
assumption on the two blocks, so either can be a genuine triple. -/
theorem physical_vacancy_geometry
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (ra rb rc : Fin n)
    (hra : perm ra = profile.a) (hrb : perm rb = profile.b) (hrc : perm rc = profile.c)
    (A C : Finset Good) (hAC : Disjoint A C)
    (hAK : A ⊆ profile.core) (hCK : C ⊆ profile.core) :
    ∃ M : Allocation (Fin n) Good,
      DisjointBundles M ∧ M ra = A ∧ M rb = ∅ ∧ M rc = C ∧
      (∀ i, i ≠ ra → i ≠ rb → i ≠ rc → M i = X (perm i)) ∧
      (∀ g, (∃ i, g ∈ M i) ↔ g ∈ A ∨ g ∈ C ∨
        ∃ t, t ≠ profile.a ∧ t ≠ profile.b ∧ t ≠ profile.c ∧ g ∈ X t) := by
  classical
  have hab : ra ≠ rb := fun h => profile.ab (hra.symm.trans ((congrArg perm h).trans hrb))
  have hac : ra ≠ rc := fun h => profile.ac (hra.symm.trans ((congrArg perm h).trans hrc))
  have hbc : rb ≠ rc := fun h => profile.bc (hrb.symm.trans ((congrArg perm h).trans hrc))
  let slot : Fin 3 → Fin n := ![ra, rb, rc]
  let blocks : Fin 3 → Finset Good := ![A, ∅, C]
  have hslot : Function.Injective slot := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core := by
    rw [releasedGoods_indexed, biUnion_fin_three]
    change pool X ∪ (X (perm ra) ∪ X (perm rb) ∪ X (perm rc)) = profile.core
    rw [hra, hrb, hrc, profile.pool_eq, profile.core_eq_old_pairs]
    ext g
    simp only [Finset.mem_union]
    tauto
  have hsub : ∀ j, blocks j ⊆ profile.core := by
    intro j
    fin_cases j
    · exact hAK
    · exact Finset.empty_subset _
    · exact hCK
  have hblocks : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hAC
      | exact hAC.symm
      | exact Finset.disjoint_empty_left _
      | exact Finset.disjoint_empty_right _
  obtain ⟨M, hMd, _hcomplete, hMslots, hMretained⟩ :=
    indexed_physical_reassignment X hXd perm slot hslot profile.core hinventory blocks hsub hblocks
  have hMa : M ra = A := hMslots 0
  have hMb : M rb = ∅ := hMslots 1
  have hMc : M rc = C := hMslots 2
  have hother : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc → M i = X (perm i) := by
    intro i hia hib hic
    apply hMretained
    rintro ⟨j, hj⟩
    fin_cases j <;> simp_all [slot]
  refine ⟨M, hMd, hMa, hMb, hMc, hother, ?_⟩
  intro g
  constructor
  · rintro ⟨i, hgi⟩
    by_cases hia : i = ra
    · subst i
      exact Or.inl (hMa ▸ hgi)
    by_cases hib : i = rb
    · subst i
      rw [hMb] at hgi
      exact (Finset.notMem_empty g hgi).elim
    by_cases hic : i = rc
    · subst i
      exact Or.inr (Or.inl (hMc ▸ hgi))
    refine Or.inr (Or.inr ⟨perm i, ?_, ?_, ?_, ?_⟩)
    · exact fun h => hia (perm.injective (h.trans hra.symm))
    · exact fun h => hib (perm.injective (h.trans hrb.symm))
    · exact fun h => hic (perm.injective (h.trans hrc.symm))
    · exact hother i hia hib hic ▸ hgi
  · rintro (hgA | hgC | ⟨t, hta, htb, htc, hgt⟩)
    · exact ⟨ra, hMa.symm ▸ hgA⟩
    · exact ⟨rc, hMc.symm ▸ hgC⟩
    · have hia : perm.symm t ≠ ra := by
        intro h
        exact hta ((perm.apply_symm_apply t).symm.trans ((congrArg perm h).trans hra))
      have hib : perm.symm t ≠ rb := by
        intro h
        exact htb ((perm.apply_symm_apply t).symm.trans ((congrArg perm h).trans hrb))
      have hic : perm.symm t ≠ rc := by
        intro h
        exact htc ((perm.apply_symm_apply t).symm.trans ((congrArg perm h).trans hrc))
      refine ⟨perm.symm t, ?_⟩
      rw [hother _ hia hib hic, Equiv.apply_symm_apply]
      exact hgt

/-- Complete a three-block core partition using the original alternating
path. Outside assignments may be restored or shifted by the supplied
physical permutation, provided it fixes the old singleton rows in the cut.
All EFX tests use the real menu deletions and recipients' actual utilities. -/
theorem original_cut_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (perm : Equiv.Perm (Fin n)) (ra rc : Fin n)
    (hra : perm ra = profile.a) (hrb : perm profile.b = profile.b) (hrc : perm rc = profile.c)
    (hraOutside : ¬ OriginalCutMember v X p profile q vertices ra)
    (hrcOutside : ¬ OriginalCutMember v X p profile q vertices rc)
    (hfix : ∀ i, OriginalCutMember v X p profile q vertices i → perm i = i)
    (A P C : Finset Good) (hAP : Disjoint A P) (hAC : Disjoint A C) (hPC : Disjoint P C)
    (hpartition : A ∪ P ∪ C = profile.core)
    (haccA : AcceptsThree v ra A A P C) (haccC : AcceptsThree v rc C A P C)
    (houtside : ∀ i, ¬ OriginalCutMember v X p profile q vertices i →
      i ≠ ra → i ≠ profile.b → i ≠ rc → AcceptsThree v i (X (perm i)) A P C)
    (hcutSafe : ∀ i, OriginalCutMember v X p profile q vertices i →
      ∀ S, S = A ∨ S = P ∨ S = C → ∀ g ∈ S,
        value v i (S.erase g) ≤ priorityThreshold v X (profile.coreMaximum v) q i)
    (sink : Fin n) (hsink : OriginalCutMember v X p profile q vertices sink)
    (haccepted : priorityThreshold v X (profile.coreMaximum v) q sink ≤ value v sink P) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  let rows := originalCutRows q profile.c
  let oldM := originalCutAllocation X profile.b q vertices {p, profile.y}
  let U := alternatingCut v floor rows profile.b oldM
  have hU : ∀ i, i ∈ U ↔ OriginalCutMember v X p profile q vertices i :=
    mem_alternatingCut v floor rows profile.b oldM
  have hbU : profile.b ∈ U := (hU profile.b).mpr Relation.ReflTransGen.refl
  have hAK : A ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hPK : P ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hCK : C ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right
  obtain ⟨M, hMd, hMa, hMb, hMc, hother, hinventory⟩ :=
    physical_vacancy_geometry X hXd p profile perm ra profile.b rc hra hrb hrc A C hAC hAK hCK
  have holdM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  have hsame : ∀ i, i ∈ U → M i = oldM i := by
    intro i hi
    have hiU := (hU i).mp hi
    by_cases hib : i = profile.b
    · subst i
      exact hMb.trans holdM.matching.vacant_empty.symm
    · have hia : i ≠ ra := fun h => hraOutside (h ▸ hiU)
      have hic : i ≠ rc := fun h => hrcOutside (h ▸ hiU)
      rw [hother i hia hib hic, hfix i hiU]
      exact (original_cut_self_matching v hv X hXd hXe hmax p profile hb hc
        q vertices path hactive i hiU hib).symm
  have hrestricted := ThresholdMatching.restrict_to_cut v floor rows profile.b oldM holdM.matching
  have hmatching : ThresholdMatching v floor U profile.b M := by
    refine ⟨hbU, hMb, hMd, ?_, ?_⟩
    · intro i hi hib
      obtain ⟨g, hg⟩ := hrestricted.singletons i hi hib
      exact ⟨g, (hsame i hi).trans hg⟩
    · intro i hi hib
      rw [hsame i hi]
      exact hrestricted.meets_floor i hi hib
  have hroute : InAlternatingCut v floor U profile.b M sink :=
    original_cut_routes_preserved v floor rows profile.b oldM M hsame hsink
  have hfresh : ∀ k, Disjoint P (M k) := by
    intro k
    apply Finset.disjoint_left.mpr
    intro g hgP hgM
    rcases (hinventory g).mp ⟨k, hgM⟩ with hgA | hgC | ⟨t, hta, htb, htc, hgt⟩
    · exact Finset.disjoint_left.mp hAP hgA hgP
    · exact Finset.disjoint_left.mp hPC hgP hgC
    · obtain ⟨z, hz⟩ := profile.singletons t hta htb htc
      have hgz : g = z := by simpa only [hz, Finset.mem_singleton] using hgt
      subst g
      exact profile.singleton_outside_core hXd t z hz (hPK hgP)
  obtain ⟨route, hpath⟩ := exists_simple_directed_path (ThresholdArrow v floor U M) hroute
  obtain ⟨Y, hYd, _hYs, hYoutside, _hYoffpath, hYfloor, hYblocks, hYinventory⟩ :=
    threshold_path_sink v floor U profile.b M hmatching sink route hpath P hfresh haccepted
  have hcomplete : Complete Y := by
    intro g
    apply (hYinventory g).mpr
    rcases profile.core_or_nonsource_good g with hgK | ⟨t, hta, htb, htc, hgt⟩
    · rw [← hpartition] at hgK
      rcases Finset.mem_union.mp hgK with hgAP | hgC
      · rcases Finset.mem_union.mp hgAP with hgA | hgP
        · exact Or.inr ((hinventory g).mpr (Or.inl hgA))
        · exact Or.inl hgP
      · exact Or.inr ((hinventory g).mpr (Or.inr (Or.inl hgC)))
    · exact Or.inr ((hinventory g).mpr (Or.inr (Or.inr ⟨t, hta, htb, htc, hgt⟩)))
  have hMaccept : ∀ i, i ∉ U → AcceptsThree v i (M i) A P C := by
    intro i hi
    have hiOut : ¬ OriginalCutMember v X p profile q vertices i :=
      fun h => hi ((hU i).mpr h)
    by_cases hia : i = ra
    · subst i
      rw [hMa]
      exact haccA
    by_cases hib : i = profile.b
    · exact (hi (hib.symm ▸ hbU)).elim
    by_cases hic : i = rc
    · subst i
      rw [hMc]
      exact haccC
    · rw [hother i hia hib hic]
      exact houtside i hiOut hia hib hic
  have hmenu : ∀ i, AcceptsThree v i (Y i) A P C := by
    intro i S hS g hg
    by_cases hi : i ∈ U
    · exact (hcutSafe i ((hU i).mp hi) S hS g hg).trans (hYfloor i hi)
    · rw [hYoutside i hi]
      exact hMaccept i hi S hS g hg
  have hMshape : ∀ j, M j = A ∨ M j = C ∨ M j = ∅ ∨ ∃ g, M j = {g} := by
    intro j
    by_cases hja : j = ra
    · subst j
      exact Or.inl hMa
    by_cases hjb : j = profile.b
    · subst j
      exact Or.inr (Or.inr (Or.inl hMb))
    by_cases hjc : j = rc
    · subst j
      exact Or.inr (Or.inl hMc)
    · have hpa : perm j ≠ profile.a := fun h => hja (perm.injective (h.trans hra.symm))
      have hpb : perm j ≠ profile.b := fun h => hjb (perm.injective (h.trans hrb.symm))
      have hpc : perm j ≠ profile.c := fun h => hjc (perm.injective (h.trans hrc.symm))
      obtain ⟨g, hg⟩ := profile.singletons (perm j) hpa hpb hpc
      exact Or.inr (Or.inr (Or.inr ⟨g, (hother j hja hjb hjc).trans hg⟩))
  have hYe : EFX v Y := by
    intro i j g hg
    rcases hYblocks j with hP | ⟨t, ht⟩
    · rw [hP] at hg ⊢
      exact hmenu i P (Or.inr (Or.inl rfl)) g hg
    · rcases hMshape t with hA | hC | hEmpty | ⟨z, hSingleton⟩
      · rw [ht, hA] at hg ⊢
        exact hmenu i A (Or.inl rfl) g hg
      · rw [ht, hC] at hg ⊢
        exact hmenu i C (Or.inr (Or.inr rfl)) g hg
      · rw [ht, hEmpty] at hg
        exact (Finset.notMem_empty g hg).elim
      · have hYj : Y j = {z} := ht.trans hSingleton
        have hgz : g = z := by simpa only [hYj, Finset.mem_singleton] using hg
        subst g
        simpa only [hYj, Finset.erase_singleton, value_empty] using
          value_nonnegative v (positive_nonnegative v hv) i (Y i)
  exact ⟨Y, hYd, hcomplete, hYe⟩

/-- Restore every old nonsource owner outside the original cut, while
placing the two specified blocks at a and c. The original alternating
path remains available because every nonvacant cut row was self-matched. -/
theorem original_cut_restored_source_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (A P C : Finset Good) (hAP : Disjoint A P) (hAC : Disjoint A C) (hPC : Disjoint P C)
    (hpartition : A ∪ P ∪ C = profile.core)
    (haccA : AcceptsThree v profile.a A A P C)
    (haccC : AcceptsThree v profile.c C A P C)
    (hnonsource : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      AcceptsThree v i (X i) A P C)
    (hcutSafe : ∀ i, OriginalCutMember v X p profile q vertices i →
      ∀ S, S = A ∨ S = P ∨ S = C → ∀ g ∈ S,
        value v i (S.erase g) ≤ priorityThreshold v X (profile.coreMaximum v) q i)
    (sink : Fin n) (hsink : OriginalCutMember v X p profile q vertices sink)
    (haccepted : priorityThreshold v X (profile.coreMaximum v) q sink ≤ value v sink P) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have haOutside := original_cut_path_outside v hv X hXd hXe hmax p profile hb hc
    q vertices path hactive profile.a path.start_mem
  have hcOutside : ¬ OriginalCutMember v X p profile q vertices profile.c := by
    intro hcU
    have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
    have hrow := alternating_cut_mem_rows v _ _ _ _ hM.matching hcU
    exact ((mem_originalCutRows q profile.c profile.c).mp hrow).2 rfl
  exact original_cut_menu_completion v hv X hXd hXe hmax p profile hb hc q vertices path hactive
    1 profile.a profile.c rfl rfl rfl haOutside hcOutside (fun _ _ => rfl)
    A P C hAP hAC hPC hpartition haccA haccC
    (fun i _ hia hib hic => hnonsource i hia hib hic) hcutSafe sink hsink haccepted

/-- Keep the full original source-to-anchor shift and change the retained
third-source block. Every ordinary outside observer retains an old floor;
the two fixed recipients pass their actual menu comparisons. -/
theorem original_cut_anchor_path_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (A P C : Finset Good) (hAP : Disjoint A P) (hAC : Disjoint A C) (hPC : Disjoint P C)
    (hpartition : A ∪ P ∪ C = profile.core)
    (haccQ : AcceptsThree v q A A P C)
    (haccC : AcceptsThree v profile.c C A P C)
    (holdSafe : ∀ i, i ≠ profile.c → AcceptsThree v i (X i) A P C)
    (hcutSafe : ∀ i, OriginalCutMember v X p profile q vertices i →
      ∀ S, S = A ∨ S = P ∨ S = C → ∀ g ∈ S,
        value v i (S.erase g) ≤ priorityThreshold v X (profile.coreMaximum v) q i)
    (sink : Fin n) (hsink : OriginalCutMember v X p profile q vertices sink)
    (haccepted : priorityThreshold v X (profile.coreMaximum v) q sink ≤ value v sink P) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hbNot : profile.b ∉ vertices := by
    intro h
    exact profile.ab (source_reachable_eq profile.b hb (path.reaches_mem _ h))
  have hcNot : profile.c ∉ vertices := by
    intro h
    exact profile.ac (source_reachable_eq profile.c hc (path.reaches_mem _ h))
  have hqOutside := original_cut_path_outside v hv X hXd hXe hmax p profile hb hc
    q vertices path hactive q path.finish_mem
  have hcOutside : ¬ OriginalCutMember v X p profile q vertices profile.c := by
    intro hcU
    have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
    have hrow := alternating_cut_mem_rows v _ _ _ _ hM.matching hcU
    exact ((mem_originalCutRows q profile.c profile.c).mp hrow).2 rfl
  have hfix : ∀ i, OriginalCutMember v X p profile q vertices i → vertices.formPerm i = i := by
    intro i hi
    apply List.formPerm_apply_of_notMem
    intro hmem
    exact original_cut_path_outside v hv X hXd hXe hmax p profile hb hc
      q vertices path hactive i hmem hi
  apply original_cut_menu_completion v hv X hXd hXe hmax p profile hb hc q vertices path hactive
    vertices.formPerm q profile.c path.formPerm_finish
    (List.formPerm_apply_of_notMem hbNot) (List.formPerm_apply_of_notMem hcNot)
    hqOutside hcOutside hfix A P C hAP hAC hPC hpartition haccQ haccC _ hcutSafe
    sink hsink haccepted
  intro i _ hiq _ hic S hS g hg
  have hweak : value v i (X i) ≤ value v i (X (vertices.formPerm i)) := by
    by_cases hi : i ∈ vertices
    · exact (path.edge_to_successor i hi hiq).le
    · rw [List.formPerm_apply_of_notMem hi]
  exact (holdSafe i hic S hS g hg).trans hweak

end EFXExcessFour

#print axioms EFXExcessFour.physical_vacancy_geometry
#print axioms EFXExcessFour.original_cut_menu_completion
#print axioms EFXExcessFour.original_cut_restored_source_completion
#print axioms EFXExcessFour.original_cut_anchor_path_completion
