module

public import EFXExcessFour.IndexedMenus
public import EFXExcessFour.MultiPathMenus

/-!
# Three donor menus with exceptional observer safety

The three recipients test their actual bundles against the actual menu.
Only retained observers need deletion safety at their old utility floors.
The allocation is physical and complete whenever the menu partitions the
seven released core goods.
-/

@[expose] public section

namespace EFXExcessFour

theorem three_donor_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (ra rb rc : Fin n)
    (hra : perm ra = profile.a) (hrb : perm rb = profile.b) (hrc : perm rc = profile.c)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (hremaining : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      AcceptsThree v i (X i) A B C)
    (hfloor : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y ∧
      Y ra = A ∧ Y rb = B ∧ Y rc = C ∧
      (∀ i, i ≠ ra → i ≠ rb → i ≠ rc → Y i = X (perm i)) := by
  classical
  have hab : ra ≠ rb := by
    intro h
    exact profile.ab (hra.symm.trans ((congrArg perm h).trans hrb))
  have hac : ra ≠ rc := by
    intro h
    exact profile.ac (hra.symm.trans ((congrArg perm h).trans hrc))
  have hbc : rb ≠ rc := by
    intro h
    exact profile.bc (hrb.symm.trans ((congrArg perm h).trans hrc))
  let slot : Fin 3 → Fin n := ![ra, rb, rc]
  let blocks : Fin 3 → Finset Good := ![A, B, C]
  have hslot : Function.Injective slot := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core := by
    ext g
    simp only [releasedGoods, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    rw [profile.pool_eq, profile.core_eq_old_pairs]
    constructor
    · rintro (hgp | ⟨i, ⟨j, hji⟩, hgi⟩)
      · exact Finset.mem_union_right _ hgp
      · subst i
        fin_cases j
        · change g ∈ X (perm ra) at hgi
          rw [hra] at hgi
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hgi))
        · change g ∈ X (perm rb) at hgi
          rw [hrb] at hgi
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgi))
        · change g ∈ X (perm rc) at hgi
          rw [hrc] at hgi
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hgi)
    · intro hg
      rcases Finset.mem_union.mp hg with hgOld | hgp
      · rcases Finset.mem_union.mp hgOld with hgAB | hgC
        · rcases Finset.mem_union.mp hgAB with hgA | hgB
          · exact Or.inr ⟨ra, ⟨0, rfl⟩, by simpa only [hra] using hgA⟩
          · exact Or.inr ⟨rb, ⟨1, rfl⟩, by simpa only [hrb] using hgB⟩
        · exact Or.inr ⟨rc, ⟨2, rfl⟩, by simpa only [hrc] using hgC⟩
      · exact Or.inl hgp
  have hparts : Finset.univ.biUnion blocks = profile.core := by
    rw [biUnion_fin_three]
    change A ∪ B ∪ C = profile.core
    exact hpartition
  have hsub : ∀ j, blocks j ⊆ profile.core := by
    intro j g hg
    rw [← hparts]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩
  have hdisjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hAB
      | exact hAB.symm
      | exact hAC
      | exact hAC.symm
      | exact hBC
      | exact hBC.symm
  have hreleased : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c →
      ∃ j, perm (slot j) = s := by
    intro s hs
    rcases hs with hsa | hsb | hsc
    · exact ⟨0, hra.trans hsa.symm⟩
    · exact ⟨1, hrb.trans hsb.symm⟩
    · exact ⟨2, hrc.trans hsc.symm⟩
  have hsafe : ∀ i, (¬ ∃ j, slot j = i) → ∀ t g, g ∈ blocks t →
      value v i ((blocks t).erase g) ≤ value v i (X i) := by
    intro i hi
    exact accepts_indexed_three v i (X i) A B C
      (hremaining i (fun h => hi ⟨0, h.symm⟩)
        (fun h => hi ⟨1, h.symm⟩) (fun h => hi ⟨2, h.symm⟩))
  have haccept : ∀ j, AcceptsIndexed v (slot j) (blocks j) blocks := by
    intro j
    fin_cases j
    · exact accepts_indexed_three v ra A A B C haccA
    · exact accepts_indexed_three v rb B A B C haccB
    · exact accepts_indexed_three v rc C A B C haccC
  obtain ⟨Y, hYd, hYe, hcomplete, hrows, hretained⟩ :=
    indexed_menu_reassignment_with_exceptions v hv X hXd p profile perm slot hslot
      profile.core hinventory blocks hsub hdisjoint hreleased hsafe haccept
      (fun i hi => hfloor i (fun h => hi ⟨0, h.symm⟩)
        (fun h => hi ⟨1, h.symm⟩) (fun h => hi ⟨2, h.symm⟩))
  refine ⟨Y, hYd, hcomplete hparts.symm.le, hYe, hrows 0, hrows 1, hrows 2, ?_⟩
  intro i hia hib hic
  apply hretained i
  rintro ⟨j, hj⟩
  fin_cases j
  · exact hia hj.symm
  · exact hib hj.symm
  · exact hic hj.symm

/-- Three disjoint old paths realize a complete menu even when its
deletions are safe at old utility only for retained observers. -/
theorem three_path_menu_completion_with_exceptions
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n) (left middle right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pb : SimpleDirectedPath (Envy v X) profile.b rb middle)
    (pc : SimpleDirectedPath (Envy v X) profile.c rc right)
    (hab : ∀ i, i ∈ left → i ∈ middle → False)
    (hac : ∀ i, i ∈ left → i ∈ right → False)
    (hbc : ∀ i, i ∈ middle → i ∈ right → False)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (hremaining : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      AcceptsThree v i (X i) A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y ∧
      Y ra = A ∧ Y rb = B ∧ Y rc = C := by
  obtain ⟨perm, hpa, hpb, hpc, hedgeL, hedgeM, hedgeR, hfix⟩ :=
    disjoint_three_path_permutation pa pb pc hab hac hbc
  have hfloor : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hia hib hic
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hia).le
    · by_cases hiM : i ∈ middle
      · exact (hedgeM i hiM hib).le
      · by_cases hiR : i ∈ right
        · exact (hedgeR i hiR hic).le
        · simp only [hfix i hiL hiM hiR, le_refl]
  obtain ⟨Y, hYd, hYcomplete, hYe, hYa, hYb, hYc, _⟩ :=
    three_donor_menu_completion v hv X hXd p profile perm ra rb rc hpa hpb hpc
      A B C hAB hAC hBC hpartition haccA haccB haccC hremaining hfloor
  exact ⟨Y, hYd, hYcomplete, hYe, hYa, hYb, hYc⟩

/-- Two old paths and the fixed third source are the zero-length third
path instance of the exceptional-observer constructor. -/
theorem two_path_menu_completion_with_exceptions
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (ra rb : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pb : SimpleDirectedPath (Envy v X) profile.b rb right)
    (hab : ∀ i, i ∈ left → i ∈ right → False)
    (hac : profile.c ∉ left) (hbc : profile.c ∉ right)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v profile.c C A B C)
    (hremaining : ∀ i, i ≠ ra → i ≠ rb → i ≠ profile.c →
      AcceptsThree v i (X i) A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y ∧
      Y ra = A ∧ Y rb = B ∧ Y profile.c = C := by
  apply three_path_menu_completion_with_exceptions v hv X hXd p profile
    ra rb profile.c left right [profile.c] pa pb (.single _) hab
      (fun i hi hic => hac ((List.mem_singleton.mp hic) ▸ hi))
      (fun i hi hic => hbc ((List.mem_singleton.mp hic) ▸ hi))
      A B C hAB hAC hBC hpartition haccA haccB haccC hremaining

end EFXExcessFour

#print axioms EFXExcessFour.three_donor_menu_completion
#print axioms EFXExcessFour.two_path_menu_completion_with_exceptions
