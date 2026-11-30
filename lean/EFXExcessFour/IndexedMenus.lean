module

public import EFXExcessFour.OpposingPaths

/-!
# Safe finite menus with explicitly released pair donors

The physical reassignment is indexed by any finite number of exceptional
rows. All three old pair donors are among the released rows, so every
retained target is a singleton. Exceptional observers may lose utility,
but must pass every deletion in the actual finite menu.
-/

@[expose] public section

namespace EFXExcessFour

theorem biUnion_fin_three {A : Type*} [DecidableEq A] (f : Fin 3 → Finset A) :
    Finset.univ.biUnion f = f 0 ∪ f 1 ∪ f 2 := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem four_blocks_pairwise {Good : Type*}
    (A B C D : Finset Good)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    ∀ i j : Fin 4, i ≠ j → Disjoint (![A, B, C, D] i) (![A, B, C, D] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hAB
    | exact hAB.symm
    | exact hAC
    | exact hAC.symm
    | exact hAD
    | exact hAD.symm
    | exact hBC
    | exact hBC.symm
    | exact hBD
    | exact hBD.symm
    | exact hCD
    | exact hCD.symm

def AcceptsIndexed {Agent Good : Type*} [DecidableEq Good] {k : ℕ}
    (v : Valuation Agent Good) (i : Agent) (own : Finset Good)
    (blocks : Fin k → Finset Good) : Prop :=
  ∀ j g, g ∈ blocks j → value v i ((blocks j).erase g) ≤ value v i own

theorem indexed_menu_reassignment_with_exceptions
    {n k : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (slot : Fin k → Fin n) (hslot : Function.Injective slot)
    (inventory : Finset Good)
    (hinventory : releasedGoods X perm (Finset.univ.image slot) = inventory)
    (blocks : Fin k → Finset Good)
    (hsub : ∀ j, blocks j ⊆ inventory)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (hreleased : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c →
      ∃ j, perm (slot j) = s)
    (hsafe : ∀ i, (¬ ∃ j, slot j = i) → ∀ t g, g ∈ blocks t →
      value v i ((blocks t).erase g) ≤ value v i (X i))
    (haccept : ∀ j, AcceptsIndexed v (slot j) (blocks j) blocks)
    (hfloor : ∀ i, (¬ ∃ j, slot j = i) → value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (inventory ⊆ Finset.univ.biUnion blocks → Complete Y) ∧
      (∀ j, Y (slot j) = blocks j) ∧
      (∀ i, (¬ ∃ j, slot j = i) → Y i = X (perm i)) := by
  classical
  obtain ⟨Y, hYd, hcomplete, hYslots, hYretained⟩ :=
    indexed_physical_reassignment X hXd perm slot hslot inventory hinventory
      blocks hsub hdisjoint
  have hsingleton : ∀ i, (¬ ∃ j, slot j = i) → ∃ g, Y i = {g} := by
    intro i hi
    have hnot : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c → perm i ≠ s := by
      intro s hs his
      obtain ⟨j, hj⟩ := hreleased s hs
      exact hi ⟨j, perm.injective (hj.trans his.symm)⟩
    obtain ⟨g, hg⟩ := profile.singletons (perm i)
      (hnot profile.a (Or.inl rfl))
      (hnot profile.b (Or.inr (Or.inl rfl)))
      (hnot profile.c (Or.inr (Or.inr rfl)))
    exact ⟨g, (hYretained i hi).trans hg⟩
  have hYe : EFX v Y := by
    intro i j g hg
    by_cases hj : ∃ t, slot t = j
    · obtain ⟨t, ht⟩ := hj
      subst j
      rw [hYslots] at hg ⊢
      by_cases hi : ∃ r, slot r = i
      · obtain ⟨r, hr⟩ := hi
        subst i
        rw [hYslots]
        exact haccept r t g hg
      · rw [hYretained i hi]
        exact (hsafe i hi t g hg).trans (hfloor i hi)
    · obtain ⟨z, hz⟩ := hsingleton j hj
      have hgz : g = z := by simpa only [hz, Finset.mem_singleton] using hg
      subst g
      simpa only [hz, Finset.erase_singleton, value_empty] using
        value_nonnegative v hv i (Y i)
  exact ⟨Y, hYd, hYe, hcomplete, hYslots, hYretained⟩

/-- Global old-utility safety is a convenient sufficient condition for the
more general exceptional-row constructor. -/
theorem indexed_safe_menu_reassignment
    {n k : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (slot : Fin k → Fin n) (hslot : Function.Injective slot)
    (inventory : Finset Good)
    (hinventory : releasedGoods X perm (Finset.univ.image slot) = inventory)
    (blocks : Fin k → Finset Good)
    (hsub : ∀ j, blocks j ⊆ inventory)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (hreleased : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c →
      ∃ j, perm (slot j) = s)
    (hsafe : ∀ j, DeletionSafe v (fun i => value v i (X i)) (blocks j))
    (haccept : ∀ j, AcceptsIndexed v (slot j) (blocks j) blocks)
    (hfloor : ∀ i, (¬ ∃ j, slot j = i) → value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (inventory ⊆ Finset.univ.biUnion blocks → Complete Y) ∧
      (∀ j, Y (slot j) = blocks j) ∧
      (∀ i, (¬ ∃ j, slot j = i) → Y i = X (perm i)) :=
  indexed_menu_reassignment_with_exceptions v hv X hXd p profile perm slot hslot
    inventory hinventory blocks hsub hdisjoint hreleased
    (fun i _ t g hg => hsafe t i g hg) haccept hfloor

theorem accepts_indexed_of_old_floor
    {Agent Good : Type*} [DecidableEq Good] {k : ℕ}
    (v : Valuation Agent Good) (floor : Agent → ℝ)
    (blocks : Fin k → Finset Good)
    (hsafe : ∀ j, DeletionSafe v floor (blocks j))
    (i : Agent) (D : Finset Good) (hfloor : floor i ≤ value v i D) :
    AcceptsIndexed v i D blocks := by
  intro j g hg
  exact (hsafe j i g hg).trans hfloor

theorem accepts_indexed_three {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (own A B C : Finset Good)
    (h : AcceptsThree v i own A B C) : AcceptsIndexed v i own ![A, B, C] := by
  intro j g hg
  fin_cases j
  · exact h A (Or.inl rfl) g hg
  · exact h B (Or.inr (Or.inl rfl)) g hg
  · exact h C (Or.inr (Or.inr rfl)) g hg

/-- A source-only complete menu requires old-utility deletion safety only
at nonsources. Each source passes the actual row of its assigned block. -/
theorem source_menu_complete_with_nonsource_safety
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (haccA : AcceptsThree v profile.a A A B C)
    (haccB : AcceptsThree v profile.b B A B C)
    (haccC : AcceptsThree v profile.c C A B C)
    (hnonsource : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      AcceptsThree v i (X i) A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  let slot : Fin 3 → Fin n := ![profile.a, profile.b, profile.c]
  let blocks : Fin 3 → Finset Good := ![A, B, C]
  have hslot : Function.Injective slot := by
    intro i j hij
    have hab := profile.ab
    have hac := profile.ac
    have hbc := profile.bc
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X 1 (Finset.univ.image slot) = profile.core := by
    ext g
    simp only [releasedGoods, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    rw [profile.pool_eq, profile.core_eq_old_pairs]
    constructor
    · rintro (hgp | ⟨i, ⟨j, hji⟩, hgi⟩)
      · exact Finset.mem_union_right _ hgp
      · subst i
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hgi))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgi))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hgi)
    · intro hg
      rcases Finset.mem_union.mp hg with hgOld | hgp
      · rcases Finset.mem_union.mp hgOld with hgAB | hgC
        · rcases Finset.mem_union.mp hgAB with hgA | hgB
          · exact Or.inr ⟨profile.a, ⟨0, rfl⟩, hgA⟩
          · exact Or.inr ⟨profile.b, ⟨1, rfl⟩, hgB⟩
        · exact Or.inr ⟨profile.c, ⟨2, rfl⟩, hgC⟩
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
      ∃ j, (1 : Equiv.Perm (Fin n)) (slot j) = s := by
    intro s hs
    rcases hs with hsa | hsb | hsc
    · exact ⟨0, hsa.symm⟩
    · exact ⟨1, hsb.symm⟩
    · exact ⟨2, hsc.symm⟩
  have hsafe : ∀ i, (¬ ∃ j, slot j = i) → ∀ t g, g ∈ blocks t →
      value v i ((blocks t).erase g) ≤ value v i (X i) := by
    intro i hi
    exact accepts_indexed_three v i (X i) A B C
      (hnonsource i (fun h => hi ⟨0, h.symm⟩)
        (fun h => hi ⟨1, h.symm⟩) (fun h => hi ⟨2, h.symm⟩))
  have haccept : ∀ j, AcceptsIndexed v (slot j) (blocks j) blocks := by
    intro j
    fin_cases j
    · exact accepts_indexed_three v profile.a A A B C haccA
    · exact accepts_indexed_three v profile.b B A B C haccB
    · exact accepts_indexed_three v profile.c C A B C haccC
  obtain ⟨Y, hYd, hYe, hcomplete, _, _⟩ :=
    indexed_menu_reassignment_with_exceptions v hv X hXd p profile 1 slot hslot
      profile.core hinventory blocks hsub hdisjoint hreleased hsafe haccept
      (fun _ _ => le_rfl)
  exact ⟨Y, hYd, hcomplete hparts.symm.le, hYe⟩

/-- Every small block in a tail menu is safe, while a singleton may contain
an arbitrary transferred old good. Its deletion has value zero. -/
theorem accepts_indexed_of_small_tails
    {Agent Good : Type*} [DecidableEq Good] {k : ℕ}
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (blocks : Fin k → Finset Good) (tails : Finset Good)
    (hshape : ∀ j, (∃ g, blocks j = {g}) ∨
      (blocks j).card ≤ 2 ∧ blocks j ⊆ tails)
    (i : Agent) (D : Finset Good)
    (hcover : ∀ g ∈ tails, v i g ≤ value v i D) :
    AcceptsIndexed v i D blocks := by
  intro j g hg
  rcases hshape j with ⟨z, hz⟩ | ⟨hcard, hsub⟩
  · have hgz : g = z := by simpa only [hz, Finset.mem_singleton] using hg
    subst g
    simpa only [hz, Finset.erase_singleton, value_empty] using
      value_nonnegative v hv i D
  · have hsmall : ((blocks j).erase g).card ≤ 1 := by
      have hlt := Finset.card_erase_lt_of_mem hg
      omega
    by_cases hempty : ((blocks j).erase g).card = 0
    · have heq := Finset.card_eq_zero.mp hempty
      simpa only [heq, value_empty] using value_nonnegative v hv i D
    · have hone : ((blocks j).erase g).card = 1 := by omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
      have hzTail : z ∈ tails := hsub (Finset.erase_subset g (blocks j) (by simp [hz]))
      simpa only [hz, value_singleton] using hcover z hzTail

/-- The three possible deletions of a triple are checked at a single
observer. This is useful when its own source receives the triple and need
not tolerate it at the old floor. -/
theorem triple_deletion_bound_at_observer
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (a b c : Good) (bound : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : value v i {a, b} ≤ bound)
    (hAC : value v i {a, c} ≤ bound)
    (hBC : value v i {b, c} ≤ bound) :
    ∀ g ∈ ({a, b, c} : Finset Good), value v i (({a, b, c} : Finset Good).erase g) ≤ bound := by
  have hsafe := triple_safe (fun (_ : Unit) z => v i z) (fun _ => bound) a b c
    hab hac hbc (fun _ => hAB) (fun _ => hAC) (fun _ => hBC)
  exact hsafe ()

end EFXExcessFour

#print axioms EFXExcessFour.indexed_safe_menu_reassignment
#print axioms EFXExcessFour.indexed_menu_reassignment_with_exceptions
