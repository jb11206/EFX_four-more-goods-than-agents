module

public import EFXExcessFour.ForkCompletion
public import EFXExcessFour.IndexedMenus

/-!
# An origin path and a detached singleton suffix

Both paths are actual old-envy paths. Their endpoint rows and the other two
pair owners receive four specified blocks. The original path may have zero
edges; the detached suffix releases one actual old singleton. Every other
path row receives its strict old-envy successor.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem two_paths_four_row_menu
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (entry w t : Fin n) (rho : Good) (hentry : X entry = {rho})
    (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a w left)
    (pe : SimpleDirectedPath (Envy v X) entry t right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (A D B C : Finset Good)
    (hsub : ∀ j : Fin 4, (![A, D, B, C] j) ⊆ profile.core ∪ {rho})
    (hdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![A, D, B, C] i) (![A, D, B, C] j))
    (hsafe : ∀ j : Fin 4, DeletionSafe v (fun i => value v i (X i)) (![A, D, B, C] j))
    (haccept : ∀ j : Fin 4,
      AcceptsIndexed v (![w, t, profile.b, profile.c] j) (![A, D, B, C] j) ![A, D, B, C]) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (profile.core ∪ {rho} ⊆ A ∪ D ∪ B ∪ C → Complete Y) ∧
      Y w = A ∧ Y t = D ∧ Y profile.b = B ∧ Y profile.c = C ∧
      (∀ i, i ≠ w → i ≠ t → i ≠ profile.b → i ≠ profile.c →
        value v i (X i) ≤ value v i (Y i)) ∧
      (∀ i, i ∈ left → i ≠ w → value v i (X i) < value v i (Y i)) ∧
      (∀ i, i ∈ right → i ≠ t → value v i (X i) < value v i (Y i)) := by
  classical
  obtain ⟨_, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hbL : profile.b ∉ left :=
    simple_path_avoids_distinct_source pa hbSource profile.ab
  have hcL : profile.c ∉ left :=
    simple_path_avoids_distinct_source pa hcSource profile.ac
  have hbR : profile.b ∉ right :=
    simple_path_avoids_distinct_source pe hbSource heb
  have hcR : profile.c ∉ right :=
    simple_path_avoids_distinct_source pe hcSource hec
  obtain ⟨perm, hpw, hpt, hedgeL, hedgeR, hfix⟩ := disjoint_path_permutation pa pe hpaths
  have hpb : perm profile.b = profile.b := hfix profile.b hbL hbR
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcR
  have hwt : w ≠ t := by
    intro heq
    exact hpaths t (heq ▸ pa.finish_mem) pe.finish_mem
  have hwb : w ≠ profile.b := fun h => hbL (h ▸ pa.finish_mem)
  have hwc : w ≠ profile.c := fun h => hcL (h ▸ pa.finish_mem)
  have htb : t ≠ profile.b := fun h => hbR (h ▸ pe.finish_mem)
  have htc : t ≠ profile.c := fun h => hcR (h ▸ pe.finish_mem)
  let slot : Fin 4 → Fin n := ![w, t, profile.b, profile.c]
  let blocks : Fin 4 → Finset Good := ![A, D, B, C]
  have hslot : Function.Injective slot := by
    intro i j hij
    have hbc := profile.bc
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {rho} := by
    rw [releasedGoods_indexed, biUnion_fin_four]
    change pool X ∪ (X (perm w) ∪ X (perm t) ∪
      X (perm profile.b) ∪ X (perm profile.c)) = profile.core ∪ {rho}
    rw [hpw, hpt, hpb, hpc, hentry, profile.pool_eq, profile.core_eq_old_pairs]
    ext g
    simp only [Finset.mem_union, Finset.mem_singleton]
    tauto
  have hreleased : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c →
      ∃ j, perm (slot j) = s := by
    intro s hs
    rcases hs with hsa | hsb | hsc
    · exact ⟨0, hpw.trans hsa.symm⟩
    · exact ⟨2, hpb.trans hsb.symm⟩
    · exact ⟨3, hpc.trans hsc.symm⟩
  have hnoSlot : ∀ i, i ≠ w → i ≠ t → i ≠ profile.b → i ≠ profile.c →
      ¬ ∃ j, slot j = i := by
    intro i hiw hit hib hic ⟨j, hj⟩
    fin_cases j <;> simp_all [slot]
  have hfloor : ∀ i, (¬ ∃ j, slot j = i) → value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hi
    have hiw : i ≠ w := fun h => hi ⟨0, h.symm⟩
    have hit : i ≠ t := fun h => hi ⟨1, h.symm⟩
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hiw).le
    · by_cases hiR : i ∈ right
      · exact (hedgeR i hiR hit).le
      · rw [hfix i hiL hiR]
  obtain ⟨Y, hYd, hYe, hcomplete, hslots, hretained⟩ :=
    indexed_safe_menu_reassignment v hv X hXd p profile perm slot hslot
      (profile.core ∪ {rho}) hinventory blocks hsub hdisjoint hreleased hsafe haccept hfloor
  have hrow : ∀ i, i ≠ w → i ≠ t → i ≠ profile.b → i ≠ profile.c → Y i = X (perm i) := by
    intro i hiw hit hib hic
    exact hretained i (hnoSlot i hiw hit hib hic)
  refine ⟨Y, hYd, hYe, ?_, hslots 0, hslots 1, hslots 2, hslots 3, ?_, ?_, ?_⟩
  · intro hcover
    apply hcomplete
    rw [biUnion_fin_four]
    change profile.core ∪ {rho} ⊆ A ∪ D ∪ B ∪ C
    exact hcover
  · intro i hiw hit hib hic
    rw [hrow i hiw hit hib hic]
    exact hfloor i (hnoSlot i hiw hit hib hic)
  · intro i hiL hiw
    have hit : i ≠ t := fun h => hpaths t (h ▸ hiL) pe.finish_mem
    have hib : i ≠ profile.b := fun h => hbL (h ▸ hiL)
    have hic : i ≠ profile.c := fun h => hcL (h ▸ hiL)
    rw [hrow i hiw hit hib hic]
    exact hedgeL i hiL hiw
  · intro i hiR hit
    have hiw : i ≠ w := fun h => hpaths w pa.finish_mem (h ▸ hiR)
    have hib : i ≠ profile.b := fun h => hbR (h ▸ hiR)
    have hic : i ≠ profile.c := fun h => hcR (h ▸ hiR)
    rw [hrow i hiw hit hib hic]
    exact hedgeR i hiR hit

/-- Priority is checked against the original allocation. Either endpoint
or any interior path row may supply the strict gain protecting later losses. -/
theorem two_paths_four_row_priority_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hmax : LexMaximal v X)
    (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (entry w t : Fin n) (rho : Good) (hentry : X entry = {rho})
    (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a w left)
    (pe : SimpleDirectedPath (Envy v X) entry t right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (A D B C : Finset Good)
    (hsub : ∀ j : Fin 4, (![A, D, B, C] j) ⊆ profile.core ∪ {rho})
    (hdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![A, D, B, C] i) (![A, D, B, C] j))
    (hsafe : ∀ j : Fin 4, DeletionSafe v (fun i => value v i (X i)) (![A, D, B, C] j))
    (haccept : ∀ j : Fin 4,
      AcceptsIndexed v (![w, t, profile.b, profile.c] j) (![A, D, B, C] j) ![A, D, B, C])
    (gain : Fin n)
    (hpriorW : w < gain → value v w (X w) ≤ value v w A)
    (hpriorT : t < gain → value v t (X t) ≤ value v t D)
    (hpriorB : profile.b < gain → value v profile.b (X profile.b) ≤ value v profile.b B)
    (hpriorC : profile.c < gain → value v profile.c (X profile.c) ≤ value v profile.c C)
    (hgain : (gain = w ∧ value v w (X w) < value v w A) ∨
      (gain = t ∧ value v t (X t) < value v t D) ∨
      (gain ∈ left ∧ gain ≠ w) ∨ (gain ∈ right ∧ gain ≠ t)) : False := by
  obtain ⟨Y, hYd, hYe, _, hYw, hYt, hYb, hYc, hfloor, hleft, hright⟩ :=
    two_paths_four_row_menu v hv X hXd p profile hbSource hcSource entry w t rho hentry
      left right pa pe hpaths A D B C hsub hdisjoint hsafe haccept
  have hearly : ∀ i, i < gain → value v i (X i) ≤ value v i (Y i) := by
    intro i hi
    by_cases hiw : i = w
    · subst i
      simpa only [hYw] using hpriorW hi
    · by_cases hit : i = t
      · subst i
        simpa only [hYt] using hpriorT hi
      · by_cases hib : i = profile.b
        · subst i
          simpa only [hYb] using hpriorB hi
        · by_cases hic : i = profile.c
          · subst i
            simpa only [hYc] using hpriorC hi
          · exact hfloor i hiw hit hib hic
  have hstrict : value v gain (X gain) < value v gain (Y gain) := by
    rcases hgain with ⟨hgw, hw⟩ | ⟨hgt, ht⟩ | ⟨hl, hlne⟩ | ⟨hr, hrne⟩
    · subst gain
      simpa only [hYw] using hw
    · subst gain
      simpa only [hYt] using ht
    · exact hleft gain hl hlne
    · exact hright gain hr hrne
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses gain hearly hstrict)

end EFXExcessFour

#print axioms EFXExcessFour.two_paths_four_row_menu
#print axioms EFXExcessFour.two_paths_four_row_priority_contradiction
