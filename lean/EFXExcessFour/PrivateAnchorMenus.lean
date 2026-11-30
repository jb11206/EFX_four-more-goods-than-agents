module

public import EFXExcessFour.NondeadPairs
public import EFXExcessFour.IndexedMenus

/-! Four exceptional rows after two source paths and a detached private suffix. -/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem three_paths_private_four_menu_completion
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
    (hsafe : ∀ i, i ≠ q → i ≠ w → i ≠ j → i ≠ profile.c →
      ∀ k : Fin 4, ∀ g ∈ (![A, B, D, C] k),
        value v i ((![A, B, D, C] k).erase g) ≤ value v i (X i))
    (haccept : ∀ k : Fin 4,
      AcceptsIndexed v (![q, w, j, profile.c] k) (![A, B, D, C] k) ![A, B, D, C]) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨_, _, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hcL : profile.c ∉ left := simple_path_avoids_distinct_source pa hcSource profile.ac
  have hcM : profile.c ∉ middle := simple_path_avoids_distinct_source pb hcSource profile.bc
  have hcR : profile.c ∉ right := simple_path_avoids_distinct_source pe hcSource hec
  obtain ⟨perm, hpq, hpw, hpj, hedgeL, hedgeM, hedgeR, hfix⟩ :=
    disjoint_three_path_permutation pa pb pe hab hae hbe
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcM hcR
  have hqw : q ≠ w := by
    intro heq
    exact hab w (heq ▸ pa.finish_mem) pb.finish_mem
  have hqj : q ≠ j := by
    intro heq
    exact hae j (heq ▸ pa.finish_mem) pe.finish_mem
  have hwj : w ≠ j := by
    intro heq
    exact hbe j (heq ▸ pb.finish_mem) pe.finish_mem
  have hqc : q ≠ profile.c := fun h => hcL (h ▸ pa.finish_mem)
  have hwc : w ≠ profile.c := fun h => hcM (h ▸ pb.finish_mem)
  have hjc : j ≠ profile.c := fun h => hcR (h ▸ pe.finish_mem)
  let slot : Fin 4 → Fin n := ![q, w, j, profile.c]
  let blocks : Fin 4 → Finset Good := ![A, B, D, C]
  have hslot : Function.Injective slot := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {rho} := by
    rw [releasedGoods_indexed, biUnion_fin_four]
    change pool X ∪ (X (perm q) ∪ X (perm w) ∪ X (perm j) ∪ X (perm profile.c)) = _
    rw [hpq, hpw, hpj, hpc, hentry, profile.pool_eq, profile.core_eq_old_pairs]
    ext g
    simp only [Finset.mem_union, Finset.mem_singleton]
    tauto
  have hcover : Finset.univ.biUnion blocks = profile.core ∪ {rho} := by
    rw [biUnion_fin_four]
    change A ∪ B ∪ D ∪ C = _
    exact hpartition
  have hsub : ∀ k, blocks k ⊆ profile.core ∪ {rho} := by
    intro k g hg
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  have hreleased : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c →
      ∃ k, perm (slot k) = s := by
    intro s hs
    rcases hs with hsa | hsb | hsc
    · exact ⟨0, hpq.trans hsa.symm⟩
    · exact ⟨1, hpw.trans hsb.symm⟩
    · exact ⟨3, hpc.trans hsc.symm⟩
  have hfloor : ∀ i, (¬ ∃ k, slot k = i) → value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hi
    have hiq : i ≠ q := fun h => hi ⟨0, h.symm⟩
    have hiw : i ≠ w := fun h => hi ⟨1, h.symm⟩
    have hij : i ≠ j := fun h => hi ⟨2, h.symm⟩
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hiq).le
    · by_cases hiM : i ∈ middle
      · exact (hedgeM i hiM hiw).le
      · by_cases hiR : i ∈ right
        · exact (hedgeR i hiR hij).le
        · rw [hfix i hiL hiM hiR]
  have hsafe' : ∀ i, (¬ ∃ k, slot k = i) → ∀ k g, g ∈ blocks k →
      value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i hi
    exact hsafe i (fun h => hi ⟨0, h.symm⟩) (fun h => hi ⟨1, h.symm⟩)
      (fun h => hi ⟨2, h.symm⟩) (fun h => hi ⟨3, h.symm⟩)
  obtain ⟨Y, hYd, hYe, hcomplete, _, _⟩ := indexed_menu_reassignment_with_exceptions
    v hv X hXd p profile perm slot hslot (profile.core ∪ {rho}) hinventory blocks
    hsub hdisjoint hreleased hsafe' haccept hfloor
  exact ⟨Y, hYd, hcomplete hcover.symm.le, hYe⟩

theorem private_small_block_old_safe
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (rho : Good) (hprivate : ∀ i, i ≠ profile.c → v i rho ≤ value v i (X i))
    (D : Finset Good) (hD : D ⊆ profile.core ∪ {rho}) (hDc : D.card ≤ 2)
    (i : Fin n) (hic : i ≠ profile.c) :
    ∀ g ∈ D, value v i (D.erase g) ≤ value v i (X i) := by
  apply deletion_bound_card_le_two v i D (value v i (X i))
    (value_nonnegative v (positive_nonnegative v hv) i (X i)) hDc
  intro g hg
  rcases Finset.mem_union.mp (hD hg) with hgK | hgR
  · exact profile.core_individual_bound v hv hXd hXe hmax i g hgK
  · have heq := Finset.mem_singleton.mp hgR
    subst g
    exact hprivate i hic

theorem private_four_small_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q w entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (he : Relation.ReflTransGen (Envy v X) entry j)
    (hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q)
    (hnotAj : ¬ Relation.ReflTransGen (Envy v X) profile.a j)
    (hnotBj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hprivate : ∀ i, i ≠ profile.c → v i rho ≤ value v i (X i))
    (A B D C : Finset Good)
    (hpartition : A ∪ B ∪ D ∪ C = profile.core ∪ {rho})
    (hdisjoint : ∀ k l : Fin 4, k ≠ l →
      Disjoint (![A, B, D, C] k) (![A, B, D, C] l))
    (hcard : ∀ k : Fin 4, (![A, B, D, C] k).card ≤ 2)
    (hcover : ∀ k : Fin 4, ∀ g ∈ profile.core ∪ {rho},
      v (![q, w, j, profile.c] k) g ≤ value v (![q, w, j, profile.c] k) (![A, B, D, C] k)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hq
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hw
  obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) he
  have hab : ∀ i, i ∈ left → i ∈ middle → False :=
    fun i hi hj => simple_paths_disjoint_of_unreachable pb pa hnotBq i hj hi
  have hae := simple_paths_disjoint_of_unreachable pa pe hnotAj
  have hbe := simple_paths_disjoint_of_unreachable pb pe hnotBj
  let blocks : Fin 4 → Finset Good := ![A, B, D, C]
  have hsub : ∀ k, blocks k ⊆ profile.core ∪ {rho} := by
    have hcover' : Finset.univ.biUnion blocks = profile.core ∪ {rho} := by
      rw [biUnion_fin_four]
      exact hpartition
    intro k g hg
    rw [← hcover']
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  apply three_paths_private_four_menu_completion v (positive_nonnegative v hv) X hXd p profile
    hcSource q w entry j rho hentry left middle right pa pb pe hab hae hbe
    A B D C hpartition hdisjoint
  · intro i _ _ _ hic k
    exact private_small_block_old_safe v hv X hXd hXe hmax p profile rho hprivate
      (blocks k) (hsub k) (hcard k) i hic
  · intro k
    apply accepts_indexed_of_small_tails v (positive_nonnegative v hv) blocks
      (profile.core ∪ {rho}) (fun l => Or.inr ⟨hcard l, hsub l⟩)
      (![q, w, j, profile.c] k) (blocks k)
    exact hcover k

end EFXExcessFour

#print axioms EFXExcessFour.three_paths_private_four_menu_completion
#print axioms EFXExcessFour.private_four_small_menu_completion
