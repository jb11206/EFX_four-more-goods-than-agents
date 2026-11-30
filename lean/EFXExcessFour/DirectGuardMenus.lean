module

public import EFXExcessFour.NondeadPairs

/-!
# Two old paths and a directly reassigned singleton row

The old singleton at the direct row is released and may be discarded. The
partial-allocation construction does not claim preservation of that good.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem two_paths_direct_singleton_menu
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q w j : Fin n) (rho : Good) (hj : X j = {rho})
    (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pb : SimpleDirectedPath (Envy v X) profile.b w right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (hjLeft : j ∉ left) (hjRight : j ∉ right)
    (A B D C : Finset Good)
    (hsub : ∀ k : Fin 4, (![A, B, D, C] k) ⊆ profile.core ∪ {rho})
    (hdisjoint : ∀ k l : Fin 4, k ≠ l →
      Disjoint (![A, B, D, C] k) (![A, B, D, C] l))
    (hsafe : ∀ k : Fin 4, DeletionSafe v (fun i => value v i (X i)) (![A, B, D, C] k))
    (haccept : ∀ k : Fin 4,
      AcceptsIndexed v (![q, w, j, profile.c] k) (![A, B, D, C] k) ![A, B, D, C]) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      Y q = A ∧ Y w = B ∧ Y j = D ∧ Y profile.c = C ∧
      (∀ i, i ≠ q → i ≠ w → i ≠ j → i ≠ profile.c →
        value v i (X i) ≤ value v i (Y i)) := by
  classical
  obtain ⟨_, _, hjc⟩ := profile.singleton_owner_distinct j rho hj
  have hcLeft : profile.c ∉ left := simple_path_avoids_distinct_source pa hcSource profile.ac
  have hcRight : profile.c ∉ right := simple_path_avoids_distinct_source pb hcSource profile.bc
  obtain ⟨perm, hpq, hpw, hedgeL, hedgeR, hfix⟩ := disjoint_path_permutation pa pb hpaths
  have hpj : perm j = j := hfix j hjLeft hjRight
  have hpc : perm profile.c = profile.c := hfix profile.c hcLeft hcRight
  have hqw : q ≠ w := by
    intro heq
    exact hpaths w (heq ▸ pa.finish_mem) pb.finish_mem
  have hqj : q ≠ j := fun h => hjLeft (h ▸ pa.finish_mem)
  have hqc : q ≠ profile.c := fun h => hcLeft (h ▸ pa.finish_mem)
  have hwj : w ≠ j := fun h => hjRight (h ▸ pb.finish_mem)
  have hwc : w ≠ profile.c := fun h => hcRight (h ▸ pb.finish_mem)
  let slot : Fin 4 → Fin n := ![q, w, j, profile.c]
  let blocks : Fin 4 → Finset Good := ![A, B, D, C]
  have hslot : Function.Injective slot := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {rho} := by
    rw [releasedGoods_indexed, biUnion_fin_four]
    change pool X ∪ (X (perm q) ∪ X (perm w) ∪ X (perm j) ∪ X (perm profile.c)) = _
    rw [hpq, hpw, hpj, hpc, hj, profile.pool_eq, profile.core_eq_old_pairs]
    ext g
    simp only [Finset.mem_union, Finset.mem_singleton]
    tauto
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
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hiq).le
    · by_cases hiR : i ∈ right
      · exact (hedgeR i hiR hiw).le
      · rw [hfix i hiL hiR]
  obtain ⟨Y, hYd, hYe, _, hrows, hretained⟩ := indexed_safe_menu_reassignment
    v hv X hXd p profile perm slot hslot (profile.core ∪ {rho}) hinventory
    blocks hsub hdisjoint hreleased hsafe haccept hfloor
  refine ⟨Y, hYd, hYe, hrows 0, hrows 1, hrows 2, hrows 3, ?_⟩
  intro i hiq hiw hij hic
  have hi : ¬ ∃ k, slot k = i := by
    rintro ⟨k, hk⟩
    fin_cases k <;> simp_all [slot]
  rw [hretained i hi]
  exact hfloor i hi

end EFXExcessFour

#print axioms EFXExcessFour.two_paths_direct_singleton_menu
