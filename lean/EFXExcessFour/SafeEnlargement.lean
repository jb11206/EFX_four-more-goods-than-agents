module

public import EFXExcessFour.Endgame

/-! Filling the unique remaining physical good by an actual safe enlargement. -/

@[expose] public section

namespace EFXExcessFour

theorem complete_by_safe_enlargement
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (hYd : DisjointBundles Y) (hYe : EFX v Y)
    (g : Good) (hg : Free Y g)
    (hcover : ∀ f, f = g ∨ ∃ i, f ∈ Y i)
    (owner : Agent) (D : Finset Good)
    (hretain : Y owner ⊆ D) (hstock : D ⊆ Y owner ∪ {g}) (hgD : g ∈ D)
    (hsafe : DeletionSafe v (fun i => value v i (Y i)) D) :
    ∃ Z : Allocation Agent Good, DisjointBundles Z ∧ Complete Z ∧ EFX v Z := by
  have hfresh : ∀ i, i ≠ owner → Disjoint D (Y i) := by
    intro i hio
    apply Finset.disjoint_left.mpr
    intro f hf hfY
    rcases Finset.mem_union.mp (hstock hf) with hfOld | hfG
    · exact Finset.disjoint_left.mp (hYd hio) hfY hfOld
    · have heq := Finset.mem_singleton.mp hfG
      subst f
      exact hg i hfY
  have hZd := disjoint_update Y hYd owner D hfresh
  have hZe := efx_update v Y hYe owner D hsafe (value_mono v hv owner hretain)
  refine ⟨Function.update Y owner D, hZd, ?_, hZe⟩
  intro f
  rcases hcover f with hfg | ⟨i, hfi⟩
  · subst f
    exact ⟨owner, by simpa using hgD⟩
  · by_cases hio : i = owner
    · subst i
      exact ⟨owner, by simpa using hretain hfi⟩
    · exact ⟨i, by simpa only [Function.update_of_ne hio] using hfi⟩

theorem complete_by_pairing_free_good
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (hYd : DisjointBundles Y) (hYe : EFX v Y)
    (g : Good) (hg : Free Y g) (hcover : ∀ f, f = g ∨ ∃ i, f ∈ Y i)
    (owner : Agent) (z : Good) (howner : Y owner = {z})
    (hzSafe : ∀ i, v i z ≤ value v i (Y i)) (hgSafe : ∀ i, v i g ≤ value v i (Y i)) :
    ∃ Z : Allocation Agent Good, DisjointBundles Z ∧ Complete Z ∧ EFX v Z := by
  apply complete_by_safe_enlargement v hv Y hYd hYe g hg hcover owner {z, g}
  · rw [howner]
    exact Finset.singleton_subset_iff.mpr (by simp)
  · rw [howner]
    intro f hf
    simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] using hf
  · simp
  · exact pair_safe v _ z g (fun i => value_nonnegative v hv i (Y i)) hzSafe hgSafe

theorem complete_by_residual_triple
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (hYd : DisjointBundles Y) (hYe : EFX v Y)
    (g : Good) (hg : Free Y g) (hcover : ∀ f, f = g ∨ ∃ i, f ∈ Y i)
    (owner : Agent) (K : Finset Good) (hKcard : K.card = 3)
    (hsplit : Y owner ∪ {g} = K)
    (hpair : ∀ i, ∀ P ⊆ K, P.card = 2 → value v i P ≤ value v i (Y i)) :
    ∃ Z : Allocation Agent Good, DisjointBundles Z ∧ Complete Z ∧ EFX v Z := by
  refine complete_by_safe_enlargement v hv Y hYd hYe g hg hcover owner K
    ?_ hsplit.symm.le ?_ ?_
  · rw [← hsplit]
    exact Finset.subset_union_left
  · rw [← hsplit]
    simp
  · intro i f hf
    exact hpair i (K.erase f) (Finset.erase_subset f K)
      (by rw [Finset.card_erase_of_mem hf, hKcard])

end EFXExcessFour

#print axioms EFXExcessFour.complete_by_safe_enlargement
#print axioms EFXExcessFour.complete_by_pairing_free_good
#print axioms EFXExcessFour.complete_by_residual_triple
