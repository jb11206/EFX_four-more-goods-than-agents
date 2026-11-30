module

public import EFXExcessFour.Inventory
public import EFXExcessFour.Maximal

/-!
# Simultaneous physical reassignment

A permutation moves the old bundles. A finite set of rows then replaces its
permuted bundles by new blocks made from exactly the released goods and the
old pool. This interface supports several disjoint path shifts at once.
-/

@[expose] public section

namespace EFXExcessFour

def reassign {Agent Good : Type*} [DecidableEq Agent]
    (X : Allocation Agent Good) (σ : Equiv.Perm Agent)
    (rows : Finset Agent) (newBlocks : Allocation Agent Good) : Allocation Agent Good :=
  fun i => if i ∈ rows then newBlocks i else X (σ i)

def releasedGoods {Agent Good : Type*} [Fintype Agent] [Fintype Good] [DecidableEq Good]
    (X : Allocation Agent Good) (σ : Equiv.Perm Agent) (rows : Finset Agent) : Finset Good :=
  pool X ∪ rows.biUnion (fun i => X (σ i))

@[simp] theorem reassign_changed {Agent Good : Type*} [DecidableEq Agent]
    (X : Allocation Agent Good) (σ : Equiv.Perm Agent)
    (rows : Finset Agent) (newBlocks : Allocation Agent Good) (i : Agent) (hi : i ∈ rows) :
    reassign X σ rows newBlocks i = newBlocks i := by simp [reassign, hi]

@[simp] theorem reassign_retained {Agent Good : Type*} [DecidableEq Agent]
    (X : Allocation Agent Good) (σ : Equiv.Perm Agent)
    (rows : Finset Agent) (newBlocks : Allocation Agent Good) (i : Agent) (hi : i ∉ rows) :
    reassign X σ rows newBlocks i = X (σ i) := by simp [reassign, hi]

theorem released_disjoint_retained {Agent Good : Type*}
    [Fintype Agent] [Fintype Good] [DecidableEq Good]
    (X : Allocation Agent Good) (hXd : DisjointBundles X)
    (σ : Equiv.Perm Agent) (rows : Finset Agent) (j : Agent) (hj : j ∉ rows) :
    Disjoint (releasedGoods X σ rows) (X (σ j)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro g hg hgj
  rcases Finset.mem_union.mp hg with hpool | hreleased
  · exact (mem_pool X g).mp hpool (σ j) hgj
  · obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.mp hreleased
    have hkj : σ k ≠ σ j := by
      intro h
      exact hj (σ.injective h ▸ hk)
    exact Finset.disjoint_left.mp (hXd hkj) hgk hgj

/-- Disjoint new blocks taken from the true released inventory preserve
physical disjointness, independently of the lengths of any shifted paths. -/
theorem reassign_disjoint {Agent Good : Type*}
    [Fintype Agent] [Fintype Good] [DecidableEq Agent] [DecidableEq Good]
    (X : Allocation Agent Good) (hXd : DisjointBundles X)
    (σ : Equiv.Perm Agent) (rows : Finset Agent) (newBlocks : Allocation Agent Good)
    (hnew : ∀ i, i ∈ rows → newBlocks i ⊆ releasedGoods X σ rows)
    (hpairwise : ∀ i, i ∈ rows → ∀ j, j ∈ rows → i ≠ j →
      Disjoint (newBlocks i) (newBlocks j)) :
    DisjointBundles (reassign X σ rows newBlocks) := by
  intro i j hij
  by_cases hi : i ∈ rows
  · rw [reassign_changed X σ rows newBlocks i hi]
    by_cases hj : j ∈ rows
    · rw [reassign_changed X σ rows newBlocks j hj]
      exact hpairwise i hi j hj hij
    · rw [reassign_retained X σ rows newBlocks j hj]
      exact (released_disjoint_retained X hXd σ rows j hj).mono_left (hnew i hi)
  · rw [reassign_retained X σ rows newBlocks i hi]
    by_cases hj : j ∈ rows
    · rw [reassign_changed X σ rows newBlocks j hj]
      exact ((released_disjoint_retained X hXd σ rows i hi).mono_left (hnew j hj)).symm
    · rw [reassign_retained X σ rows newBlocks j hj]
      exact hXd (fun h => hij (σ.injective h))

/-- Covering the released inventory covers every good in the entire problem,
including old singletons that lie outside all the changed paths. -/
theorem reassign_complete {Agent Good : Type*}
    [Fintype Agent] [Fintype Good] [DecidableEq Agent] [DecidableEq Good]
    (X : Allocation Agent Good) (σ : Equiv.Perm Agent)
    (rows : Finset Agent) (newBlocks : Allocation Agent Good)
    (hcover : releasedGoods X σ rows ⊆ rows.biUnion newBlocks) :
    Complete (reassign X σ rows newBlocks) := by
  classical
  have hput : ∀ g, g ∈ releasedGoods X σ rows →
      ∃ i, g ∈ reassign X σ rows newBlocks i := by
    intro g hg
    obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp (hcover hg)
    exact ⟨i, by simpa only [reassign_changed X σ rows newBlocks i hi] using hgi⟩
  intro g
  by_cases hfree : Free X g
  · exact hput g (Finset.mem_union_left _ ((mem_pool X g).mpr hfree))
  · obtain ⟨j, hgj⟩ : ∃ j, g ∈ X j := by
      unfold Free at hfree
      push Not at hfree
      exact hfree
    by_cases hrow : σ.symm j ∈ rows
    · apply hput g
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨σ.symm j, hrow, by simpa using hgj⟩
    · exact ⟨σ.symm j, by simpa [reassign, hrow] using hgj⟩

/-- EFX after a simultaneous exchange. Only the explicitly exceptional
observers require new deletion checks; all other observers use the old
utility floors, and old retained targets use the original EFX inequalities. -/
theorem reassign_efx_with_exceptions {Agent Good : Type*}
    [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good) (hXe : EFX v X)
    (σ : Equiv.Perm Agent) (rows exceptions : Finset Agent)
    (newBlocks : Allocation Agent Good)
    (hfloor : ∀ i, i ∉ exceptions →
      value v i (X i) ≤ value v i (reassign X σ rows newBlocks i))
    (hsafe : ∀ i, i ∉ exceptions → ∀ j, j ∈ rows →
      ∀ g ∈ newBlocks j, value v i ((newBlocks j).erase g) ≤ value v i (X i))
    (hexception : ∀ i, i ∈ exceptions → ∀ j g,
      g ∈ reassign X σ rows newBlocks j →
      value v i ((reassign X σ rows newBlocks j).erase g) ≤
        value v i (reassign X σ rows newBlocks i)) :
    EFX v (reassign X σ rows newBlocks) := by
  intro i j g hg
  by_cases hi : i ∈ exceptions
  · exact hexception i hi j g hg
  · apply le_trans _ (hfloor i hi)
    by_cases hj : j ∈ rows
    · rw [reassign_changed X σ rows newBlocks j hj] at hg ⊢
      exact hsafe i hi j hj g hg
    · rw [reassign_retained X σ rows newBlocks j hj] at hg ⊢
      exact hXe i (σ j) g hg

end EFXExcessFour

#print axioms EFXExcessFour.reassign_disjoint
#print axioms EFXExcessFour.reassign_complete
#print axioms EFXExcessFour.reassign_efx_with_exceptions
