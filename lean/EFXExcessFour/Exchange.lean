module

public import EFXExcessFour.Maximal

/-!
# Physical allocation invariant for labelled exchanges

Old bundles are assigned through an injective owner map. Fresh-good blocks are
pairwise disjoint and disjoint from every old bundle. Any subsets of these
boxes remain a valid partial allocation. This is the inventory obligation
behind old-envy and distinct-free-label champion exchanges.
-/

@[expose] public section

namespace EFXExcessFour

theorem disjoint_labelled_exchange {Agent Good : Type*} [DecidableEq Good]
    (X Y fresh : Allocation Agent Good) (owner : Agent → Agent)
    (howner : Function.Injective owner)
    (hX : DisjointBundles X) (hfresh : DisjointBundles fresh)
    (holdfresh : ∀ i j, Disjoint (fresh i) (X j))
    (hboxes : ∀ i, Y i ⊆ X (owner i) ∪ fresh i) : DisjointBundles Y := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro g hgi hgj
  have hi := Finset.mem_union.mp (hboxes i hgi)
  have hj := Finset.mem_union.mp (hboxes j hgj)
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Finset.disjoint_left.mp (hX (fun heq => hij (howner heq))) hi hj
  · exact Finset.disjoint_left.mp (holdfresh j (owner i)) hj hi
  · exact Finset.disjoint_left.mp (holdfresh i (owner j)) hi hj
  · exact Finset.disjoint_left.mp (hfresh hij) hi hj

/-- A safe exchange strictly improving some agent and weakly improving all
others contradicts the selected lexicographic maximum. -/
theorem labelled_exchange_contradiction {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X Y fresh : Allocation (Fin n) Good)
    (owner : Fin n → Fin n) (howner : Function.Injective owner)
    (hX : DisjointBundles X) (hmax : LexMaximal v X)
    (hfresh : DisjointBundles fresh)
    (holdfresh : ∀ i j, Disjoint (fresh i) (X j))
    (hboxes : ∀ i, Y i ⊆ X (owner i) ∪ fresh i)
    (hsafe : ∀ j, DeletionSafe v (fun i => value v i (X i)) (Y j))
    (hweak : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hstrict : ∃ i, value v i (X i) < value v i (Y i)) : False := by
  apply hmax Y
    (disjoint_labelled_exchange X Y fresh owner howner hX hfresh holdfresh hboxes)
    (efx_of_safe_targets v Y _ hsafe hweak)
  exact lex_improves_of_pareto hweak hstrict

/-- Assigning distinct free labels to rows gives disjoint fresh singleton blocks. -/
theorem distinct_free_labels {Agent Good : Type*}
    (label : Agent → Good) (hlabel : Function.Injective label) :
    DisjointBundles (fun i => {label i}) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro g hgi hgj
  have heq : label i = label j :=
    (Finset.mem_singleton.mp hgi).symm.trans (Finset.mem_singleton.mp hgj)
  exact hij (hlabel heq)

theorem free_label_disjoint {Agent Good : Type*}
    (X : Allocation Agent Good) (g : Good) (hg : Free X g) (j : Agent) :
    Disjoint ({g} : Finset Good) (X j) := by
  apply Finset.disjoint_left.mpr
  intro z hz hzj
  have hzg := Finset.mem_singleton.mp hz
  subst z
  exact hg j hzj

end EFXExcessFour

#print axioms EFXExcessFour.labelled_exchange_contradiction
