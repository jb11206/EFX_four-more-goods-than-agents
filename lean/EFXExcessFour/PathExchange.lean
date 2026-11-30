module

public import EFXExcessFour.Cycles
public import EFXExcessFour.Exchange

/-!
# A safe champion exchange along an arbitrary directed path

This constructs the physical reassignment used in a one-labelled-edge cycle.
It works for every finite simple path, including a zero-edge path, and for any
current partial EFX allocation. No maximality, genericity, or positivity is
needed to construct the exchange itself.
-/

@[expose] public section

namespace EFXExcessFour

/-- Permuting old physical bundles and replacing exactly one by a safe part
of its assigned old bundle plus one free good preserves disjointness and all
old deletion-safety bounds. No utility-gain assumption is needed here. -/
theorem permuted_replacement_valid
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good)
    (hXd : DisjointBundles X) (hXe : EFX v X)
    (g : Good) (hg : Free X g) (perm : Equiv.Perm Agent)
    (receiver : Agent) (D : Finset Good)
    (hsubset : D ⊆ X (perm receiver) ∪ {g})
    (hsafe : DeletionSafe v (fun i => value v i (X i)) D) :
    DisjointBundles (Function.update (fun i => X (perm i)) receiver D) ∧
      ∀ j, DeletionSafe v (fun i => value v i (X i))
        (Function.update (fun i => X (perm i)) receiver D j) := by
  classical
  let Y : Allocation Agent Good := Function.update (fun i => X (perm i)) receiver D
  let fresh : Allocation Agent Good := fun i => if i = receiver then {g} else ∅
  have hfresh : DisjointBundles fresh := by
    intro i j hij
    by_cases hi : i = receiver
    · subst i
      have hj : j ≠ receiver := Ne.symm hij
      simp [fresh, hj]
    · simp [fresh, hi]
  have holdfresh : ∀ i j, Disjoint (fresh i) (X j) := by
    intro i j
    by_cases hi : i = receiver
    · simpa [fresh, hi] using free_label_disjoint X g hg j
    · simp [fresh, hi]
  have hboxes : ∀ i, Y i ⊆ X (perm i) ∪ fresh i := by
    intro i
    by_cases hi : i = receiver
    · subst i
      simpa [Y, fresh] using hsubset
    · simp [Y, fresh, hi]
  refine ⟨disjoint_labelled_exchange X Y fresh perm perm.injective hXd
    hfresh holdfresh hboxes, ?_⟩
  intro j
  by_cases hj : j = receiver
  · subst j
    simpa using hsafe
  · simpa [Function.update_of_ne hj] using old_bundle_safe v X hXe (perm j)

/-- Shift every nonterminal path row to its successor's old bundle and give
the last row a deletion-safe preferred subset of the starting bundle plus a
free physical good. All path rows strictly improve and all other rows retain
their old bundles. -/
theorem safe_champion_path_exchange
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good)
    (hXd : DisjointBundles X) (hXe : EFX v X)
    (g : Good) (hg : Free X g)
    {start finish : Agent} {vertices : List Agent}
    (path : SimpleDirectedPath (Envy v X) start finish vertices)
    (D : Finset Good)
    (hsubset : D ⊆ X start ∪ {g})
    (hsafe : DeletionSafe v (fun i => value v i (X i)) D)
    (hgain : value v finish (X finish) < value v finish D) :
    ∃ Y : Allocation Agent Good,
      DisjointBundles Y ∧ EFX v Y ∧
      (∀ i, value v i (X i) ≤ value v i (Y i)) ∧
      (∀ i, i ∈ vertices → value v i (X i) < value v i (Y i)) ∧
      (∀ i, i ∉ vertices → Y i = X i) := by
  classical
  let perm : Equiv.Perm Agent := vertices.formPerm
  let Y : Allocation Agent Good := Function.update (fun i => X (perm i)) finish D
  let fresh : Allocation Agent Good := fun i => if i = finish then {g} else ∅
  have hfresh : DisjointBundles fresh := by
    intro i j hij
    by_cases hi : i = finish
    · subst i
      have hj : j ≠ finish := Ne.symm hij
      simp [fresh, hj]
    · simp [fresh, hi]
  have holdfresh : ∀ i j, Disjoint (fresh i) (X j) := by
    intro i j
    by_cases hi : i = finish
    · simpa [fresh, hi] using free_label_disjoint X g hg j
    · simp [fresh, hi]
  have hboxes : ∀ i, Y i ⊆ X (perm i) ∪ fresh i := by
    intro i
    by_cases hi : i = finish
    · subst i
      simpa [Y, fresh, perm, path.formPerm_finish] using hsubset
    · simp [Y, fresh, hi]
  have hYd : DisjointBundles Y :=
    disjoint_labelled_exchange X Y fresh perm perm.injective hXd hfresh holdfresh hboxes
  have hsame : ∀ i, i ∉ vertices → Y i = X i := by
    intro i hi
    have hif : i ≠ finish := by
      intro heq
      subst i
      exact hi path.finish_mem
    have hperm : perm i = i := List.formPerm_apply_of_notMem hi
    simp [Y, Function.update_of_ne hif, hperm]
  have hstrict : ∀ i, i ∈ vertices → value v i (X i) < value v i (Y i) := by
    intro i hi
    by_cases hif : i = finish
    · subst i
      simpa [Y] using hgain
    · have hedge := path.edge_to_successor i hi hif
      simpa [Y, Function.update_of_ne hif, perm, Envy] using hedge
  have hweak : ∀ i, value v i (X i) ≤ value v i (Y i) := by
    intro i
    by_cases hi : i ∈ vertices
    · exact (hstrict i hi).le
    · simp only [hsame i hi, le_refl]
  have htargets : ∀ j, DeletionSafe v (fun i => value v i (X i)) (Y j) := by
    intro j
    by_cases hj : j = finish
    · subst j
      simpa [Y] using hsafe
    · simpa [Y, Function.update_of_ne hj] using old_bundle_safe v X hXe (perm j)
  exact ⟨Y, hYd, efx_of_safe_targets v Y _ htargets hweak, hweak, hstrict, hsame⟩

/-- At the selected lexicographic maximum, a preferred safe subset of an
offered source bundle cannot have a recipient reachable from that source.
This is the forbidden single-labelled-edge cycle, for any path length. -/
theorem no_safe_preferred_return_path
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (start finish : Fin n)
    (hpath : Relation.ReflTransGen (Envy v X) start finish)
    (D : Finset Good) (hsubset : D ⊆ X start ∪ {g})
    (hsafe : DeletionSafe v (fun i => value v i (X i)) D)
    (hgain : value v finish (X finish) < value v finish D) : False := by
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hpath
  obtain ⟨Y, hYd, hYe, hweak, hstrict, hsame⟩ :=
    safe_champion_path_exchange v X hXd hXe g hg path D hsubset hsafe hgain
  exact hmax Y hYd hYe
    (lex_improves_of_pareto hweak ⟨finish, hstrict finish path.finish_mem⟩)

end EFXExcessFour

#print axioms EFXExcessFour.safe_champion_path_exchange
#print axioms EFXExcessFour.no_safe_preferred_return_path
