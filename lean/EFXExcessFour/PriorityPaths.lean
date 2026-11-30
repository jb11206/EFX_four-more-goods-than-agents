module

public import EFXExcessFour.Endgame
public import EFXExcessFour.PathExchange

/-!
# One-path priority obstruction

The terminal row of a path may lose utility. An earlier strict gain still
contradicts maximality whenever that terminal row covers every retained old
deletion. This supplies the non-strict-boundary version of the manuscript's
one-path priority argument.
-/

@[expose] public section

namespace EFXExcessFour

/-- An earlier path participant rules out any safe replacement which also
protects the possibly lowered terminal row against every retained target. -/
theorem one_path_priority_contradiction {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    {start finish : Fin n} {vertices : List (Fin n)}
    (path : SimpleDirectedPath (Envy v X) start finish vertices)
    (earlier : Fin n) (hearlier : earlier ∈ vertices) (hpriority : earlier < finish)
    (D : Finset Good) (hsub : D ⊆ X start ∪ {p})
    (hsafe : DeletionSafe v (fun i => value v i (X i)) D)
    (hterminal : ∀ j, j ≠ start → ∀ g ∈ X j,
      value v finish ((X j).erase g) ≤ value v finish D) : False := by
  classical
  let perm := vertices.formPerm
  let Y : Allocation (Fin n) Good := Function.update (fun i => X (perm i)) finish D
  have hperm : perm finish = start := path.formPerm_finish
  have hsub' : D ⊆ X (perm finish) ∪ {p} := by simpa only [hperm] using hsub
  obtain ⟨hYd, htargets⟩ :=
    permuted_replacement_valid v X hXd hXe p hp perm finish D hsub' hsafe
  have hstrict : ∀ i, i ∈ vertices → i ≠ finish →
      value v i (X i) < value v i (Y i) := by
    intro i hi hif
    have hedge := path.edge_to_successor i hi hif
    simpa [Y, perm, Envy, Function.update_of_ne hif] using hedge
  have hweak : ∀ i, i ≠ finish → value v i (X i) ≤ value v i (Y i) := by
    intro i hif
    by_cases hi : i ∈ vertices
    · exact (hstrict i hi hif).le
    · simp [Y, perm, Function.update_of_ne hif, List.formPerm_apply_of_notMem hi]
  have hYe : EFX v Y := by
    intro i j g hg
    by_cases hif : i = finish
    · subst i
      by_cases hjf : j = finish
      · subst j
        exact value_mono v hv finish (Finset.erase_subset g (Y finish))
      · have hpj : perm j ≠ start := by
          intro heq
          exact hjf (perm.injective (heq.trans hperm.symm))
        have hmem : g ∈ X (perm j) := by
          simpa [Y, Function.update_of_ne hjf] using hg
        have hbound := hterminal (perm j) hpj g hmem
        simpa [Y, Function.update_of_ne hjf] using hbound
    · exact (htargets j i g hg).trans (hweak i hif)
  apply hmax Y hYd hYe
  apply lex_improves_of_gain_before_losses earlier
  · intro i hi
    exact hweak i (ne_of_lt (hi.trans hpriority))
  · exact hstrict earlier hearlier (ne_of_lt hpriority)

/-- Therefore some actual retained deletion strictly exceeds the proposed
terminal bundle. Equality is excluded by the exchange, without genericity. -/
theorem one_path_retained_deletion_witness {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    {start finish : Fin n} {vertices : List (Fin n)}
    (path : SimpleDirectedPath (Envy v X) start finish vertices)
    (earlier : Fin n) (hearlier : earlier ∈ vertices) (hpriority : earlier < finish)
    (D : Finset Good) (hsub : D ⊆ X start ∪ {p})
    (hsafe : DeletionSafe v (fun i => value v i (X i)) D) :
    ∃ j, j ≠ start ∧ ∃ g ∈ X j,
      value v finish D < value v finish ((X j).erase g) := by
  classical
  by_contra hnone
  apply one_path_priority_contradiction v hv X hXd hXe hmax p hp path
    earlier hearlier hpriority D hsub hsafe
  intro j hj g hg
  apply le_of_not_gt
  intro hbad
  exact hnone ⟨j, hj, g, hg, hbad⟩

end EFXExcessFour

#print axioms EFXExcessFour.one_path_priority_contradiction
#print axioms EFXExcessFour.one_path_retained_deletion_witness
