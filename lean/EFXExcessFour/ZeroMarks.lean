module

public import EFXExcessFour.NondeadClosing

/-! Every actual marked source edge supplies a complete EFX allocation. -/

@[expose] public section

namespace EFXExcessFour

theorem marked_ac_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_cases hdead : DeadSource v X p profile profile.c
  · exact marked_dead_completion v hv hgeneric X hXd hXe hmax p profile hSources hmark hdead
  · exact marked_nondead_completion v hv hgeneric X hXd hXe hmax p profile hSources hmark hdead

theorem markedSourceEdge_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (hmark : MarkedSourceEdge v X p profile r s) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hrs : r ≠ s := by
    intro heq
    rw [← heq] at hmark
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hmark)
  obtain ⟨q, hqa, hqb, hcore, howners⟩ := profile.exists_relabel_two r s hr hs hrs
  let t := q.swapBC
  have hta : t.a = r := hqa
  have htc : t.c = s := hqb
  have htCore : t.allocatedCore = profile.allocatedCore := q.allocatedCore_swapBC.trans hcore
  have htOwners : t.pairOwners = profile.pairOwners := q.pairOwners_swapBC.trans howners
  have hSourcesT : ∀ u ∈ t.pairOwners, ∀ i, ¬ Envy v X i u := by
    intro u hu
    apply hSources u
    simpa only [htOwners] using hu
  have hmarkT : MarkedSourceEdge v X p t t.a t.c := by
    rw [hta, htc]
    exact markedSourceEdge_of_same_core v X p profile t htCore hmark
  exact marked_ac_completion v hv hgeneric X hXd hXe hmax p t hSourcesT hmarkT

/-- In a no-complete counterexample the concrete source graph has no
marked edge. This is the unconditional Appendix B reduction used by the
anchor arguments; no marked-case exclusion is assumed. -/
theorem no_marked_source_edges
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∀ r ∈ profile.pairOwners, ∀ s ∈ profile.pairOwners, ¬ MarkedSourceEdge v X p profile r s := by
  intro r hr s hs hmark
  exact hnone (markedSourceEdge_completion v hv hgeneric X hXd hXe hmax p profile hSources r s hr hs hmark)

theorem no_marked_source_edges_owner_cases
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∀ r s, (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s := by
  intro r s hr hs
  exact no_marked_source_edges v hv hgeneric X hXd hXe hmax p profile hSources hnone r
    ((profile.mem_pairOwners r).mpr hr) s ((profile.mem_pairOwners s).mpr hs)

end EFXExcessFour

#print axioms EFXExcessFour.no_marked_source_edges
