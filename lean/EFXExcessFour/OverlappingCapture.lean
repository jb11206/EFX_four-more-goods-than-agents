module

public import EFXExcessFour.OptimalCapture

/-!
# Capture when alternative core pairs overlap

The original pair is removed before a proposed replacement is installed.
Thus a replacement need be disjoint only from the retained old singleton
blocks; two alternative pairs from a three-good menu may overlap.
-/

@[expose] public section

namespace EFXExcessFour

theorem replacing_start_path_shift
    {Agent Good : Type*} [DecidableEq Agent]
    (v : Valuation Agent Good) (X : Allocation Agent Good) (hXd : DisjointBundles X)
    {start finish : Agent} {vertices : List Agent}
    (path : SimpleDirectedPath (Envy v X) start finish vertices)
    (D : Finset Good) (hD : ∀ i, i ≠ start → Disjoint D (X i))
    (hgain : value v finish (X finish) < value v finish D) :
    FreshPathShiftFacts v X (pathShift X vertices finish D) start finish vertices D := by
  let perm : Equiv.Perm Agent := vertices.formPerm
  let Y := pathShift X vertices finish D
  have hp : perm finish = start := path.formPerm_finish
  have hterminal : Y finish = D := by simp [Y, pathShift]
  have hsame : ∀ i, i ∉ vertices → Y i = X i := by
    intro i hi
    have hif : i ≠ finish := fun heq => hi (heq.symm ▸ path.finish_mem)
    simp [Y, pathShift, Function.update_of_ne hif, List.formPerm_apply_of_notMem hi]
  have hstrict : ∀ i, i ∈ vertices → value v i (X i) < value v i (Y i) := by
    intro i hi
    by_cases hif : i = finish
    · subst i
      simpa only [hterminal] using hgain
    · have hedge := path.edge_to_successor i hi hif
      simpa [Y, pathShift, Function.update_of_ne hif, Envy] using hedge
  refine ⟨?_, ?_, hstrict, hsame, hterminal, ?_⟩
  · apply disjoint_update (fun i => X (perm i)) (permute_disjoint X hXd perm) finish D
    intro j hj
    exact hD (perm j) (fun heq => hj (perm.injective (heq.trans hp.symm)))
  · intro i
    by_cases hi : i ∈ vertices
    · exact (hstrict i hi).le
    · exact (congrArg (value v i) (hsame i hi)).ge
  · intro B
    constructor
    · rintro ⟨i, hi⟩
      by_cases hif : i = finish
      · subst i
        exact Or.inl (hi.symm.trans hterminal)
      · have hip : perm i ≠ start := fun heq => hif (perm.injective (heq.trans hp.symm))
        refine Or.inr ⟨perm i, hip, ?_⟩
        simpa [Y, pathShift, Function.update_of_ne hif, perm] using hi
    · rintro (rfl | ⟨i, histart, hi⟩)
      · exact ⟨finish, hterminal⟩
      · have hif : perm.symm i ≠ finish := by
          intro heq
          apply histart
          calc
            i = perm (perm.symm i) := (perm.apply_symm_apply i).symm
            _ = perm finish := by rw [heq]
            _ = start := hp
        refine ⟨perm.symm i, ?_⟩
        simpa [Y, pathShift, Function.update_of_ne hif, perm] using hi

theorem one_pair_overlapping_replacement
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (hcoreOld : Disjoint core old)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (holder guard : Agent) (hshape : OnePairShape core old X holder)
    {vertices : List Agent} (path : SimpleDirectedPath (Envy v X) holder guard vertices)
    (D : Finset Good) (hDcard : D.card = 2) (hDcore : D ⊆ core)
    (hgain : value v guard (X guard) < value v guard D) :
    OnePairMatching v core old floor (pathShift X vertices guard D) ∧
      FreshPathShiftFacts v X (pathShift X vertices guard D) holder guard vertices D := by
  have hD : ∀ i, i ≠ holder → Disjoint D (X i) := by
    intro i hi
    obtain ⟨g, hg, hXg⟩ := hshape.2.2 i hi
    rw [hXg]
    exact Finset.disjoint_singleton_right.mpr
      (fun hgD => Finset.disjoint_left.mp hcoreOld (hDcore hgD) hg)
  have facts := replacing_start_path_shift v X hX.disjoint path D hD hgain
  let perm : Equiv.Perm Agent := vertices.formPerm
  have hp : perm guard = holder := path.formPerm_finish
  refine ⟨⟨facts.disjoint, fun i => (hX.floor_le i).trans (facts.weak i), ?_, ?_⟩, facts⟩
  · refine ⟨guard, ?_, ?_, ?_⟩
    · simpa [pathShift] using hDcard
    · simpa [pathShift] using hDcore
    · intro i hi
      have hpi : perm i ≠ holder := fun heq => hi (perm.injective (heq.trans hp.symm))
      obtain ⟨g, hg, hXi⟩ := hshape.2.2 (perm i) hpi
      refine ⟨g, hg, ?_⟩
      simpa [pathShift, Function.update_of_ne hi, perm] using hXi
  · intro g hg
    obtain ⟨i, hi⟩ := hX.old_covered g hg
    have hiholder : i ≠ holder := by
      intro heq
      subst i
      have hc := hshape.1
      rw [hi] at hc
      simp at hc
    exact (facts.blocks {g}).mpr (Or.inr ⟨i, hiholder, hi⟩)

theorem optimal_one_pair_no_reach_overlapping
    {Agent Good : Type*} [Fintype Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (hcoreOld : Disjoint core old)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (hmax : OnePairSumMaximal v core old floor X)
    (holder guard : Agent) (hshape : OnePairShape core old X holder)
    (D : Finset Good) (hDcard : D.card = 2) (hDcore : D ⊆ core)
    (hgain : value v guard (X guard) < value v guard D) :
    ¬ Relation.ReflTransGen (Envy v X) holder guard := by
  classical
  intro hpath
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hpath
  obtain ⟨hfeasible, facts⟩ := one_pair_overlapping_replacement v core old floor hcoreOld
    X hX holder guard hshape path D hDcard hDcore hgain
  exact sum_maximal_rules_out_pareto_improvement
    (fun i => value v i (X i)) (fun i => value v i (pathShift X vertices guard D i))
    (hmax _ hfeasible) ⟨facts.weak, guard, facts.strict guard path.finish_mem⟩

/-- Capture exposes an actual current singleton and a path avoiding the
old pair holder. No new pair is installed by this statement. -/
theorem optimal_one_pair_overlapping_capture
    {Agent Good : Type*} [Fintype Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (hcoreOld : Disjoint core old)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (hmax : OnePairSumMaximal v core old floor X)
    (holder guard : Agent) (hshape : OnePairShape core old X holder)
    (D : Finset Good) (hDcard : D.card = 2) (hDcore : D ⊆ core)
    (hgain : value v guard (X guard) < value v guard D) :
    ∃ (source : Agent) (z : Good) (vertices : List Agent),
      source ≠ holder ∧ z ∈ old ∧ X source = {z} ∧
      (∀ i, v i z ≤ value v i (X i)) ∧
      SimpleDirectedPath (Envy v X) source guard vertices ∧ holder ∉ vertices := by
  classical
  have hacyclic := optimal_one_pair_envy_acyclic v core old floor X hX hmax
  have hno := optimal_one_pair_no_reach_overlapping v core old floor hcoreOld
    X hX hmax holder guard hshape D hDcard hDcore hgain
  obtain ⟨source, hsource, hreach⟩ := finite_source_ancestor (Envy v X) hacyclic guard
  have hne : source ≠ holder := by intro heq; exact hno (heq ▸ hreach)
  obtain ⟨z, hz, hsourcez⟩ := hshape.2.2 source hne
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hreach
  have hholder : holder ∉ vertices := by
    intro hh
    obtain ⟨suffix, hsuffix⟩ := path.suffix holder hh
    exact hno hsuffix.reachable
  refine ⟨source, z, vertices, hne, hz, hsourcez, ?_, path, hholder⟩
  intro i
  have hcovered : value v i (X source) ≤ value v i (X i) := le_of_not_gt (hsource i)
  simpa only [hsourcez, value_singleton] using hcovered

end EFXExcessFour

#print axioms EFXExcessFour.optimal_one_pair_overlapping_capture
