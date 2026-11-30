module

public import EFXExcessFour.Cycles

/-!
# Capture from an optimal matching over every core-pair label

The feasible family assigns every old singleton exactly once and assigns one
two-good subset of the core, while retaining every real utility floor. Its
objective is the sum of the participating agents' actual selected utilities.
The pair label is allowed to vary throughout this entire family.
-/

@[expose] public section

namespace EFXExcessFour

open Finset

/-- The indicated holder receives a core pair; every other row receives an
old singleton. -/
def OnePairShape {Agent Good : Type*} (core old : Finset Good)
    (X : Allocation Agent Good) (holder : Agent) : Prop :=
  (X holder).card = 2 ∧ X holder ⊆ core ∧
    ∀ i, i ≠ holder → ∃ g ∈ old, X i = {g}

/-- Feasibility quantifies over all core-pair labels. -/
structure OnePairMatching {Agent Good : Type*}
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) : Prop where
  disjoint : DisjointBundles X
  floor_le : ∀ i, floor i ≤ value v i (X i)
  pair : ∃ holder, OnePairShape core old X holder
  old_covered : ∀ g ∈ old, ∃ i, X i = {g}

def OnePairSumMaximal {Agent Good : Type*} [Fintype Agent]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) : Prop :=
  ∀ Y, OnePairMatching v core old floor Y →
    (∑ i, value v i (Y i)) ≤ ∑ i, value v i (X i)

/-- Any nonempty finite matching family has an actual sum-maximal member. -/
theorem exists_sum_maximal_one_pair {Agent Good : Type*}
    [Fintype Agent] [Fintype Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X₀ : Allocation Agent Good) (hX₀ : OnePairMatching v core old floor X₀) :
    ∃ X, OnePairMatching v core old floor X ∧
      OnePairSumMaximal v core old floor X := by
  classical
  let candidates : Finset (Allocation Agent Good) :=
    Finset.univ.filter (OnePairMatching v core old floor)
  have hnonempty : candidates.Nonempty := by
    refine ⟨X₀, ?_⟩
    simp [candidates, hX₀]
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image candidates
    (fun Y => ∑ i, value v i (Y i)) hnonempty
  refine ⟨X, (Finset.mem_filter.mp hX).2, ?_⟩
  intro Y hY
  exact hmax Y (by simp [candidates, hY])

/-- Weakly improving permutations remain in the same actual matching family. -/
theorem OnePairMatching.permute {Agent Good : Type*}
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (p : Equiv.Perm Agent)
    (hweak : ∀ i, value v i (X i) ≤ value v i (X (p i))) :
    OnePairMatching v core old floor (fun i => X (p i)) := by
  refine ⟨permute_disjoint X hX.disjoint p,
    fun i => (hX.floor_le i).trans (hweak i), ?_, ?_⟩
  · obtain ⟨holder, hcard, hcore, hsingles⟩ := hX.pair
    refine ⟨p.symm holder, ?_, ?_, ?_⟩
    · simpa using hcard
    · simpa using hcore
    · intro i hi
      have hne : p i ≠ holder := by
        intro heq
        apply hi
        apply p.injective
        simpa using heq
      exact hsingles (p i) hne
  · intro g hg
    obtain ⟨i, hi⟩ := hX.old_covered g hg
    exact ⟨p.symm i, by simpa using hi⟩

/-- Optimality supplies acyclicity; it is not assumed as a graph hypothesis. -/
theorem optimal_one_pair_envy_acyclic {Agent Good : Type*} [Fintype Agent]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (hmax : OnePairSumMaximal v core old floor X) :
    DirectedAcyclic (Envy v X) := by
  apply selected_envy_acyclic_of_no_improving_permutation
    (fun i B => value v i B) X
  intro p hweak hstrict
  have hfeasible := OnePairMatching.permute v core old floor X hX p hweak
  exact sum_maximal_rules_out_pareto_improvement
    (fun i => value v i (X i)) (fun i => value v i (X (p i)))
    (hmax _ hfeasible) ⟨hweak, hstrict⟩

/-- Shift every nonterminal row to its successor's old block and put `D` at
the terminal row. The cyclic permutation is cut at the terminal row. -/
def pathShift {Agent Good : Type*} [DecidableEq Agent]
    (X : Allocation Agent Good) (vertices : List Agent)
    (finish : Agent) (D : Finset Good) : Allocation Agent Good :=
  Function.update (fun i => X (vertices.formPerm i)) finish D

/-- The complete physical and utility specification of a fresh-block shift. -/
structure FreshPathShiftFacts {Agent Good : Type*}
    (v : Valuation Agent Good) (X Y : Allocation Agent Good)
    (start finish : Agent) (vertices : List Agent) (D : Finset Good) : Prop where
  disjoint : DisjointBundles Y
  weak : ∀ i, value v i (X i) ≤ value v i (Y i)
  strict : ∀ i, i ∈ vertices → value v i (X i) < value v i (Y i)
  unchanged : ∀ i, i ∉ vertices → Y i = X i
  terminal : Y finish = D
  blocks : ∀ B : Finset Good,
    (∃ i, Y i = B) ↔ B = D ∨ ∃ i, i ≠ start ∧ X i = B

/-- A fresh-block shift is valid for every simple path length, including
zero. Its block inventory removes exactly the source block and inserts `D`. -/
theorem fresh_path_shift {Agent Good : Type*} [DecidableEq Agent]
    (v : Valuation Agent Good) (X : Allocation Agent Good)
    (hXd : DisjointBundles X)
    {start finish : Agent} {vertices : List Agent}
    (path : SimpleDirectedPath (Envy v X) start finish vertices)
    (D : Finset Good) (hD : ∀ i, Disjoint D (X i))
    (hgain : value v finish (X finish) < value v finish D) :
    FreshPathShiftFacts v X (pathShift X vertices finish D)
      start finish vertices D := by
  let p : Equiv.Perm Agent := vertices.formPerm
  let Y := pathShift X vertices finish D
  have hp : p finish = start := path.formPerm_finish
  have hterminal : Y finish = D := by simp [Y, pathShift]
  have hsame : ∀ i, i ∉ vertices → Y i = X i := by
    intro i hi
    have hif : i ≠ finish := by
      intro heq
      exact hi (heq.symm ▸ path.finish_mem)
    simp [Y, pathShift, Function.update_of_ne hif, List.formPerm_apply_of_notMem hi]
  have hstrict : ∀ i, i ∈ vertices → value v i (X i) < value v i (Y i) := by
    intro i hi
    by_cases hif : i = finish
    · subst i
      simpa [hterminal] using hgain
    · have hedge := path.edge_to_successor i hi hif
      simpa [Y, pathShift, Function.update_of_ne hif, Envy] using hedge
  refine ⟨?_, ?_, hstrict, hsame, hterminal, ?_⟩
  · apply disjoint_update (fun i => X (p i)) (permute_disjoint X hXd p) finish D
    intro j _
    exact hD (p j)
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
      · have hip : p i ≠ start := by
          intro heq
          exact hif (p.injective (heq.trans hp.symm))
        refine Or.inr ⟨p i, hip, ?_⟩
        simpa [Y, pathShift, Function.update_of_ne hif, p] using hi
    · rintro (rfl | ⟨i, histart, hi⟩)
      · exact ⟨finish, hterminal⟩
      · have hif : p.symm i ≠ finish := by
          intro heq
          apply histart
          calc
            i = p (p.symm i) := (p.apply_symm_apply i).symm
            _ = p finish := by rw [heq]
            _ = start := hp
        refine ⟨p.symm i, ?_⟩
        simpa [Y, pathShift, Function.update_of_ne hif, p] using hi

/-- When the source block was the unique pair, replacing it by any fresh
core pair leaves every original singleton present and preserves feasibility. -/
theorem one_pair_path_replacement {Agent Good : Type*}
    [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (holder guard : Agent) (hshape : OnePairShape core old X holder)
    {vertices : List Agent}
    (path : SimpleDirectedPath (Envy v X) holder guard vertices)
    (D : Finset Good) (hDcard : D.card = 2) (hDcore : D ⊆ core)
    (hD : ∀ i, Disjoint D (X i))
    (hgain : value v guard (X guard) < value v guard D) :
    OnePairMatching v core old floor (pathShift X vertices guard D) := by
  let p : Equiv.Perm Agent := vertices.formPerm
  have facts := fresh_path_shift v X hX.disjoint path D hD hgain
  have hp : p guard = holder := path.formPerm_finish
  refine ⟨facts.disjoint, fun i => (hX.floor_le i).trans (facts.weak i), ?_, ?_⟩
  · refine ⟨guard, ?_, ?_, ?_⟩
    · simpa [pathShift] using hDcard
    · simpa [pathShift] using hDcore
    · intro i hi
      have hpi : p i ≠ holder := by
        intro heq
        exact hi (p.injective (heq.trans hp.symm))
      obtain ⟨g, hg, hXi⟩ := hshape.2.2 (p i) hpi
      refine ⟨g, hg, ?_⟩
      simpa [pathShift, Function.update_of_ne hi, p] using hXi
  · intro g hg
    obtain ⟨i, hi⟩ := hX.old_covered g hg
    have hiholder : i ≠ holder := by
      intro heq
      subst i
      have hc := hshape.1
      rw [hi] at hc
      simp at hc
    exact (facts.blocks {g}).mpr (Or.inr ⟨i, hiholder, hi⟩)

/-- The original pair holder cannot reach a guard preferring a fresh core
pair: that path would improve the objective inside the same matching family. -/
theorem optimal_one_pair_holder_cannot_reach_guard {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (hmax : OnePairSumMaximal v core old floor X)
    (holder guard : Agent) (hshape : OnePairShape core old X holder)
    (D : Finset Good) (hDcard : D.card = 2) (hDcore : D ⊆ core)
    (hD : ∀ i, Disjoint D (X i))
    (hgain : value v guard (X guard) < value v guard D) :
    ¬ Relation.ReflTransGen (Envy v X) holder guard := by
  classical
  intro hpath
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hpath
  have facts := fresh_path_shift v X hX.disjoint path D hD hgain
  have hfeasible := one_pair_path_replacement v core old floor X hX holder guard
    hshape path D hDcard hDcore hD hgain
  exact sum_maximal_rules_out_pareto_improvement
    (fun i => value v i (X i))
    (fun i => value v i (pathShift X vertices guard D i))
    (hmax _ hfeasible) ⟨facts.weak, guard, facts.strict guard path.finish_mem⟩

/-- Optimal matching capture, with the original pair holder retained.
The final inventory consists of `D` and every original block except the
exposed singleton `{z}`; all participating rows weakly improve. -/
theorem optimal_one_pair_capture {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (hmax : OnePairSumMaximal v core old floor X)
    (holder guard : Agent) (hshape : OnePairShape core old X holder)
    (D : Finset Good) (hDcard : D.card = 2) (hDcore : D ⊆ core)
    (hD : ∀ i, Disjoint D (X i))
    (hgain : value v guard (X guard) < value v guard D) :
    ∃ (source : Agent) (z : Good) (vertices : List Agent) (Y : Allocation Agent Good),
      source ≠ holder ∧ z ∈ old ∧ X source = {z} ∧
      (∀ i, v i z ≤ value v i (X i)) ∧
      SimpleDirectedPath (Envy v X) source guard vertices ∧
      holder ∉ vertices ∧ Y holder = X holder ∧
      FreshPathShiftFacts v X Y source guard vertices D ∧
      (∀ i, z ∉ Y i) := by
  classical
  have hacyclic := optimal_one_pair_envy_acyclic v core old floor X hX hmax
  have hno := optimal_one_pair_holder_cannot_reach_guard v core old floor X hX hmax
    holder guard hshape D hDcard hDcore hD hgain
  obtain ⟨source, hsource, hreach⟩ := finite_source_ancestor (Envy v X) hacyclic guard
  have hne : source ≠ holder := by
    intro heq
    exact hno (heq ▸ hreach)
  obtain ⟨z, hz, hsourcez⟩ := hshape.2.2 source hne
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hreach
  have hholder : holder ∉ vertices := by
    intro hh
    obtain ⟨suffix, hsuffix⟩ := path.suffix holder hh
    exact hno hsuffix.reachable
  let Y := pathShift X vertices guard D
  have facts : FreshPathShiftFacts v X Y source guard vertices D :=
    fresh_path_shift v X hX.disjoint path D hD hgain
  refine ⟨source, z, vertices, Y, hne, hz, hsourcez, ?_, path, hholder,
    facts.unchanged holder hholder, facts, ?_⟩
  · intro i
    have hcovered : value v i (X source) ≤ value v i (X i) :=
      le_of_not_gt (hsource i)
    simpa [hsourcez] using hcovered
  · intro i hzi
    rcases (facts.blocks (Y i)).mp ⟨i, rfl⟩ with hYi | ⟨j, hjsource, hXj⟩
    · have hzD : z ∈ D := hYi ▸ hzi
      have hzsource : z ∈ X source := by simp [hsourcez]
      exact Finset.disjoint_left.mp (hD source) hzD hzsource
    · have hzj : z ∈ X j := hXj.symm ▸ hzi
      have hzsource : z ∈ X source := by simp [hsourcez]
      exact Finset.disjoint_left.mp (hX.disjoint hjsource) hzj hzsource

end EFXExcessFour

#print axioms EFXExcessFour.fresh_path_shift
#print axioms EFXExcessFour.optimal_one_pair_capture
