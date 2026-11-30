module

public import Mathlib

@[expose] public section

/-!
# Finite directed-graph infrastructure for the capture argument

This file proves the source-ancestor and path-avoidance facts needed in the
pair-holder-preserving capture. It does not yet prove that an optimal matching
has an acyclic selected-envy graph or excludes a path from its pair holder to
the new guard; those require the assignment rotation and path-shift lemmas.
-/

namespace EFXExcessFour

open scoped BigOperators

/-- A directed edge cannot have a return path, including a return path of
length zero. This is the finite directed acyclicity condition used below. -/
def DirectedAcyclic {Vertex : Type*} (Edge : Vertex → Vertex → Prop) : Prop :=
  ∀ a b, Edge a b → ¬ Relation.ReflTransGen Edge b a

/-- Every vertex of a finite acyclic directed graph has a source ancestor.
Reachability includes paths of length zero. The proof descends through the
finite set of ancestors, so no bound on path length is assumed. -/
theorem finite_source_ancestor
    {Vertex : Type*} [Fintype Vertex]
    (Edge : Vertex → Vertex → Prop) (hacyclic : DirectedAcyclic Edge)
    (target : Vertex) :
    ∃ source,
      (∀ v, ¬ Edge v source) ∧ Relation.ReflTransGen Edge source target := by
  classical
  let ancestors (v : Vertex) : Finset Vertex :=
    Finset.univ.filter (fun w => Relation.ReflTransGen Edge w v)
  have hmem : ∀ w v, w ∈ ancestors v ↔ Relation.ReflTransGen Edge w v := by
    intro w v
    simp [ancestors]
  have aux : ∀ n : ℕ, ∀ v : Vertex, (ancestors v).card = n →
      ∃ source,
        (∀ w, ¬ Edge w source) ∧ Relation.ReflTransGen Edge source v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hcount
      by_cases hsource : ∀ w, ¬ Edge w v
      · exact ⟨v, hsource, Relation.ReflTransGen.refl⟩
      · obtain ⟨u, huv⟩ : ∃ u, Edge u v := by
          push Not at hsource
          exact hsource
        have hsubset : ancestors u ⊆ ancestors v := by
          intro w hw
          exact (hmem w v).mpr (((hmem w u).mp hw).tail huv)
        have hv_mem : v ∈ ancestors v :=
          (hmem v v).mpr Relation.ReflTransGen.refl
        have hv_not : v ∉ ancestors u := by
          intro hv
          exact hacyclic u v huv ((hmem v u).mp hv)
        have hlt : (ancestors u).card < (ancestors v).card := by
          by_contra hnot
          have heq : ancestors u = ancestors v :=
            Finset.eq_of_subset_of_card_le hsubset (by omega)
          exact hv_not (heq.symm ▸ hv_mem)
        have hlt_n : (ancestors u).card < n := by omega
        obtain ⟨source, hs, hpath⟩ := ih _ hlt_n u rfl
        exact ⟨source, hs, hpath.tail huv⟩
  exact aux _ target rfl

/-- If `forbidden` cannot reach the endpoint, every path ending there can be
viewed as a path all of whose edges avoid `forbidden`. -/
theorem reachable_avoiding_vertex
    {Vertex : Type*} (Edge : Vertex → Vertex → Prop)
    (forbidden : Vertex) {start target : Vertex}
    (hpath : Relation.ReflTransGen Edge start target)
    (hforbidden : ¬ Relation.ReflTransGen Edge forbidden target) :
    Relation.ReflTransGen
      (fun a b => Edge a b ∧ a ≠ forbidden ∧ b ≠ forbidden) start target := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hab hbt ih =>
    apply Relation.ReflTransGen.head ?_ ih
    refine ⟨hab, ?_, ?_⟩
    · intro ha
      subst a
      exact hforbidden (Relation.ReflTransGen.head hab hbt)
    · intro hb
      subst b
      exact hforbidden hbt

/-- The source ancestor of a target can be chosen with an entire path avoiding
any vertex that cannot reach that target. -/
theorem finite_source_ancestor_avoiding
    {Vertex : Type*} [Fintype Vertex]
    (Edge : Vertex → Vertex → Prop) (hacyclic : DirectedAcyclic Edge)
    (target forbidden : Vertex)
    (hforbidden : ¬ Relation.ReflTransGen Edge forbidden target) :
    ∃ source,
      (∀ v, ¬ Edge v source) ∧ source ≠ forbidden ∧
      Relation.ReflTransGen
        (fun a b => Edge a b ∧ a ≠ forbidden ∧ b ≠ forbidden) source target := by
  obtain ⟨source, hs, hpath⟩ := finite_source_ancestor Edge hacyclic target
  refine ⟨source, hs, ?_, reachable_avoiding_vertex Edge forbidden hpath hforbidden⟩
  intro heq
  subst source
  exact hforbidden hpath

/-- Strict envy of another selected block, evaluated against the observer's
own selected block. -/
def SelectedEnvy {Agent Block : Type*}
    (score : Agent → Block → ℝ) (selected : Agent → Block)
    (i j : Agent) : Prop :=
  score i (selected i) < score i (selected j)

/-- A source in the selected-envy graph carries a block already covered by
every participating row. -/
theorem selected_source_is_covered
    {Agent Block : Type*}
    (score : Agent → Block → ℝ) (selected : Agent → Block)
    (source : Agent) (hsource : ∀ i, ¬ SelectedEnvy score selected i source) :
    ∀ i, score i (selected source) ≤ score i (selected i) := by
  intro i
  exact le_of_not_gt (hsource i)

/-- The graph portion of the capture argument. The source's selected block is
covered by every row, and its path to the guard avoids the original pair
holder. This statement deliberately keeps the acyclicity and path-exclusion
premises explicit; the optimal-matching exchange argument must supply them. -/
theorem selected_envy_source_for_guard
    {Agent Block : Type*} [Fintype Agent]
    (score : Agent → Block → ℝ) (selected : Agent → Block)
    (hacyclic : DirectedAcyclic (SelectedEnvy score selected))
    (guard holder : Agent)
    (hholder : ¬ Relation.ReflTransGen (SelectedEnvy score selected) holder guard) :
    ∃ source,
      source ≠ holder ∧
      (∀ i, score i (selected source) ≤ score i (selected i)) ∧
      Relation.ReflTransGen
        (fun i j => SelectedEnvy score selected i j ∧ i ≠ holder ∧ j ≠ holder)
        source guard := by
  obtain ⟨source, hs, hne, hpath⟩ :=
    finite_source_ancestor_avoiding (SelectedEnvy score selected) hacyclic
      guard holder hholder
  exact ⟨source, hne, selected_source_is_covered score selected source hs, hpath⟩

/-- A pointwise weak improvement with one strict gain strictly increases the
sum over any finite row set. -/
theorem sum_strictly_increases
    {Agent : Type*} [Fintype Agent]
    (oldScore newScore : Agent → ℝ)
    (hweak : ∀ i, oldScore i ≤ newScore i)
    (hstrict : ∃ i, oldScore i < newScore i) :
    (∑ i, oldScore i) < ∑ i, newScore i := by
  classical
  apply Finset.sum_lt_sum
  · intro i hi
    exact hweak i
  · obtain ⟨i, hi⟩ := hstrict
    exact ⟨i, Finset.mem_univ i, hi⟩

/-- Sum maximality rules out a feasible strict Pareto improvement. -/
theorem sum_maximal_rules_out_pareto_improvement
    {Agent : Type*} [Fintype Agent]
    (oldScore newScore : Agent → ℝ)
    (hmax : (∑ i, newScore i) ≤ ∑ i, oldScore i) :
    ¬ ((∀ i, oldScore i ≤ newScore i) ∧ ∃ i, oldScore i < newScore i) := by
  rintro ⟨hweak, hstrict⟩
  exact (not_lt_of_ge hmax) (sum_strictly_increases oldScore newScore hweak hstrict)

end EFXExcessFour

#print axioms EFXExcessFour.finite_source_ancestor
#print axioms EFXExcessFour.selected_envy_source_for_guard
