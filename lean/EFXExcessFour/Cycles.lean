module

public import EFXExcessFour.Capture
public import EFXExcessFour.Maximal

/-!
# Directed paths and envy-cycle permutations

Every finite directed walk admits a simple directed path with the same
endpoints. A return path plus one closing edge then gives a permutation of its
distinct vertices. This proves that an allocation with no Pareto-improving
bundle permutation has an acyclic strict-envy graph.
-/

@[expose] public section

namespace EFXExcessFour

/-- A directed path, storing all its vertices including both endpoints, with
no repeated vertices. A path with no edges has the singleton vertex list. -/
inductive SimpleDirectedPath {Vertex : Type*} (Edge : Vertex → Vertex → Prop) :
    Vertex → Vertex → List Vertex → Prop where
  | single (a : Vertex) : SimpleDirectedPath Edge a a [a]
  | cons {a b c : Vertex} {vertices : List Vertex}
      (edge : Edge a b) (tail : SimpleDirectedPath Edge b c vertices)
      (fresh : a ∉ vertices) :
      SimpleDirectedPath Edge a c (a :: vertices)

namespace SimpleDirectedPath

variable {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
variable {start finish : Vertex} {vertices : List Vertex}

theorem ne_nil (p : SimpleDirectedPath Edge start finish vertices) : vertices ≠ [] := by
  cases p <;> simp

theorem length_pos (p : SimpleDirectedPath Edge start finish vertices) :
    0 < vertices.length := by
  cases p <;> simp

theorem starts_with (p : SimpleDirectedPath Edge start finish vertices) :
    ∃ tail, vertices = start :: tail := by
  cases p with
  | single a => exact ⟨[], rfl⟩
  | cons edge tail fresh => exact ⟨_, rfl⟩

theorem nodup (p : SimpleDirectedPath Edge start finish vertices) : vertices.Nodup := by
  induction p with
  | single a => simp
  | cons edge tail fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem start_mem (p : SimpleDirectedPath Edge start finish vertices) :
    start ∈ vertices := by
  cases p <;> simp

theorem finish_mem (p : SimpleDirectedPath Edge start finish vertices) :
    finish ∈ vertices := by
  induction p with
  | single a => simp
  | cons edge tail fresh ih => exact List.mem_cons_of_mem _ ih

theorem reachable (p : SimpleDirectedPath Edge start finish vertices) :
    Relation.ReflTransGen Edge start finish := by
  induction p with
  | single a => exact Relation.ReflTransGen.refl
  | cons edge tail fresh ih => exact Relation.ReflTransGen.head edge ih

theorem reaches_mem (p : SimpleDirectedPath Edge start finish vertices) :
    ∀ x, x ∈ vertices → Relation.ReflTransGen Edge start x := by
  induction p with
  | single a =>
    intro x hx
    have hxa : x = a := List.mem_singleton.mp hx
    subst x
    exact Relation.ReflTransGen.refl
  | @cons a b c vertices edge tail fresh ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx
    · subst x
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head edge (ih x hx)

theorem getLast_eq (p : SimpleDirectedPath Edge start finish vertices) :
    vertices.getLast p.ne_nil = finish := by
  induction p with
  | single a => rfl
  | cons edge tail fresh ih =>
    rw [List.getLast_cons tail.ne_nil]
    exact ih

theorem isChain (p : SimpleDirectedPath Edge start finish vertices) :
    vertices.IsChain Edge := by
  induction p with
  | single a => exact List.IsChain.singleton a
  | @cons a b c vertices edge tail fresh ih =>
    obtain ⟨rest, rfl⟩ := tail.starts_with
    exact List.IsChain.cons_cons edge ih

/-- Any vertex on a simple path starts a simple suffix ending at the same
terminal vertex. The suffix is obtained by dropping the preceding vertices. -/
theorem suffix (p : SimpleDirectedPath Edge start finish vertices) :
    ∀ x, x ∈ vertices → ∃ rest, SimpleDirectedPath Edge x finish rest := by
  induction p with
  | single a =>
    intro x hx
    have hxa : x = a := List.mem_singleton.mp hx
    subst x
    exact ⟨[a], SimpleDirectedPath.single a⟩
  | @cons a b c vertices edge tail fresh ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx
    · subst x
      exact ⟨a :: vertices, SimpleDirectedPath.cons edge tail fresh⟩
    · exact ih x hx

/-- A simple path remains simple after enlarging the edge relation. -/
theorem mono {Edge' : Vertex → Vertex → Prop}
    (p : SimpleDirectedPath Edge start finish vertices)
    (h : ∀ a b, Edge a b → Edge' a b) :
    SimpleDirectedPath Edge' start finish vertices := by
  induction p with
  | single a => exact SimpleDirectedPath.single a
  | @cons a b c vertices edge tail fresh ih =>
    exact SimpleDirectedPath.cons (h a b edge) ih fresh

/-- A vertex absent from a simple path, or occurring only as its endpoint,
cannot be the tail of any edge in that path. -/
theorem avoid_outgoing_from
    (p : SimpleDirectedPath Edge start finish vertices)
    (forbidden : Vertex) (h : forbidden ∉ vertices ∨ forbidden = finish) :
    SimpleDirectedPath (fun a b => Edge a b ∧ a ≠ forbidden)
      start finish vertices := by
  revert h
  induction p with
  | single a =>
    intro _
    exact SimpleDirectedPath.single a
  | @cons a b c vertices edge tail fresh ih =>
    intro h
    have ha : a ≠ forbidden := by
      intro heq
      rcases h with h | h
      · exact h (by simp [← heq])
      · have hac : a = c := heq.trans h
        exact fresh (hac.symm ▸ tail.finish_mem)
    have htail : forbidden ∉ vertices ∨ forbidden = c := by
      rcases h with h | h
      · exact Or.inl (fun hm => h (List.mem_cons_of_mem a hm))
      · exact Or.inr h
    exact SimpleDirectedPath.cons ⟨edge, ha⟩ (ih htail) fresh

/-- Join disjoint simple paths by one connecting edge. The resulting vertex
list contains each physical agent once. -/
theorem append_edge {otherStart otherFinish : Vertex} {other : List Vertex}
    (p : SimpleDirectedPath Edge start finish vertices)
    (q : SimpleDirectedPath Edge otherStart otherFinish other)
    (connector : Edge finish otherStart)
    (hdisjoint : ∀ x, x ∈ vertices → x ∈ other → False) :
    SimpleDirectedPath Edge start otherFinish (vertices ++ other) := by
  revert hdisjoint connector
  induction p with
  | single a =>
    intro connector hdisjoint
    have ha : a ∉ other := fun h => hdisjoint a (by simp) h
    simpa only [List.singleton_append] using SimpleDirectedPath.cons connector q ha
  | @cons a b c vertices edge tail fresh ih =>
    intro connector hdisjoint
    have hrest : ∀ x, x ∈ vertices → x ∈ other → False := by
      intro x hx hy
      exact hdisjoint x (List.mem_cons_of_mem a hx) hy
    have ha : a ∉ vertices ++ other := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact fresh h
      · exact hdisjoint a (by simp) h
    simpa only [List.cons_append] using SimpleDirectedPath.cons edge (ih connector hrest) ha

/-- The cyclic permutation formed from the path sends its last vertex back
to its first. -/
theorem formPerm_finish [DecidableEq Vertex]
    (p : SimpleDirectedPath Edge start finish vertices) :
    vertices.formPerm finish = start := by
  obtain ⟨tail, rfl⟩ := p.starts_with
  rw [← p.getLast_eq]
  exact List.formPerm_apply_getLast start tail

/-- Except at the terminal vertex, the cyclic permutation follows the next
edge of the directed path. The terminal wraparound is deliberately excluded. -/
theorem edge_to_successor [DecidableEq Vertex]
    (p : SimpleDirectedPath Edge start finish vertices)
    (x : Vertex) (hx : x ∈ vertices) (hfinish : x ≠ finish) :
    Edge x (vertices.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hnext : i + 1 < vertices.length
  · rw [List.formPerm_apply_lt_getElem vertices p.nodup i hnext]
    exact (List.isChain_iff_getElem.mp p.isChain) i hnext
  · have hilast : i = vertices.length - 1 := by omega
    have hlast : vertices[i] = finish := by
      calc
        vertices[i] = vertices.getLast p.ne_nil := by
          subst i
          exact (List.getLast_eq_getElem p.ne_nil).symm
        _ = finish := p.getLast_eq
    exact (hfinish hlast).elim

/-- Closing a simple path by an edge gives a cyclic permutation whose moved
vertices all follow actual directed edges. -/
theorem cycle_edges [DecidableEq Vertex]
    (p : SimpleDirectedPath Edge start finish vertices)
    (back : Edge finish start) :
    ∀ x, x ∈ vertices → Edge x (vertices.formPerm x) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hnext : i + 1 < vertices.length
  · rw [List.formPerm_apply_lt_getElem vertices p.nodup i hnext]
    exact (List.isChain_iff_getElem.mp p.isChain) i hnext
  · have hilast : i = vertices.length - 1 := by omega
    have hlast : vertices[i] = finish := by
      calc
        vertices[i] = vertices.getLast p.ne_nil := by
          subst i
          exact (List.getLast_eq_getElem p.ne_nil).symm
        _ = finish := p.getLast_eq
    rw [hlast, p.formPerm_finish]
    exact back

end SimpleDirectedPath

/-- Repeated vertices in a directed walk can be removed without changing its
endpoints. This holds for arbitrary vertex types and arbitrary relations. -/
theorem exists_simple_directed_path
    {Vertex : Type*} (Edge : Vertex → Vertex → Prop) {start finish : Vertex}
    (hpath : Relation.ReflTransGen Edge start finish) :
    ∃ vertices, SimpleDirectedPath Edge start finish vertices := by
  classical
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[finish], SimpleDirectedPath.single finish⟩
  | @head a b edge hpath ih =>
    obtain ⟨vertices, p⟩ := ih
    by_cases ha : a ∈ vertices
    · exact p.suffix a ha
    · exact ⟨a :: vertices, SimpleDirectedPath.cons edge p ha⟩

/-- A strict selected-envy cycle would rotate the corresponding selected
blocks and Pareto-improve every cycle participant. Consequently, prohibiting
such permutations proves directed acyclicity. -/
theorem selected_envy_acyclic_of_no_improving_permutation
    {Agent Block : Type*}
    (score : Agent → Block → ℝ) (selected : Agent → Block)
    (hno : ∀ p : Equiv.Perm Agent,
      (∀ i, score i (selected i) ≤ score i (selected (p i))) →
      ¬ ∃ i, score i (selected i) < score i (selected (p i))) :
    DirectedAcyclic (SelectedEnvy score selected) := by
  classical
  intro a b hab hreturn
  obtain ⟨vertices, path⟩ :=
    exists_simple_directed_path (SelectedEnvy score selected) hreturn
  have hcycle := path.cycle_edges hab
  have hweak : ∀ i, score i (selected i) ≤ score i (selected (vertices.formPerm i)) := by
    intro i
    by_cases hi : i ∈ vertices
    · exact (hcycle i hi).le
    · simp only [List.formPerm_apply_of_notMem hi, le_refl]
  exact hno vertices.formPerm hweak ⟨b, hcycle b path.start_mem⟩

/-- The old strict-envy graph of a lexicographically maximal partial EFX
allocation is acyclic. -/
theorem maximal_envy_acyclic
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X) :
    DirectedAcyclic (Envy v X) := by
  exact selected_envy_acyclic_of_no_improving_permutation
    (fun i D => value v i D) X
    (fun p hweak => no_improving_permutation v X hXd hXe hmax p hweak)

/-- Every agent in a maximal partial EFX allocation has an unenvied old
source ancestor, with zero-length paths included. -/
theorem maximal_source_ancestor
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (target : Fin n) :
    ∃ source, (∀ i, ¬ Envy v X i source) ∧
      Relation.ReflTransGen (Envy v X) source target := by
  exact finite_source_ancestor (Envy v X)
    (maximal_envy_acyclic v X hXd hXe hmax) target

end EFXExcessFour

#print axioms EFXExcessFour.exists_simple_directed_path
#print axioms EFXExcessFour.maximal_envy_acyclic
