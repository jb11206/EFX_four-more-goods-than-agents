module

public import EFXExcessFour.Sources

/-!
# Core-pair bounds and active source edges

These are consequences of maximality for actual pairs in a partial EFX
allocation. They do not assume the marked-edge exclusions or the later
three-source reductions.
-/

@[expose] public section

namespace EFXExcessFour

/-- Each deletion of a physical triple is one of its three pairs. -/
theorem triple_safe {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (a b c : Good)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habBound : ∀ i, value v i {a, b} ≤ floor i)
    (hacBound : ∀ i, value v i {a, c} ≤ floor i)
    (hbcBound : ∀ i, value v i {b, c} ≤ floor i) :
    DeletionSafe v floor {a, b, c} := by
  intro i g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with hga | hgb | hgc
  · subst g
    have hdel : ({a, b, c} : Finset Good).erase a = {b, c} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [hdel]
    exact hbcBound i
  · subst g
    have hdel : ({a, b, c} : Finset Good).erase b = {a, c} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [hdel]
    exact hacBound i
  · subst g
    have hdel : ({a, b, c} : Finset Good).erase c = {a, b} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [hdel]
    exact habBound i

/-- Old EFX bounds every individual good in an old pair at every utility. -/
theorem old_pair_individual_bounds {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good) (hXe : EFX v X)
    (s : Agent) (a b : Good) (hab : a ≠ b) (hXs : X s = {a, b}) :
    ∀ i, v i a ≤ value v i (X i) ∧ v i b ≤ value v i (X i) := by
  intro i
  constructor
  · have h := hXe i s b (by simp [hXs])
    have hdel : ({a, b} : Finset Good).erase b = {a} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    simpa only [hXs, hdel, value_singleton] using h
  · have h := hXe i s a (by simp [hXs])
    simpa [hXs, hab, Ne.symm hab] using h

/-- Replacing either good of an old pair by a more valuable free good would
give a safe strict improvement to its owner. -/
theorem pair_owner_free_good_bound {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (s : Fin n) (a b : Good) (hab : a ≠ b) (hXs : X s = {a, b}) :
    v s p ≤ v s b := by
  have hnonneg := positive_nonnegative v hv
  have hpa : p ≠ a := by
    intro h
    subst p
    exact hp s (by simp [hXs])
  have hbounds := old_pair_individual_bounds v X hXe s a b hab hXs
  have hsafe : DeletionSafe v (fun i => value v i (X i)) {a, p} :=
    pair_safe v _ a p (fun i => value_nonnegative v hnonneg i (X i))
      (fun i => (hbounds i).1) (free_good_le v hnonneg X hXd hXe hmax p hp)
  by_contra hbad
  have hgain : value v s (X s) < value v s {a, p} := by
    simp only [hXs]
    have h1 : value v s {a, b} = v s a + v s b := by simp [value, hab]
    have h2 : value v s {a, p} = v s a + v s p := by simp [value, Ne.symm hpa]
    rw [h1, h2]
    linarith [lt_of_not_ge hbad]
  have hsub : {a, p} ⊆ X s ∪ {p} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hXs]
  exact no_safe_preferred_return_path v X hXd hXe hmax p hp s s
    Relation.ReflTransGen.refl {a, p} hsub hsafe hgain

/-- An unenvied pair offered with a free good has a preferred two-good
deletion containing that free good. Otherwise the whole triple is safe. -/
theorem unenvied_pair_has_active_observer {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (s : Fin n) (a b : Good) (hab : a ≠ b) (hXs : X s = {a, b})
    (hsource : ∀ i, ¬ Envy v X i s) :
    ∃ w g, g ∈ X s ∧ value v w (X w) < value v w {p, g} := by
  classical
  by_contra hnone
  have hbound : ∀ i g, g ∈ X s → value v i {p, g} ≤ value v i (X i) := by
    intro i g hg
    apply le_of_not_gt
    intro h
    exact hnone ⟨i, g, hg, h⟩
  have hpa : p ≠ a := by
    intro h
    subst p
    exact hp s (by simp [hXs])
  have hpb : p ≠ b := by
    intro h
    subst p
    exact hp s (by simp [hXs])
  have hold : ∀ i, value v i {a, b} ≤ value v i (X i) := by
    intro i
    simpa [← hXs] using le_of_not_gt (hsource i)
  have hsafe : DeletionSafe v (fun i => value v i (X i)) {p, a, b} :=
    triple_safe v _ p a b hpa hpb hab
      (fun i => hbound i a (by simp [hXs]))
      (fun i => hbound i b (by simp [hXs])) hold
  have hset : {p, a, b} = X s ∪ {p} := by
    ext z
    simp only [hXs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (X s) {p} := Finset.disjoint_singleton_right.mpr (hp s)
  have hsum : value v s (X s ∪ {p}) = value v s (X s) + v s p := by
    simp only [value, Finset.sum_union hdisj, Finset.sum_singleton]
  have hgain : value v s (X s) < value v s {p, a, b} := by
    rw [hset, hsum]
    exact lt_add_of_pos_right _ (hv s p)
  apply no_safe_preferred_return_path v X hXd hXe hmax p hp s s
    Relation.ReflTransGen.refl {p, a, b} _ hsafe hgain
  intro z hz
  simpa only [hset] using hz

/-- The full source graph used by the manuscript, before restricting its
vertices to the source set. An edge carries its actual endpoint and good. -/
def SourceEdge {Agent Good : Type*} [DecidableEq Good] (v : Valuation Agent Good)
    (X : Allocation Agent Good) (p : Good) (r s : Agent) : Prop :=
  ∃ w g, Relation.ReflTransGen (Envy v X) r w ∧ g ∈ X s ∧
    value v w (X w) < value v w {p, g}

/-- A source-graph loop at an old pair is a forbidden single-label cycle. -/
theorem source_edge_no_loop {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (s : Fin n) (a b : Good) (hab : a ≠ b) (hXs : X s = {a, b}) :
    ¬ SourceEdge v X p s s := by
  rintro ⟨w, g, hpath, hg, hgain⟩
  have hnonneg := positive_nonnegative v hv
  have hbounds := old_pair_individual_bounds v X hXe s a b hab hXs
  have hgBound : ∀ i, v i g ≤ value v i (X i) := by
    intro i
    have hga : g = a ∨ g = b := by simpa [hXs] using hg
    rcases hga with rfl | rfl
    · exact (hbounds i).1
    · exact (hbounds i).2
  have hsafe : DeletionSafe v (fun i => value v i (X i)) {p, g} :=
    pair_safe v _ p g (fun i => value_nonnegative v hnonneg i (X i))
      (free_good_le v hnonneg X hXd hXe hmax p hp) hgBound
  have hsub : {p, g} ⊆ X s ∪ {p} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp
    · exact Finset.mem_union_left _ hg
  exact no_safe_preferred_return_path v X hXd hXe hmax p hp s w hpath
    {p, g} hsub hsafe hgain

/-- Every unenvied old pair has a distinct source supplying an incoming
active edge, with a concrete ordinary path as its witness. -/
theorem source_pair_has_incoming_edge {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (s : Fin n) (a b : Good) (hab : a ≠ b) (hXs : X s = {a, b})
    (hsource : ∀ i, ¬ Envy v X i s) :
    ∃ r, r ≠ s ∧ (∀ i, ¬ Envy v X i r) ∧ SourceEdge v X p r s := by
  obtain ⟨w, g, hg, hgain⟩ :=
    unenvied_pair_has_active_observer v hv X hXd hXe hmax p hp s a b hab hXs hsource
  obtain ⟨r, hr, hpath⟩ := maximal_source_ancestor v X hXd hXe hmax w
  have hedge : SourceEdge v X p r s := ⟨w, g, hpath, hg, hgain⟩
  refine ⟨r, ?_, hr, hedge⟩
  intro heq
  subst r
  exact source_edge_no_loop v hv X hXd hXe hmax p hp s a b hab hXs hedge

end EFXExcessFour

#print axioms EFXExcessFour.pair_owner_free_good_bound
#print axioms EFXExcessFour.source_pair_has_incoming_edge
