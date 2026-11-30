module

public import EFXExcessFour.ActiveGraph
public import EFXExcessFour.SingletonCollapse

/-!
# Priority records and the earliest active row

The priority-record theorem uses the actual absence of marked source edges.
The later anchor assembly keeps the separate early-dead-source exclusion
explicit; the exclusion itself must be established by physical exchanges.
-/

@[expose] public section

namespace EFXExcessFour

/-- Every allocated core good belongs to one of the three physical pairs. -/
theorem allocated_core_owner_exists {n : ℕ} {Good : Type*} [DecidableEq Good]
    (X : Allocation (Fin n) Good) (p : Good) (profile : ThreePairProfile X p)
    (f : Good) (hf : f ∈ profile.allocatedCore) :
    ∃ s, (s = profile.a ∨ s = profile.b ∨ s = profile.c) ∧ f ∈ X s := by
  simp only [ThreePairProfile.allocatedCore, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with hfx | hfa | hfy | hfb | hfd | hfe
  · subst f
    exact ⟨profile.a, Or.inl rfl, by simp [profile.bundle_a]⟩
  · subst f
    exact ⟨profile.a, Or.inl rfl, by simp [profile.bundle_a]⟩
  · subst f
    exact ⟨profile.b, Or.inr (Or.inl rfl), by simp [profile.bundle_b]⟩
  · subst f
    exact ⟨profile.b, Or.inr (Or.inl rfl), by simp [profile.bundle_b]⟩
  · subst f
    exact ⟨profile.c, Or.inr (Or.inr rfl), by simp [profile.bundle_c]⟩
  · subst f
    exact ⟨profile.c, Or.inr (Or.inr rfl), by simp [profile.bundle_c]⟩

/-- An active endpoint precedes every other vertex on a source path to it,
once all marked ordered pairs of source owners have been excluded. -/
theorem active_path_priority_record
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (r w : Fin n) (hrSource : ∀ i, ¬ Envy v X i r)
    (vertices : List (Fin n)) (path : SimpleDirectedPath (Envy v X) r w vertices)
    (hactive : CoreActive v X p profile w)
    (earlier : Fin n) (hearlier : earlier ∈ vertices) (hne : earlier ≠ w) :
    w < earlier := by
  by_contra hnot
  have hlt : earlier < w := lt_of_le_of_ne (le_of_not_gt hnot) hne
  obtain ⟨f, hf, hfavorite, hgain⟩ := coreActive_exists_favorite v X p profile w hactive
  obtain ⟨s, hsOwner, hfXs⟩ := allocated_core_owner_exists X p profile f hf
  have hrOwner := ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile r hrSource
  apply hNoMarks r s hrOwner hsOwner
  exact ⟨w, f, vertices, path, hfXs, hfavorite, hgain, earlier, hearlier, hlt⟩

theorem active_endpoint_le_source
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (r w : Fin n) (hrSource : ∀ i, ¬ Envy v X i r)
    (hreach : Relation.ReflTransGen (Envy v X) r w)
    (hactive : CoreActive v X p profile w) : w ≤ r := by
  by_cases hrw : r = w
  · exact hrw.symm.le
  · obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hreach
    exact (active_path_priority_record v hv X hXd hXe hmax p profile hNoMarks
      r w hrSource vertices path hactive r path.start_mem hrw).le

/-- The finite set of actual active rows has a least member. Its nonemptiness
comes from a preferred deletion of an actual unenvied pair plus the pool good.
-/
theorem exists_earliest_active
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a) :
    ∃ q, CoreActive v X p profile q ∧
      ∀ w, CoreActive v X p profile w → q ≤ w := by
  classical
  obtain ⟨w, g, hgA, hgain⟩ := unenvied_pair_has_active_observer v hv X hXd hXe hmax
    p profile.free profile.a profile.x profile.alpha profile.pair_a_ne profile.bundle_a haSource
  have hgCore : g ∈ profile.allocatedCore := by
    simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hgA
    rcases hgA with hgx | hga
    · subst g
      simp [ThreePairProfile.allocatedCore]
    · subst g
      simp [ThreePairProfile.allocatedCore]
  have hwActive : CoreActive v X p profile w := ⟨g, hgCore, hgain⟩
  let activeRows : Finset (Fin n) := Finset.univ.filter (CoreActive v X p profile)
  have hnonempty : activeRows.Nonempty := ⟨w, by simp [activeRows, hwActive]⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image activeRows (fun i => i) hnonempty
  refine ⟨q, (Finset.mem_filter.mp hq).2, ?_⟩
  intro i hi
  exact hmin i (by simp [activeRows, hi])

theorem earliest_active_le_nondead_source
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (q : Fin n) (hmin : ∀ w, CoreActive v X p profile w → q ≤ w)
    (r : Fin n) (hrSource : ∀ i, ¬ Envy v X i r)
    (hrLive : ¬ DeadSource v X p profile r) : q ≤ r := by
  classical
  have hwitness : ∃ w, Relation.ReflTransGen (Envy v X) r w ∧ CoreActive v X p profile w := by
    by_contra hnone
    apply hrLive
    intro w hreach hactive
    exact hnone ⟨w, hreach, hactive⟩
  obtain ⟨w, hreach, hactive⟩ := hwitness
  exact (hmin w hactive).trans
    (active_endpoint_le_source v hv X hXd hXe hmax p profile hNoMarks r w hrSource hreach hactive)

/-- The anchor assembly, with the separate early-dead-source obligation
visible as an input until its exchange proof has been completed. -/
theorem earliest_active_anchor_from_early_dead_exclusion
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (q : Fin n) (hmin : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hdead : ∀ r, (∀ i, ¬ Envy v X i r) → DeadSource v X p profile r → ¬ r < q) :
    ∀ r, (∀ i, ¬ Envy v X i r) → r ≠ q → q < r := by
  intro r hr hrq
  have hle : q ≤ r := by
    by_cases hd : DeadSource v X p profile r
    · exact le_of_not_gt (hdead r hr hd)
    · exact earliest_active_le_nondead_source v hv X hXd hXe hmax p profile hNoMarks q hmin r hr hd
  exact lt_of_le_of_ne hle (Ne.symm hrq)

end EFXExcessFour

#print axioms EFXExcessFour.active_path_priority_record
#print axioms EFXExcessFour.exists_earliest_active
