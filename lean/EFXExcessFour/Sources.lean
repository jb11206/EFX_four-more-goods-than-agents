module

public import EFXExcessFour.Endgame
public import EFXExcessFour.PathExchange

@[expose] public section

namespace EFXExcessFour

theorem exists_free_of_not_complete {Agent Good : Type*}
    (X : Allocation Agent Good) (h : ¬ Complete X) : ∃ g, Free X g := by
  classical
  unfold Complete at h
  push Not at h
  exact h

/-- An unenvied singleton could absorb a free good, contradicting maximality. -/
theorem singleton_has_envier {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (i : Fin n) (a : Good) (hXi : X i = {a}) :
    ∃ j, Envy v X j i := by
  classical
  by_contra hnone
  have hnoenvy : ∀ j, value v j (X i) ≤ value v j (X j) := by
    intro j
    apply le_of_not_gt
    intro hj
    exact hnone ⟨j, hj⟩
  have hap : a ≠ p := by
    intro heq
    subst p
    apply hp i
    simp [hXi]
  have hsafe : DeletionSafe v (fun j => value v j (X j)) {a, p} := by
    apply pair_safe v _ a p
    · intro j
      exact value_nonnegative v (positive_nonnegative v hv) j (X j)
    · intro j
      simpa [hXi] using hnoenvy j
    · intro j
      exact free_good_le v (positive_nonnegative v hv) X hXd hXe hmax p hp j
  have hgain : value v i (X i) < value v i {a, p} := by
    simp only [hXi, value_singleton]
    have hsum : value v i {a, p} = v i a + v i p := by
      simp [value, hap]
    rw [hsum]
    linarith [hv i p]
  have hdisjoint : DisjointBundles (Function.update X i {a, p}) := by
    apply disjoint_update X hXd i {a, p}
    intro j hji
    apply Finset.disjoint_left.mpr
    intro z hz hzj
    rcases Finset.mem_insert.mp hz with hza | hzp
    · subst z
      exact Finset.disjoint_left.mp (hXd (Ne.symm hji)) (by simp [hXi]) hzj
    · have hzp' : z = p := Finset.mem_singleton.mp hzp
      subst z
      exact hp j hzj
  exact hmax _ hdisjoint (efx_update v X hXe i {a, p} hsafe hgain.le)
    (lex_improves_update v X i {a, p} hgain)

/-- Every source of the old envy graph has at least two goods. -/
theorem source_has_at_least_two_goods {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (i : Fin n) (hsource : ∀ j, ¬ Envy v X j i) : 2 ≤ (X i).card := by
  have hpos : 0 < (X i).card :=
    Finset.card_pos.mpr (maximal_bundles_nonempty v hv X hXd hXe hmax p hp i)
  have hne : (X i).card ≠ 1 := by
    intro hone
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    obtain ⟨j, hj⟩ := singleton_has_envier v hv X hXd hXe hmax p hp i a ha
    exact hsource j hj
  omega

/-- Positivity guarantees an actual preferred subset of any bundle offered
together with a free good. The returned subset is safe for every observer. -/
theorem offered_bundle_has_champion {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Positive v)
    (X : Allocation Agent Good) (g : Good) (hg : Free X g) (s : Agent) :
    ∃ t D, D ⊆ X s ∪ {g} ∧ value v t (X t) < value v t D ∧
      DeletionSafe v (fun i => value v i (X i)) D := by
  apply exists_champion v (fun i => value v i (X i)) (X s ∪ {g})
  refine ⟨s, X s ∪ {g}, Finset.Subset.refl _, ?_⟩
  have hdisj : Disjoint (X s) {g} := Finset.disjoint_singleton_right.mpr (hg s)
  have hsum : value v s (X s ∪ {g}) = value v s (X s) + v s g := by
    simp only [value, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [hsum]
  exact lt_add_of_pos_right _ (hv s g)

/-- Every offered bundle has a champion reached from a different old source.
In particular the old envy graph cannot have a unique source. -/
theorem exists_source_distinct_from {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (g : Good) (hg : Free X g) (s : Fin n) :
    ∃ t, t ≠ s ∧ (∀ i, ¬ Envy v X i t) := by
  obtain ⟨c, D, hsub, hgain, hsafe⟩ := offered_bundle_has_champion v hv X g hg s
  obtain ⟨t, ht, hpath⟩ := maximal_source_ancestor v X hXd hXe hmax c
  refine ⟨t, ?_, ht⟩
  intro hts
  subst t
  exact no_safe_preferred_return_path v X hXd hXe hmax g hg s c hpath D hsub hsafe hgain

/-- A nonempty agent set and a free good force two distinct unenvied bundles,
each containing at least two physical goods. -/
theorem exists_two_nonsingleton_sources {n : ℕ} {Good : Type*} [DecidableEq Good]
    (hn : 1 ≤ n) (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (g : Good) (hg : Free X g) :
    ∃ a b : Fin n, a ≠ b ∧ (∀ i, ¬ Envy v X i a) ∧
      (∀ i, ¬ Envy v X i b) ∧ 2 ≤ (X a).card ∧ 2 ≤ (X b).card := by
  obtain ⟨a, ha, _⟩ := maximal_source_ancestor v X hXd hXe hmax ⟨0, by omega⟩
  obtain ⟨b, hba, hb⟩ := exists_source_distinct_from v hv X hXd hXe hmax g hg a
  exact ⟨a, b, hba.symm, ha, hb,
    source_has_at_least_two_goods v hv X hXd hXe hmax g hg a ha,
    source_has_at_least_two_goods v hv X hXd hXe hmax g hg b hb⟩

end EFXExcessFour

#print axioms EFXExcessFour.singleton_has_envier
#print axioms EFXExcessFour.source_has_at_least_two_goods
#print axioms EFXExcessFour.exists_two_nonsingleton_sources
