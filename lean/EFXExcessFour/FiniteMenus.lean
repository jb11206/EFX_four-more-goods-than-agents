module

public import EFXExcessFour.Core

/-!
# Best physical pairs in a finite menu

The maximum ranges over actual two-element subsets. Nonnegative additivity
then makes a best pair cover every individual good in its finite menu.
-/

@[expose] public section

namespace EFXExcessFour

def BestPairWithin {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (S D : Finset Good) : Prop :=
  D ⊆ S ∧ D.card = 2 ∧ ∀ E, E ⊆ S → E.card = 2 → value v i E ≤ value v i D

theorem exists_best_pair_within {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (S : Finset Good)
    (hexists : ∃ D, D ⊆ S ∧ D.card = 2) : ∃ D, BestPairWithin v i S D := by
  classical
  let candidates := S.powerset.filter (fun D => D.card = 2)
  have hnonempty : candidates.Nonempty := by
    obtain ⟨D, hDS, hDcard⟩ := hexists
    refine ⟨D, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hDS, hDcard⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image candidates (fun E => value v i E) hnonempty
  have hDS : D ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hDcard : D.card = 2 := (Finset.mem_filter.mp hD).2
  refine ⟨D, hDS, hDcard, ?_⟩
  intro E hES hEcard
  exact hmax E (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hES, hEcard⟩)

theorem best_pair_covers_individuals {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent) (S D : Finset Good)
    (hbest : BestPairWithin v i S D) : ∀ g ∈ S, v i g ≤ value v i D := by
  classical
  intro g hgS
  by_cases hgD : g ∈ D
  · simpa only [value_singleton] using
      value_mono v hv i (Finset.singleton_subset_iff.mpr hgD)
  · have hDnonempty : D.Nonempty := Finset.card_pos.mp (by rw [hbest.2.1]; decide)
    obtain ⟨h, hhD⟩ := hDnonempty
    have hgh : g ≠ h := by
      intro heq
      subst h
      exact hgD hhD
    have hpairSub : ({g, h} : Finset Good) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzg | hzh
      · subst z
        exact hgS
      · subst z
        exact hbest.1 hhD
    have hpairCard : ({g, h} : Finset Good).card = 2 := by simp [hgh]
    have hgPair : ({g} : Finset Good) ⊆ {g, h} := by simp
    have hgBound : v i g ≤ value v i {g, h} := by
      simpa only [value_singleton] using value_mono v hv i hgPair
    exact hgBound.trans (hbest.2.2 {g, h} hpairSub hpairCard)

/-- A strict bound on the selected largest pair bounds every physical pair
and every individual in the menu. -/
theorem best_pair_strict_menu_bound {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent) (S D : Finset Good)
    (hbest : BestPairWithin v i S D) (bound : ℝ) (hlt : value v i D < bound) :
    (∀ E, E ⊆ S → E.card = 2 → value v i E < bound) ∧
      (∀ g ∈ S, v i g < bound) := by
  constructor
  · intro E hES hEcard
    exact (hbest.2.2 E hES hEcard).trans_lt hlt
  · intro g hgS
    exact (best_pair_covers_individuals v hv i S D hbest g hgS).trans_lt hlt

end EFXExcessFour

#print axioms EFXExcessFour.exists_best_pair_within
#print axioms EFXExcessFour.best_pair_covers_individuals
