module

public import EFXExcessFour.Inventory
public import EFXExcessFour.TwoNonsingleton
public import EFXExcessFour.Perturbation

/-!
# The three-pair terminal profile

This module derives the terminal profile from the original maximal-allocation
hypotheses, including the two-nonsingleton escape. The later exclusions of
this profile are not assumed or asserted here. In particular this module
does not prove the all-n excess-four existence statement.
-/

@[expose] public section

namespace EFXExcessFour

theorem positive_generic_terminal_profile {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation (Fin n) (Fin (n + 4))) (hv : Positive v) (hgen : Generic v)
    (X : Allocation (Fin n) (Fin (n + 4)))
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hinc : ¬ Complete X) :
    (pool X).card = 1 ∧ (nonsingletonOwners X).card = 3 ∧
      (∀ i, (X i).card = 1 ∨ (X i).card = 2) := by
  classical
  obtain ⟨g, hg⟩ := exists_free_of_not_complete X hinc
  have hne := maximal_bundles_nonempty v hv X hXd hXe hmax g hg
  obtain ⟨a, b, hab, _, _, ha, hb⟩ :=
    exists_two_nonsingleton_sources hn v hv X hXd hXe hmax g hg
  have hpair : ({a, b} : Finset (Fin n)) ⊆ nonsingletonOwners X := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hia | hib
    · subst i
      exact (mem_nonsingletonOwners X a).mpr ha
    · subst i
      exact (mem_nonsingletonOwners X b).mpr hb
  have htwo : 2 ≤ (nonsingletonOwners X).card := by
    simpa [hab] using Finset.card_le_card hpair
  have hnotTwo : (nonsingletonOwners X).card ≠ 2 := by
    intro heq
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp heq
    apply two_nonsingleton_escape v hv hgen X hXd hXe hmax g hg a b hab
    intro i hia hib
    have hnot : i ∉ nonsingletonOwners X := by simp [hset, hia, hib]
    have hsmall : ¬ 2 ≤ (X i).card := by simpa using hnot
    have hpos : 0 < (X i).card := Finset.card_pos.mpr (hne i)
    have hone : (X i).card = 1 := by omega
    exact Finset.card_eq_one.mp hone
  have hthree : 3 ≤ (nonsingletonOwners X).card := by omega
  exact terminal_shape_of_three_nonsingletons X hXd hinc hne hthree

/-- This is an unconditional existence theorem for n=1 and n=2, including
zero-valued goods. The n≥3 terminal-profile exclusion is a separate task. -/
theorem excess_four_for_at_most_two_agents (n : ℕ) (hn : 1 ≤ n) (hsmall : n ≤ 2)
    (v : Valuation (Fin n) (Fin (n + 4))) (hv : Nonnegative v) :
    ∃ X : Allocation (Fin n) (Fin (n + 4)),
      DisjointBundles X ∧ Complete X ∧ EFX v X := by
  apply generic_existence_implies_nonnegative _ v hv
  intro w hw hgen
  classical
  by_contra hnone
  obtain ⟨X, hXd, hXe, hmax⟩ := exists_lex_maximal w
  have hinc : ¬ Complete X := fun hc => hnone ⟨X, hXd, hc, hXe⟩
  obtain ⟨_, hthree, _⟩ :=
    positive_generic_terminal_profile hn w hw hgen X hXd hXe hmax hinc
  have hcard : (nonsingletonOwners X).card ≤ n := by
    simpa using Finset.card_le_univ (nonsingletonOwners X)
  omega

end EFXExcessFour

#print axioms EFXExcessFour.positive_generic_terminal_profile
#print axioms EFXExcessFour.excess_four_for_at_most_two_agents
