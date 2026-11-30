module

public import EFXExcessFour.Core

/-!
# Physical inventories and the excess-four counting step

These statements count the actual goods in disjoint bundles. The terminal
shape theorem below requires at least three nonsingleton owners; establishing
that hypothesis is the separate two-nonsingleton escape argument.
-/

@[expose] public section

namespace EFXExcessFour

open Finset

def allocatedGoods {Agent Good : Type*} [Fintype Agent] [DecidableEq Good]
    (X : Allocation Agent Good) : Finset Good := univ.biUnion X

def pool {Agent Good : Type*} [Fintype Agent] [Fintype Good] [DecidableEq Good]
    (X : Allocation Agent Good) : Finset Good := univ \ allocatedGoods X

noncomputable def nonsingletonOwners {Agent Good : Type*} [Fintype Agent]
    (X : Allocation Agent Good) : Finset Agent := by
  classical
  exact univ.filter (fun i => 2 ≤ (X i).card)

@[simp] theorem mem_pool {Agent Good : Type*}
    [Fintype Agent] [Fintype Good] [DecidableEq Good]
    (X : Allocation Agent Good) (g : Good) : g ∈ pool X ↔ Free X g := by
  classical
  simp [pool, allocatedGoods, Free]

@[simp] theorem mem_nonsingletonOwners {Agent Good : Type*} [Fintype Agent]
    (X : Allocation Agent Good) (i : Agent) :
    i ∈ nonsingletonOwners X ↔ 2 ≤ (X i).card := by
  classical
  simp [nonsingletonOwners]

/-- Pairwise disjointness is used here to count allocated goods exactly once. -/
theorem pool_card_add_bundle_cards {Agent Good : Type*}
    [Fintype Agent] [Fintype Good] [DecidableEq Good]
    (X : Allocation Agent Good) (hX : DisjointBundles X) :
    (pool X).card + ∑ i, (X i).card = Fintype.card Good := by
  classical
  have hd : (↑(univ : Finset Agent) : Set Agent).PairwiseDisjoint X := by
    intro i hi j hj hij
    exact hX hij
  have ha : (allocatedGoods X).card = ∑ i, (X i).card := by
    exact Finset.card_biUnion hd
  rw [← ha]
  exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)

theorem pool_card_positive_of_incomplete {Agent Good : Type*}
    [Fintype Agent] [Fintype Good] [DecidableEq Good]
    (X : Allocation Agent Good) (hX : ¬ Complete X) : 1 ≤ (pool X).card := by
  classical
  have hg : ∃ g, Free X g := by
    unfold Complete at hX
    push Not at hX
    exact hX
  obtain ⟨g, hg⟩ := hg
  exact Finset.card_pos.mpr ⟨g, (mem_pool X g).mpr hg⟩

theorem nonsingleton_count_le_excess {Agent Good : Type*} [Fintype Agent]
    (X : Allocation Agent Good) :
    (nonsingletonOwners X).card ≤ ∑ i, ((X i).card - 1) := by
  classical
  calc
    (nonsingletonOwners X).card = ∑ i ∈ nonsingletonOwners X, 1 := by simp
    _ ≤ ∑ i ∈ nonsingletonOwners X, ((X i).card - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (mem_nonsingletonOwners X i).mp hi
      omega
    _ ≤ ∑ i, ((X i).card - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)

/-- The counting part of the terminal-profile proposition, for actual
disjoint allocations of exactly n+4 goods. -/
theorem terminal_shape_of_three_nonsingletons {n : ℕ}
    (X : Allocation (Fin n) (Fin (n + 4))) (hXd : DisjointBundles X)
    (hinc : ¬ Complete X) (hne : ∀ i, (X i).Nonempty)
    (hthree : 3 ≤ (nonsingletonOwners X).card) :
    (pool X).card = 1 ∧ (nonsingletonOwners X).card = 3 ∧
      (∀ i, (X i).card = 1 ∨ (X i).card = 2) := by
  classical
  have hsize : ∀ i, 1 ≤ (X i).card := fun i => Finset.card_pos.mpr (hne i)
  have hcount : (pool X).card + ∑ i, ((X i).card - 1) = 4 := by
    apply excess_four_count (fun i => (X i).card) hsize
    simpa using pool_card_add_bundle_cards X hXd
  have hfree := pool_card_positive_of_incomplete X hinc
  have hle := nonsingleton_count_le_excess X
  obtain ⟨hpool, hexcess⟩ := excess_four_saturated hfree (hthree.trans hle) hcount
  have hns : (nonsingletonOwners X).card = 3 := by omega
  refine ⟨hpool, hns, ?_⟩
  let indicator : Fin n → ℕ := fun i => if 2 ≤ (X i).card then 1 else 0
  have hind : ∑ i, indicator i = (nonsingletonOwners X).card := by
    calc
      (∑ i, indicator i) = ∑ i ∈ nonsingletonOwners X, 1 := by
        rw [nonsingletonOwners, Finset.sum_filter]
      _ = (nonsingletonOwners X).card := by simp
  have hpoint : ∀ i, indicator i ≤ (X i).card - 1 := by
    intro i
    by_cases hi : 2 ≤ (X i).card
    · simpa only [indicator, ite_eq_left hi] using (show 1 ≤ (X i).card - 1 by omega)
    · simp [indicator, hi]
  intro i
  have hsmall : (X i).card ≤ 2 := by
    by_contra hbad
    have hi2 : 2 ≤ (X i).card := by omega
    have hstrict : indicator i < (X i).card - 1 := by
      simp only [indicator, ite_eq_left hi2]
      omega
    have hlt : (∑ j, indicator j) < ∑ j, ((X j).card - 1) :=
      Finset.sum_lt_sum (fun j _ => hpoint j) ⟨i, Finset.mem_univ i, hstrict⟩
    rw [hind, hns, hexcess] at hlt
    omega
  have := hsize i
  omega

end EFXExcessFour

#print axioms EFXExcessFour.pool_card_add_bundle_cards
#print axioms EFXExcessFour.terminal_shape_of_three_nonsingletons
