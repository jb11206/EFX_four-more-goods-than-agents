module

public import Mathlib

/-!
# Exact EFX specification and basic exchange lemmas

The intended excess-four existence statement is defined below as a proposition.
It is not asserted as a proved theorem in this module. The results in this
file establish foundational consequences under their explicitly stated hypotheses.
Every physical good is eligible for deletion, including goods valued at zero.
-/

@[expose] public section

namespace EFXExcessFour

open Finset

abbrev Valuation (Agent Good : Type*) := Agent → Good → ℝ
abbrev Allocation (Agent Good : Type*) := Agent → Finset Good

def value {Agent Good : Type*} (v : Valuation Agent Good)
    (i : Agent) (S : Finset Good) : ℝ :=
  S.sum (v i)

def Nonnegative {Agent Good : Type*} (v : Valuation Agent Good) : Prop :=
  ∀ i g, 0 ≤ v i g

def Positive {Agent Good : Type*} (v : Valuation Agent Good) : Prop :=
  ∀ i g, 0 < v i g

def Generic {Agent Good : Type*} (v : Valuation Agent Good) : Prop :=
  ∀ i, Function.Injective (value v i)

def DisjointBundles {Agent Good : Type*} (X : Allocation Agent Good) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → Disjoint (X i) (X j)

def Complete {Agent Good : Type*} (X : Allocation Agent Good) : Prop :=
  ∀ g, ∃ i, g ∈ X i

def EFX {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good) : Prop :=
  ∀ i j g, g ∈ X j → value v i ((X j).erase g) ≤ value v i (X i)

def DeletionSafe {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (P : Finset Good) : Prop :=
  ∀ i g, g ∈ P → value v i (P.erase g) ≤ floor i

def Free {Agent Good : Type*} (X : Allocation Agent Good) (g : Good) : Prop :=
  ∀ i, g ∉ X i

def Envy {Agent Good : Type*} (v : Valuation Agent Good)
    (X : Allocation Agent Good) (i j : Agent) : Prop :=
  value v i (X i) < value v i (X j)

def LexImproves {n : ℕ} (u w : Fin n → ℝ) : Prop :=
  ∃ k, (∀ i, i < k → w i = u i) ∧ u k < w k

/-- The exact intended all-n theorem. This declaration is a statement, not a proof. -/
def ExcessFourStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ v : Valuation (Fin n) (Fin (n + 4)), Nonnegative v →
      ∃ X : Allocation (Fin n) (Fin (n + 4)),
        DisjointBundles X ∧ Complete X ∧ EFX v X

@[simp] theorem value_empty {Agent Good : Type*} (v : Valuation Agent Good)
    (i : Agent) : value v i ∅ = 0 := by
  simp [value]

@[simp] theorem value_singleton {Agent Good : Type*} (v : Valuation Agent Good)
    (i : Agent) (g : Good) : value v i {g} = v i g := by
  simp [value]

theorem value_nonnegative {Agent Good : Type*} (v : Valuation Agent Good)
    (hv : Nonnegative v) (i : Agent) (S : Finset Good) : 0 ≤ value v i S := by
  exact Finset.sum_nonneg (fun g _ => hv i g)

theorem value_mono {Agent Good : Type*} (v : Valuation Agent Good)
    (hv : Nonnegative v) (i : Agent) {S T : Finset Good} (hST : S ⊆ T) :
    value v i S ≤ value v i T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun g _ _ => hv i g)

theorem positive_nonnegative {Agent Good : Type*} (v : Valuation Agent Good)
    (hv : Positive v) : Nonnegative v := by
  intro i g
  exact (hv i g).le

theorem empty_allocation_efx {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) : EFX v (fun _ => ∅) := by
  intro i j g hg
  simp at hg

theorem empty_allocation_disjoint {Agent Good : Type*} :
    DisjointBundles (fun (_ : Agent) => (∅ : Finset Good)) := by
  intro i j hij
  exact Finset.disjoint_empty_left _

/-- Every old target is deletion-safe at the old utilities. -/
theorem old_bundle_safe {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good) (hX : EFX v X)
    (j : Agent) : DeletionSafe v (fun i => value v i (X i)) (X j) := by
  intro i g hg
  exact hX i j g hg

/-- The generic utility-floor argument used in every safe exchange. -/
theorem efx_of_safe_targets {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (Y : Allocation Agent Good) (floor : Agent → ℝ)
    (hsafe : ∀ j, DeletionSafe v floor (Y j))
    (hfloor : ∀ i, floor i ≤ value v i (Y i)) : EFX v Y := by
  intro i j g hg
  exact (hsafe j i g hg).trans (hfloor i)

theorem singleton_safe {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ)
    (hfloor : ∀ i, 0 ≤ floor i) (g : Good) :
    DeletionSafe v floor {g} := by
  intro i h hh
  have hhg : h = g := Finset.mem_singleton.mp hh
  subst h
  simpa [value] using hfloor i

/-- Minimum cardinality is taken over all observers, not just the champion. -/
theorem exists_champion {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (S : Finset Good)
    (hpreferred : ∃ i P, P ⊆ S ∧ floor i < value v i P) :
    ∃ i P, P ⊆ S ∧ floor i < value v i P ∧ DeletionSafe v floor P := by
  classical
  let goodSize : ℕ → Prop := fun k =>
    ∃ (i : Agent) (P : Finset Good), P ⊆ S ∧ P.card = k ∧ floor i < value v i P
  have hex : ∃ k, goodSize k := by
    obtain ⟨i, P, hPS, hi⟩ := hpreferred
    exact ⟨P.card, i, P, hPS, rfl, hi⟩
  obtain ⟨i, P, hPS, hcard, hi⟩ := Nat.find_spec hex
  refine ⟨i, P, hPS, hi, ?_⟩
  intro j g hg
  by_contra hbad
  have hsmall : (P.erase g).card < Nat.find hex := by
    rw [← hcard]
    exact Finset.card_erase_lt_of_mem hg
  have hgood : goodSize (P.erase g).card :=
    ⟨j, P.erase g, (Finset.erase_subset g P).trans hPS, rfl, lt_of_not_ge hbad⟩
  exact (Nat.find_min hex hsmall) hgood

/-- EFX transfers back whenever all strict subset comparisons are preserved. -/
theorem efx_transfer_of_strict_preservation {Agent Good : Type*} [DecidableEq Good]
    (v w : Valuation Agent Good) (X : Allocation Agent Good)
    (hpreserve : ∀ i S T, value v i S < value v i T → value w i S < value w i T)
    (hX : EFX w X) : EFX v X := by
  intro i j g hg
  by_contra hbad
  have hv : value v i (X i) < value v i ((X j).erase g) := lt_of_not_ge hbad
  exact (not_lt_of_ge (hX i j g hg)) (hpreserve i _ _ hv)

/-- A different old singleton received above the old floor gives a strict old envy edge. -/
theorem reassigned_singleton_strict {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v) (i : Agent)
    (S : Finset Good) (g : Good) (hne : S ≠ {g})
    (hfloor : value v i S ≤ v i g) : value v i S < v i g := by
  have hneval : value v i S ≠ v i g := by
    intro heq
    apply hne
    apply hgeneric i
    simpa using heq
  exact lt_of_le_of_ne hfloor hneval

/-- A single agent can receive all goods, with the all-physical-deletions convention. -/
theorem exists_efx_one_agent {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin 1) Good) (hv : Nonnegative v) :
    ∃ X : Allocation (Fin 1) Good, DisjointBundles X ∧ Complete X ∧ EFX v X := by
  refine ⟨fun _ => Finset.univ, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro g
    exact ⟨0, Finset.mem_univ g⟩
  · intro i j g hg
    exact value_mono v hv i (Finset.erase_subset g Finset.univ)

/-- The counting identity used after all bundles have been shown nonempty. -/
theorem excess_four_count {n free : ℕ} (sizes : Fin n → ℕ)
    (hnonempty : ∀ i, 1 ≤ sizes i)
    (hcount : free + ∑ i, sizes i = n + 4) :
    free + ∑ i, (sizes i - 1) = 4 := by
  have hsplit : (∑ i, sizes i) = (∑ i, (sizes i - 1)) + n := by
    calc
      (∑ i, sizes i) = ∑ i, ((sizes i - 1) + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Nat.sub_add_cancel (hnonempty i)).symm
      _ = (∑ i, (sizes i - 1)) + n := by simp [Finset.sum_add_distrib]
  omega

/-- Four units of excess with at least three positive bundle excesses force
one free good and exactly three units of allocated excess. -/
theorem excess_four_saturated {free allocated : ℕ}
    (hf : 1 ≤ free) (ha : 3 ≤ allocated) (h : free + allocated = 4) :
    free = 1 ∧ allocated = 3 := by
  omega

end EFXExcessFour
