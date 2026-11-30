module

public import EFXExcessFour.SharedSecondPrivate
public import EFXExcessFour.SharedOtherEntryGuard
public import EFXExcessFour.SharedOriginalGuard

/-! Old nonsource guards are supported by the actual shared entry. -/

@[expose] public section

namespace EFXExcessFour

theorem two_subset_three_cases {Good : Type*} [DecidableEq Good]
    (a b c : Good) (D : Finset Good) (hD : D ⊆ {a, b, c}) (hcard : D.card = 2) :
    D = {a, b} ∨ D = {a, c} ∨ D = {b, c} := by
  obtain ⟨g, h, hne, hpair⟩ := Finset.card_eq_two.mp hcard
  have hg : g ∈ ({a, b, c} : Finset Good) := hD (by simp [hpair])
  have hh : h ∈ ({a, b, c} : Finset Good) := hD (by simp [hpair])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg hh
  rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl
  all_goals first
    | exact (hne rfl).elim
    | exact Or.inl hpair
    | exact Or.inr (Or.inl hpair)
    | exact Or.inr (Or.inr hpair)
    | exact Or.inl (hpair.trans (Finset.pair_comm _ _))
    | exact Or.inr (Or.inl (hpair.trans (Finset.pair_comm _ _)))
    | exact Or.inr (Or.inr (hpair.trans (Finset.pair_comm _ _)))

/-- Every original nonsource guard of the residual triple is reached
from the actual h owner. The only remaining labels are alpha/y and y/e;
the latter is discharged by the attainable-source matching kernel. -/
theorem shared_residual_guard_supported
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hia : i ≠ profile.a) (_hib : i ≠ profile.b) (hic : i ≠ profile.c)
    (D : Finset Good) (hD : D ⊆ profile.sharedResidual) (hcard : D.card = 2)
    (hgain : value v i (X i) < value v i D) :
    Relation.ReflTransGen (Envy v X) data.entryH i ∧
      (D = {profile.alpha, profile.y} ∨ D = {profile.y, profile.e}) := by
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hiB
    exact not_lt_of_ge (shared_b_residual_pair_bound v hv X hXd hXe hmax p profile data
      i hiB D hD hcard.le) hgain
  have hiC : Relation.ReflTransGen (Envy v X) profile.c i := by
    by_contra hnotC
    exact not_lt_of_ge (shared_unique_a_residual_pair_bound v hv X hXd hXe hmax p profile data hnone
      i hia hnotB hnotC D hD hcard) hgain
  have hH := shared_c_preferred_residual_is_h_supported v hv X hXd hXe hmax p profile data hnone
    i hiC hic D hD hcard hgain
  refine ⟨hH, ?_⟩
  rcases two_subset_three_cases profile.alpha profile.y profile.e D hD hcard with h | h | h
  · exact Or.inl h
  · rw [h] at hgain
    exact (not_lt_of_ge (shared_c_alpha_e_bound v hv X hXd hXe hmax p profile data i hiC) hgain).elim
  · exact Or.inr h

theorem exists_shared_original_h_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ i, Relation.ReflTransGen (Envy v X) data.entryH i ∧
      (value v i (X i) < value v i {profile.y, profile.alpha} ∨
        value v i (X i) < value v i {profile.y, profile.e}) := by
  obtain ⟨i, D, hia, hib, hic, hD, hcard, hgain⟩ :=
    exists_shared_original_residual_guard v hv X hXd hXe hmax p profile data hnone
  obtain ⟨hH, hlabel⟩ := shared_residual_guard_supported v hv X hXd hXe hmax p profile data hnone
    i hia hib hic D hD hcard hgain
  refine ⟨i, hH, ?_⟩
  rcases hlabel with h | h
  · left
    simpa only [h, Finset.pair_comm] using hgain
  · right
    simpa only [h] using hgain

/-- Assembly after the separately proved y/e kernel exclusion. -/
theorem exists_shared_y_alpha_guard_of_y_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hYe : ∀ i, Relation.ReflTransGen (Envy v X) data.entryH i →
      value v i {profile.y, profile.e} ≤ value v i (X i)) :
    ∃ i, Relation.ReflTransGen (Envy v X) data.entryH i ∧
      value v i (X i) < value v i {profile.y, profile.alpha} := by
  obtain ⟨i, hi, hgain | hgain⟩ := exists_shared_original_h_guard v hv X hXd hXe hmax p profile data hnone
  · exact ⟨i, hi, hgain⟩
  · exact (not_lt_of_ge (hYe i hi) hgain).elim

end EFXExcessFour

#print axioms EFXExcessFour.shared_residual_guard_supported
#print axioms EFXExcessFour.exists_shared_original_h_guard
