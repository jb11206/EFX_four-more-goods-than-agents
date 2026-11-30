module

public import EFXExcessFour.SourceCutPacking

/-!
# Actual source-menu acceptance implies safety at the fixed cut

A source receiving a pair in a three-block partition covers every core
individual because it accepts every actual deletion. This derives the
coverage needed by source packing, rather than assuming a bound by the
core maximum. Thus a deletion of the complementary triple cannot meet a
threshold at any row of the original shared-origin cut.
-/

@[expose] public section

namespace EFXExcessFour

/-- In a bundle with at least two goods, any given individual survives
some deletion. Actual deletion comparisons therefore bound that individual. -/
theorem individual_le_of_all_deletions
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (S : Finset Good) (hcard : 2 ≤ S.card) (bound : ℝ)
    (hdeletions : ∀ g ∈ S, value v i (S.erase g) ≤ bound) :
    ∀ g ∈ S, v i g ≤ bound := by
  classical
  intro g hg
  have hexists : ∃ h ∈ S, h ≠ g := by
    by_contra hnot
    have hsubset : S ⊆ {g} := by
      intro h hh
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact hnot ⟨h, hh, hne⟩
    have hsmall := Finset.card_le_card hsubset
    simp only [Finset.card_singleton] at hsmall
    omega
  obtain ⟨h, hh, hne⟩ := hexists
  have hsurvives : ({g} : Finset Good) ⊆ S.erase h :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne.symm, hg⟩)
  have hbound : v i g ≤ value v i (S.erase h) := by
    simpa only [value_singleton] using value_mono v hv i hsurvives
  exact hbound.trans (hdeletions h hh)

/-- This is a consequence of the actual source-row EFX comparisons, even
when the source loses relative to its old bundle. -/
theorem ThreePairProfile.accepted_menu_covers_core
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (i : Fin n) (assigned A B C : Finset Good)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hC : 2 ≤ C.card)
    (hcover : profile.core ⊆ A ∪ B ∪ C)
    (haccept : AcceptsThree v i assigned A B C) :
    profile.coreMaximum v i ≤ value v i assigned := by
  apply (profile.coreMaximum_le_iff v i _).mpr
  intro g hg
  rcases Finset.mem_union.mp (hcover hg) with hgAB | hgC
  · rcases Finset.mem_union.mp hgAB with hgA | hgB
    · exact individual_le_of_all_deletions v hv i A hA _
        (haccept A (Or.inl rfl)) g hgA
    · exact individual_le_of_all_deletions v hv i B hB _
        (haccept B (Or.inr (Or.inl rfl))) g hgB
  · exact individual_le_of_all_deletions v hv i C hC _
      (haccept C (Or.inr (Or.inr rfl))) g hgC

/-- The complementary triple of a source-feasible `(3,2,2)` core menu is
strictly deletion-safe at every actual threshold of the original shared
cut. Only the pair recipient's source-row comparisons are needed, so this
also applies when the two non-target sources exchange their menu roles. -/
theorem shared_source_menu_cut_safety
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c q right)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hqa : q < profile.a) (hqc : q < profile.c)
    (T P : Finset Good) (hTcard : T.card = 3) (hPcard : P.card = 2)
    (hQT : Disjoint ({p, profile.y} : Finset Good) T)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P) (hTP : Disjoint T P)
    (hpartition : T ∪ {p, profile.y} ∪ P = profile.core)
    (source : Fin n) (hsource : source = profile.a ∨ source = profile.c)
    (haccept : AcceptsThree v source P T {p, profile.y} P)
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) :
    ∀ g ∈ T, value v i (T.erase g) < priorityThreshold v X (profile.coreMaximum v) q i := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hpy : p ≠ profile.y := by
    have hd := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hd
    tauto
  have hQcard : 2 ≤ ({p, profile.y} : Finset Good).card := by simp [hpy]
  have hsourceCover : profile.coreMaximum v source ≤ value v source P :=
    profile.accepted_menu_covers_core v hnonneg source P T {p, profile.y} P
      (by omega) hQcard (by omega) (by rw [hpartition]) haccept
  have hTcore : T ⊆ profile.core := by
    rw [← hpartition]
    intro g hg
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hPcore : P ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right
  have hPsafe := profile.two_good_subset_safe_coreMaximum v hnonneg P hPcore hPcard
  intro g hg
  let H := T.erase g
  have hHT : H ⊆ T := Finset.erase_subset g T
  have hHcore : H ⊆ profile.core := hHT.trans hTcore
  have hHcard : H.card = 2 := by
    dsimp only [H]
    rw [Finset.card_erase_of_mem hg, hTcard]
  have hHsafe := profile.two_good_subset_safe_coreMaximum v hnonneg H hHcore hHcard
  by_contra hnot
  have haccepted : priorityThreshold v X (profile.coreMaximum v) q i ≤ value v i H :=
    le_of_not_gt hnot
  have hbounds := shared_original_cut_source_packing v hv X hXd hXe hmax p profile
    ha hb hc q left right pa pc hactive hqa hqc P H hPcore hHcore
    hQP (hQT.mono_right hHT) (hTP.symm.mono_right hHT) hPsafe hHsafe i hi haccepted
  rcases hsource with rfl | rfl
  · exact (not_lt_of_ge hsourceCover) hbounds.1
  · exact (not_lt_of_ge hsourceCover) hbounds.2

end EFXExcessFour

#print axioms EFXExcessFour.ThreePairProfile.accepted_menu_covers_core
#print axioms EFXExcessFour.shared_source_menu_cut_safety
