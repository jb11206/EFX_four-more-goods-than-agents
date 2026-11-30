module

public import EFXExcessFour.OwnFavouriteDead

/-! # A source-c guard forces the normalized target source to be dead -/

@[expose] public section

namespace EFXExcessFour

/-- The priority gate makes b the earliest source. Its normalized global
favourite y belongs to its own pair, so the complete reanchoring theorem
forces deadness of the actual b region. -/
theorem source_guard_target_dead
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (cfg : SourceGuardConfiguration v X p profile) :
    DeadSource v X p profile profile.b := by
  obtain ⟨hba, hbc⟩ := source_c_guard_priority v hv X hXd hXe hmax hnone p profile ha hb hc cfg
  have hNoMarksSwap : ∀ r s,
      (r = profile.swapAB.a ∨ r = profile.swapAB.b ∨ r = profile.swapAB.c) →
      (s = profile.swapAB.a ∨ s = profile.swapAB.b ∨ s = profile.swapAB.c) →
      ¬ MarkedSourceEdge v X p profile.swapAB r s := by
    intro r s hr hs hmark
    have hrOld : r = profile.a ∨ r = profile.b ∨ r = profile.c := by
      change r = profile.b ∨ r = profile.a ∨ r = profile.c at hr
      tauto
    have hsOld : s = profile.a ∨ s = profile.b ∨ s = profile.c := by
      change s = profile.b ∨ s = profile.a ∨ s = profile.c at hs
      tauto
    exact hNoMarks r s hrOld hsOld
      (markedSourceEdge_of_same_core v X p profile.swapAB profile profile.allocatedCore_swapAB.symm hmark)
  have hOwn : ∃ f ∈ X profile.swapAB.a,
      ∀ g ∈ profile.swapAB.core, v profile.swapAB.a g ≤ v profile.swapAB.a f := by
    refine ⟨profile.y, ?_, ?_⟩
    · change profile.y ∈ X profile.b
      simp [profile.bundle_b]
    · intro g hg
      rw [profile.swapAB.core_eq_insert_allocatedCore,
        profile.allocatedCore_swapAB, ← profile.core_eq_insert_allocatedCore] at hg
      exact cfg.target_favourite g hg
  have hdead := earliest_own_favourite_source_dead v hv X hXd hXe hmax hnone p profile.swapAB
    hb ha hc hNoMarksSwap hba hbc hOwn
  intro w hw hactive
  apply hdead w hw
  obtain ⟨f, hf, hgain⟩ := hactive
  refine ⟨f, ?_, hgain⟩
  rw [profile.allocatedCore_swapAB]
  exact hf

end EFXExcessFour

#print axioms EFXExcessFour.source_guard_target_dead
