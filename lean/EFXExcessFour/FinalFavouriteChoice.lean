module

public import EFXExcessFour.FinalPairDispatch
public import EFXExcessFour.FinalRestoreTests
public import EFXExcessFour.SharedHolderPairs
public import EFXExcessFour.SharedPriorities

/-! Every one of the four possible optimal pair labels leaves a source favourite. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

set_option maxHeartbeats 600000 in
omit [Fintype Good] in
theorem remaining_source_favourite (data : SharedEntryData v X p profile)
    (P : Finset Good)
    (hP : P = {profile.x, profile.y} ∨ P = {profile.x, profile.beta} ∨
      P = {profile.alpha, profile.y} ∨ P = {profile.alpha, profile.beta})
    (hC : ∃ f ∈ ({profile.beta, profile.e} : Finset Good),
      ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f) :
    ∃ (d : Fin 3) (f : Good), d ≠ 0 ∧ f ∈ data.matchingCore \ P ∧
      (∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hyx : profile.y ≠ profile.x := by tauto
  have hyα : profile.y ≠ profile.alpha := by tauto
  have hyβ : profile.y ≠ profile.beta := by tauto
  have hβx : profile.beta ≠ profile.x := by tauto
  have hβa : profile.beta ≠ profile.alpha := by tauto
  have hβy : profile.beta ≠ profile.y := by tauto
  have hex : profile.e ≠ profile.x := by tauto
  have hea : profile.e ≠ profile.alpha := by tauto
  have hey : profile.e ≠ profile.y := by tauto
  have hyL : profile.y ∈ data.matchingCore := by rw [data.matchingCore_eq]; simp
  have hcaseB : P = {profile.x, profile.beta} ∨ P = {profile.alpha, profile.beta} →
      ∃ (d : Fin 3) (f : Good), d ≠ 0 ∧ f ∈ data.matchingCore \ P ∧
        (∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f) := by
    intro h
    refine ⟨1, profile.y, by decide, Finset.mem_sdiff.mpr ⟨hyL, ?_⟩, data.favourite_b⟩
    rcases h with rfl | rfl
    · simp [hyx, hyβ]
    · simp [hyα, hyβ]
  have hcaseC : P = {profile.x, profile.y} ∨ P = {profile.alpha, profile.y} →
      ∃ (d : Fin 3) (f : Good), d ≠ 0 ∧ f ∈ data.matchingCore \ P ∧
        (∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f) := by
    intro h
    obtain ⟨f, hf, hfavorite⟩ := hC
    refine ⟨2, f, by decide, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hfavorite⟩
    · rw [data.matchingCore_eq]
      rcases Finset.mem_insert.mp hf with hfb | hfe
      · rw [hfb]
        simp
      · rw [Finset.mem_singleton.mp hfe]
        simp
    · rcases Finset.mem_insert.mp hf with rfl | hfe
      · rcases h with rfl | rfl
        · simp [hβx, hβy]
        · simp [hβa, hβy]
      · have hfe' := Finset.mem_singleton.mp hfe
        subst f
        rcases h with rfl | rfl
        · simp [hex, hey]
        · simp [hea, hey]
  rcases hP with h | h | h | h
  · exact hcaseC (Or.inl h)
  · exact hcaseB (Or.inl h)
  · exact hcaseC (Or.inr h)
  · exact hcaseB (Or.inr h)

theorem ranked_fixed_matching_deletions (ranked : RankedSharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (P : Finset Good) (hP : P ⊆ ranked.toSharedEntryData.matchingCore) (hPc : P.card = 2) :
    ∀ g ∈ ranked.toSharedEntryData.matchingCore \ P,
      value v ranked.s ((ranked.toSharedEntryData.matchingCore \ P).erase g) ≤
        value v ranked.s {p, profile.d} := by
  intro g hg
  apply le_of_lt
  apply shared_holder_complement_pair_bound v hv X hXd hXe hmax p profile
    ranked.toSharedEntryData hnone ranked.favourite_c_at_s
  · intro z hz
    have hzL := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).1
    simpa only [ranked.toSharedEntryData.matchingCore_eq] using hzL
  · rw [Finset.card_erase_of_mem hg,
      ranked.toSharedEntryData.matching_remainder_card P hP hPc]

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.remaining_source_favourite
#print axioms EFXExcessFour.SharedEntryData.ranked_fixed_matching_deletions
