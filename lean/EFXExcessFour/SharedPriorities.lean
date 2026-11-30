module

public import EFXExcessFour.SharedGuardBounds
public import EFXExcessFour.InitialGuardShared

/-! Source order derived from the actual shared initial-guard ancestry. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_source_priority
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile) :
    profile.b < profile.a ∧ profile.b < profile.c := by
  have haj : Relation.ReflTransGen (Envy v X) profile.a data.j := by
    have hedge : Envy v X profile.a data.entryH := by
      simpa only [Envy, data.h_singleton, value_singleton] using data.gain_h_a
    exact Relation.ReflTransGen.head hedge data.hPath.reachable
  have hba : profile.b < profile.a := by
    have hnot : ¬ profile.a < profile.b := by
      intro h
      exact oriented_guard_not_origin_of_source_priority v hv X hXd hXe hmax p profile
        data.source_b data.source_c h data.favourite_b data.j data.gain_j haj
    exact lt_of_le_of_ne (le_of_not_gt hnot) profile.ab.symm
  have hbj := origin_reached_initial_guard_after_target v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.favourite_b data.j haj data.gain_j
  refine ⟨hba, ?_⟩
  by_contra hnot
  have hcb : profile.c < profile.b := lt_of_le_of_ne (le_of_not_gt hnot) profile.bc.symm
  have hpriority : ∀ r, (∀ i, ¬ Envy v X i r) → profile.c ≤ r := by
    intro r hr
    rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile r hr with rfl | rfl | rfl
    · exact (hcb.trans hba).le
    · exact hcb.le
    · exact le_rfl
  have hjc := source_prior_descendant_le v hv X hXd hXe hmax p profile data.source_a
    data.source_b data.source_c profile.c hpriority data.j data.c_reaches_guard
  exact lt_irrefl profile.b ((hbj.trans_le hjc).trans hcb)

end EFXExcessFour

#print axioms EFXExcessFour.shared_source_priority
