module

public import EFXExcessFour.NormalizedAnchor
public import EFXExcessFour.OwnFavouriteDead
public import EFXExcessFour.InitialGuardPriority

/-! Shared ancestry of the initial guard forces its target source to be dead. -/

@[expose] public section

namespace EFXExcessFour

theorem origin_reached_initial_guard_after_target
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (haj : Relation.ReflTransGen (Envy v X) profile.a j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) : profile.b < j := by
  have hjb : j ≠ profile.b := by
    intro h
    have hpath : Relation.ReflTransGen (Envy v X) profile.a profile.b := by simpa only [h] using haj
    exact profile.ab (source_reachable_eq profile.b hb hpath)
  by_contra hnot
  have hjBefore : j < profile.b := lt_of_le_of_ne (le_of_not_gt hnot) hjb
  have hnonneg := positive_nonnegative v hv
  let J : Finset Good := {profile.x, profile.beta}
  let Q : Finset Good := {p, profile.y}
  have hJK : J ⊆ profile.core := by
    intro g hg
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hQK : Q ⊆ profile.core := by
    intro g hg
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  obtain ⟨hQJ, _, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hCsub : X profile.c ⊆ ({profile.alpha, profile.d, profile.e} : Finset Good) := by
    rw [profile.bundle_c]
    exact Finset.subset_insert _ _
  have hJC := hJT.mono_right hCsub
  have hQC := (profile.fork_disjoint hXd).2.2
  have hJold := profile.core_small_safe v hv hXd hXe hmax J Finset.card_le_two hJK
  have hQold := profile.core_small_safe v hv hXd hXe hmax Q Finset.card_le_two hQK
  have hCold := old_bundle_safe v X hXe profile.c
  have hCcard : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hcoverB : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b Q := by
    intro g hg
    exact (hfavourite g hg).trans (individual_le_pair_right v hnonneg profile.b p profile.y)
  have haccB := accepts_three_of_core_coverage v hnonneg profile.b profile.core Q J Q (X profile.c)
    hcoverB Finset.card_le_two Finset.card_le_two hCcard hJK hQK profile.pair_c_subset_core
  exact one_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile hb hc
    j haj J Q (X profile.c) hQJ.symm hJC hQC
    (Finset.union_subset (Finset.union_subset hJK hQK) profile.pair_c_subset_core)
    hJold hQold hCold hguard haccB
    (accepts_three_of_old_floor v _ J Q (X profile.c) (X profile.c) hJold hQold hCold profile.c le_rfl)
    (fun h => (lt_asymm hjBefore h).elim) (fun _ => le_rfl)

theorem normalized_earliest_target_dead
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile)
    (hba : profile.b < profile.a) (hbc : profile.b < profile.c) :
    DeadSource v X p profile profile.b := by
  have hNoMarks := zero_marks_relabel v X p profile profile.swapAB
    profile.allocatedCore_swapAB profile.pairOwners_swapAB cfg.no_marks
  have hfavourite : ∃ f ∈ X profile.swapAB.a,
      ∀ g ∈ profile.swapAB.core, v profile.swapAB.a g ≤ v profile.swapAB.a f := by
    refine ⟨profile.y, ?_, ?_⟩
    · change profile.y ∈ X profile.b
      simp [profile.bundle_b]
    · intro g hg
      exact cfg.target_favourite g (by simpa only [profile.core_swapAB_eq] using hg)
  have hdead := earliest_own_favourite_source_dead v hv X hXd hXe hmax hnone p profile.swapAB
    cfg.source_b cfg.source_a cfg.source_c hNoMarks hba hbc hfavourite
  change DeadSource v X p profile.swapAB profile.b at hdead
  simpa only [DeadSource, CoreActive, profile.allocatedCore_swapAB] using hdead

theorem normalized_shared_guard_target_dead
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile)
    (haj : Relation.ReflTransGen (Envy v X) profile.a cfg.j) :
    DeadSource v X p profile profile.b := by
  have hba : profile.b < profile.a := by
    have hnot : ¬ profile.a < profile.b := by
      intro h
      exact oriented_guard_not_origin_of_source_priority v hv X hXd hXe hmax p profile
        cfg.source_b cfg.source_c h cfg.target_favourite cfg.j cfg.guard_gain haj
    exact lt_of_le_of_ne (le_of_not_gt hnot) profile.ab.symm
  have hbj := origin_reached_initial_guard_after_target v hv X hXd hXe hmax p profile
    cfg.source_b cfg.source_c cfg.target_favourite cfg.j haj cfg.guard_gain
  have hbc : profile.b < profile.c := by
    by_contra hnot
    have hcb : profile.c < profile.b := lt_of_le_of_ne (le_of_not_gt hnot) profile.bc.symm
    have hpriority : ∀ s, (∀ i, ¬ Envy v X i s) → profile.c ≤ s := by
      intro s hs
      rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile s hs with rfl | rfl | rfl
      · exact (hcb.trans hba).le
      · exact hcb.le
      · exact le_rfl
    have hjc := source_prior_descendant_le v hv X hXd hXe hmax p profile
      cfg.source_a cfg.source_b cfg.source_c profile.c hpriority cfg.j cfg.guard_reach
    exact (lt_irrefl profile.b) ((hbj.trans_le hjc).trans hcb)
  exact normalized_earliest_target_dead v hv X hXd hXe hmax hnone p profile cfg hba hbc

end EFXExcessFour

#print axioms EFXExcessFour.normalized_earliest_target_dead
#print axioms EFXExcessFour.normalized_shared_guard_target_dead
