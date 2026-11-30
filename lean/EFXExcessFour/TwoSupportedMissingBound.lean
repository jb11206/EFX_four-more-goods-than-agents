module

public import EFXExcessFour.TwoSupportedCuts
public import EFXExcessFour.CutTripleSafety

/-!
# The remaining beta-D cut inequality

An accepted beta-D pair first forces old safety of A plus E outside c.
Three actual complete allocations then cover every possible comparison
at c: a triple at c with the anchor shift, a direct source menu, or a
restoration of the original outside singleton owners. No favourite at
either nonsource guard is assumed.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem two_supported_betaD_cut_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile)
    (sink : Fin n) (hsink : OriginalCutMember v X p profile cfg.q cfg.vertices sink) :
    value v sink {profile.beta, profile.d} <
      priorityThreshold v X (profile.coreMaximum v) cfg.q sink := by
  classical
  let T : Finset Good := {profile.x, profile.alpha, profile.e}
  let Q : Finset Good := {p, profile.y}
  let R : Finset Good := {profile.beta, profile.d}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxE : profile.x ≠ profile.e := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  have hβD : profile.beta ≠ profile.d := by tauto
  have hTcard : T.card = 3 := by simp [T, profile.pair_a_ne, hxE, hαE]
  have hRcard : R.card = 2 := by simp [R, hβD]
  have hQT : Disjoint Q T := by
    simp only [Q, T, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hQR : Disjoint Q R := by
    simp only [Q, R, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hTR : Disjoint T R := by
    simp only [T, R, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hpartition : T ∪ Q ∪ R = profile.core := by
    ext g
    simp only [T, Q, R, ThreePairProfile.core, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hTK : T ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hRK : R ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right
  have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hRsafe := profile.two_good_subset_safe_coreMaximum v hnonneg R hRK hRcard
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  obtain ⟨hcutT, hregionsT⟩ := two_supported_AE_deletion_bounds v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  change value v sink R < priorityThreshold v X (profile.coreMaximum v) cfg.q sink
  by_contra hbad
  have haccepted : priorityThreshold v X (profile.coreMaximum v) cfg.q sink ≤ value v sink R :=
    le_of_not_gt hbad
  have holdT := cut_triple_old_safe_except_third v hv X hXd hXe hmax hnone p profile ha hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
    cfg.target_favourite T R hTK hRK hTcard hRcard hQT hQR hTR hcutT hregionsT sink hsink haccepted
  have holdMenu : ∀ i, i ≠ profile.c → AcceptsThree v i (X i) Q R T := by
    intro i hic S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hQsafe i g hg).trans (hcoreOld i)
    · exact (hRsafe i g hg).trans (hcoreOld i)
    · exact holdT i hic g hg
  have hcutMenu : ∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
      ∀ S, S = Q ∨ S = R ∨ S = T → ∀ g ∈ S,
        value v i (S.erase g) ≤ priorityThreshold v X (profile.coreMaximum v) cfg.q i := by
    intro i hi S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hQsafe i g hg).trans (core_le_priorityThreshold v X _ cfg.q hcoreOld i)
    · exact (hRsafe i g hg).trans (core_le_priorityThreshold v X _ cfg.q hcoreOld i)
    · exact (hcutT i hi g hg).le
  have hTself : ∀ i g, g ∈ T → value v i (T.erase g) ≤ value v i T :=
    fun i g _ => value_mono v hnonneg i (Finset.erase_subset g T)
  have hAinT : X profile.a ⊆ T := by
    rw [profile.bundle_a]
    intro g hg
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hTfloorA : value v profile.a (X profile.a) ≤ value v profile.a T :=
    value_mono v hnonneg profile.a hAinT
  have haccA : AcceptsThree v profile.a T Q R T := by
    intro S hS g hg
    exact (holdMenu profile.a profile.ac S hS g hg).trans hTfloorA
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hthetaB : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  have haccB : AcceptsThree v profile.b Q Q R T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hQsafe profile.b g hg).trans hcoverB
    · exact (hRsafe profile.b g hg).trans hcoverB
    · have hbound := (hcutT profile.b Relation.ReflTransGen.refl g hg).le
      rw [hthetaB] at hbound
      exact hbound.trans hcoverB
  have hanchorPartition : Q ∪ R ∪ T = profile.core := by
    rw [← hpartition]
    ext g
    simp only [Finset.mem_union]
    tauto
  by_cases hTriple : profile.coreMaximum v profile.c ≤ value v profile.c T
  · have hqNeC : cfg.q ≠ profile.c := by
      intro h
      exact profile.ac (source_reachable_eq profile.c hc (h ▸ cfg.anchor_path.reachable))
    have haccQ : AcceptsThree v cfg.q Q Q R T := by
      intro S hS g hg
      exact (holdMenu cfg.q hqNeC S hS g hg).trans cfg.anchor_gain.le
    have haccC : AcceptsThree v profile.c T Q R T := by
      intro S hS g hg
      rcases hS with rfl | rfl | rfl
      · exact (hQsafe profile.c g hg).trans hTriple
      · exact (hRsafe profile.c g hg).trans hTriple
      · exact hTself profile.c g hg
    exact hnone (original_cut_anchor_path_completion v hv X hXd hXe hmax p profile hb hc
      cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain Q R T hQR hQT hTR.symm
      hanchorPartition haccQ haccC holdMenu hcutMenu sink hsink haccepted)
  · have hTlt : value v profile.c T < profile.coreMaximum v profile.c := lt_of_not_ge hTriple
    have hpool : v profile.c p ≤ v profile.c profile.e :=
      pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.c
        profile.d profile.e profile.pair_c_ne profile.bundle_c
    have hindividualT : ∀ g ∈ T, v profile.c g ≤ value v profile.c T := by
      intro g hg
      simpa only [value_singleton] using value_mono v hnonneg profile.c
        (Finset.singleton_subset_iff.mpr hg)
    have hindividualR : ∀ g ∈ R, v profile.c g ≤ value v profile.c R := by
      intro g hg
      simpa only [value_singleton] using value_mono v hnonneg profile.c
        (Finset.singleton_subset_iff.mpr hg)
    have hclass : profile.coreMaximum v profile.c ≤
        max (value v profile.c T) (max (v profile.c profile.y) (value v profile.c R)) := by
      apply (profile.coreMaximum_le_iff v profile.c _).mpr
      intro g hg
      rw [← hpartition] at hg
      rcases Finset.mem_union.mp hg with hgTQ | hgR
      · rcases Finset.mem_union.mp hgTQ with hgT | hgQ
        · exact (hindividualT g hgT).trans (le_max_left _ _)
        · have hgCases : g = p ∨ g = profile.y := by
            simpa only [Q, Finset.mem_insert, Finset.mem_singleton] using hgQ
          rcases hgCases with rfl | rfl
          · exact (hpool.trans (hindividualT profile.e (by simp [T]))).trans (le_max_left _ _)
          · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (hindividualR g hgR).trans ((le_max_right _ _).trans (le_max_right _ _))
    by_cases hRtarget : v profile.c profile.y ≤ value v profile.c R
    · have hcoreR : profile.coreMaximum v profile.c ≤ value v profile.c R := by
        rw [max_eq_right hRtarget] at hclass
        rcases le_max_iff.mp hclass with hbad | hgood
        · exact ((not_le_of_gt hTlt) hbad).elim
        · exact hgood
      have haccC : AcceptsThree v profile.c R Q R T := by
        intro S hS g hg
        rcases hS with rfl | rfl | rfl
        · exact (hQsafe profile.c g hg).trans hcoreR
        · exact (hRsafe profile.c g hg).trans hcoreR
        · exact (hTself profile.c g hg).trans (hTlt.le.trans hcoreR)
      apply hnone
      apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile T Q R
        hQT.symm hTR hQR hpartition
        (accepts_three_reorder v profile.a T Q R T T Q R haccA (by intro S hS; tauto))
        (accepts_three_reorder v profile.b Q Q R T T Q R haccB (by intro S hS; tauto))
        (accepts_three_reorder v profile.c R Q R T T Q R haccC (by intro S hS; tauto))
      intro i _ _ hic
      exact accepts_three_reorder v i (X i) Q R T T Q R (holdMenu i hic)
        (by intro S hS; tauto)
    · have hRy : value v profile.c R < v profile.c profile.y := lt_of_not_ge hRtarget
      have hcoreY : profile.coreMaximum v profile.c ≤ v profile.c profile.y := by
        rw [max_eq_left hRy.le] at hclass
        rcases le_max_iff.mp hclass with hbad | hgood
        · exact ((not_le_of_gt hTlt) hbad).elim
        · exact hgood
      have hyQ : v profile.c profile.y ≤ value v profile.c Q :=
        individual_le_pair_right v hnonneg profile.c p profile.y
      have haccC : AcceptsThree v profile.c Q Q R T := by
        intro S hS g hg
        rcases hS with rfl | rfl | rfl
        · exact (hQsafe profile.c g hg).trans (hcoreY.trans hyQ)
        · exact (hRsafe profile.c g hg).trans (hcoreY.trans hyQ)
        · exact (hTself profile.c g hg).trans (hTlt.le.trans (hcoreY.trans hyQ))
      have hrestoredPartition : T ∪ R ∪ Q = profile.core := by
        rw [← hpartition]
        ext g
        simp only [Finset.mem_union]
        tauto
      apply hnone
      apply original_cut_restored_source_completion v hv X hXd hXe hmax p profile hb hc
        cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain T R Q hTR hQT.symm hQR.symm
        hrestoredPartition
        (accepts_three_reorder v profile.a T Q R T T R Q haccA (by intro S hS; tauto))
        (accepts_three_reorder v profile.c Q Q R T T R Q haccC (by intro S hS; tauto))
        _ _ sink hsink haccepted
      · intro i _ _ hic
        exact accepts_three_reorder v i (X i) Q R T T R Q (holdMenu i hic)
          (by intro S hS; tauto)
      · intro i hi S hS g hg
        exact hcutMenu i hi S (by tauto) g hg

end EFXExcessFour

#print axioms EFXExcessFour.two_supported_betaD_cut_bound
