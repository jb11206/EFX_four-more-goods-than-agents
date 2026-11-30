module

public import EFXExcessFour.NoSecondHighEntry
public import EFXExcessFour.GuardMenuDichotomy

/-! Actual source menu rejections after normalizing the private entries. -/

@[expose] public section

namespace EFXExcessFour

theorem accepts_three_with_extra_singleton
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (own A B C : Finset Good) (rho : Good) (h : AcceptsThree v i own A B C) :
    AcceptsIndexed v i own ![A, B, C, {rho}] := by
  intro k g hg
  fin_cases k
  · exact h A (Or.inl rfl) g hg
  · exact h B (Or.inr (Or.inl rfl)) g hg
  · exact h C (Or.inr (Or.inr rfl)) g hg
  · change g ∈ ({rho} : Finset Good) at hg
    change value v i (({rho} : Finset Good).erase g) ≤ value v i own
    have hgr : g = rho := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i own

theorem no_second_target_menu_acceptance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile) :
    AcceptsThree v profile.b {p, profile.y} {profile.x, profile.beta} {p, profile.y} profile.guardComplement := by
  have hnonneg := positive_nonnegative v hv
  have hJ := profile.pair_safe_at_coreMaximum v hnonneg profile.x profile.beta
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hQ := profile.pair_safe_at_coreMaximum v hnonneg p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcover : profile.coreMaximum v profile.b ≤ value v profile.b {p, profile.y} :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hθ : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  intro S hS g hg
  rcases hS with rfl | rfl | rfl
  · exact (hJ profile.b g hg).trans hcover
  · exact (hQ profile.b g hg).trans hcover
  · have hbnd := (no_second_complement_safety v hv X hXd hXe hmax hnone p profile
      ha hb hc cfg).2 profile.b Relation.ReflTransGen.refl g hg
    rw [hθ] at hbnd
    exact hbnd.le.trans hcover

set_option maxHeartbeats 800000 in
theorem no_second_origin_menu_rejections
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile) :
    (¬ AcceptsThree v profile.a {profile.x, profile.beta}
      {profile.x, profile.beta} {p, profile.y} profile.guardComplement) ∧
    (¬ AcceptsThree v profile.a profile.guardComplement
      {profile.x, profile.beta} {p, profile.y} profile.guardComplement) := by
  classical
  let J : Finset Good := {profile.x, profile.beta}
  let Q : Finset Good := {p, profile.y}
  let T := profile.guardComplement
  have hnonneg := positive_nonnegative v hv
  have hJcore : J ⊆ profile.core := by
    intro g hg
    simp only [J, ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hQcore : Q ⊆ profile.core := by simp [Q, ThreePairProfile.core]
  have hJcard : J.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le profile.x ({profile.beta} : Finset Good)
  have hQcard : Q.card ≤ 2 := profile.fork_pair_card.le
  have hJold := profile.core_small_safe v hv hXd hXe hmax J hJcard hJcore
  have hQold := profile.core_small_safe v hv hXd hXe hmax Q hQcard hQcore
  have hTold := (no_second_complement_safety v hv X hXd hXe hmax hnone p profile ha hb hc cfg).1
  have haccB := no_second_target_menu_acceptance v hv X hXd hXe hmax hnone p profile ha hb hc cfg
  have hremaining : ∀ i, i ≠ profile.c → AcceptsThree v i (X i) J Q T := by
    intro i hic S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact hJold i g hg
    · exact hQold i g hg
    · exact hTold i hic g hg
  have hCsub : X profile.c ⊆ T := by
    rw [profile.bundle_c]
    intro g hg
    exact Finset.mem_insert_of_mem hg
  have hTfloor := value_mono v hnonneg profile.c hCsub
  have haccC : AcceptsThree v profile.c T J Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hJold profile.c g hg).trans hTfloor
    · exact (hQold profile.c g hg).trans hTfloor
    · exact value_mono v hnonneg profile.c (Finset.erase_subset g T)
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hpartition : J ∪ Q ∪ T = profile.core := by
    rw [← profile.guard_complement_geometry.2.2.2]
    change J ∪ Q ∪ T = Q ∪ J ∪ T
    ac_rfl
  constructor
  · intro haccA
    apply hnone
    apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile
      J Q T hQJ.symm hJT hQT hpartition haccA haccB haccC
    intro i _ _ hic
    exact hremaining i hic
  · intro haccA
    let s := profile.swapBC.swapAB
    obtain ⟨entry, rho, hentry, hgainC, hprivate, he, _⟩ :=
      private_entry_in_three_pair_profile v hv X hXd hXe hmax p s hc ha cfg.j
        cfg.guard_nonsource cfg.guard_not_a cfg.guard_not_b
    change value v profile.c (X profile.c) < v profile.c rho at hgainC
    change (∀ i, i ≠ profile.c → v i rho ≤ value v i (X i)) at hprivate
    have hhigh := no_second_private_entry_above_complement v hv X hXd hXe hmax hnone p profile
      ha hb hc cfg entry rho hentry he hprivate hgainC
    have hrhoK := profile.singleton_outside_core hXd entry rho hentry
    have hTcore := profile.guard_complement_geometry.2.2.1
    have hpart : T ∪ Q ∪ J ∪ {rho} = profile.core ∪ {rho} := by
      rw [← hpartition]
      ac_rfl
    have hdisjoint : ∀ k l : Fin 4, k ≠ l →
        Disjoint (![T, Q, J, {rho}] k) (![T, Q, J, {rho}] l) := by
      apply four_blocks_pairwise T Q J {rho} hQT.symm hJT.symm _ hQJ _ _
      · exact Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hTcore h))
      · exact Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hQcore h))
      · exact Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hJcore h))
    have hjc : cfg.j ≠ profile.c := by
      intro h
      obtain ⟨k, hk⟩ := cfg.guard_nonsource
      exact hc k (by simpa only [h] using hk)
    have haccA' : AcceptsThree v profile.a T T Q J :=
      accepts_three_reorder v profile.a T J Q T T Q J haccA (by intro S hS; tauto)
    have haccB' : AcceptsThree v profile.b Q T Q J :=
      accepts_three_reorder v profile.b Q J Q T T Q J haccB (by intro S hS; tauto)
    have haccJ : AcceptsThree v cfg.j J T Q J := by
      intro S hS g hg
      rcases hS with rfl | rfl | rfl
      · exact (hTold cfg.j hjc g hg).trans cfg.guard_gain.le
      · exact (hQold cfg.j g hg).trans cfg.guard_gain.le
      · exact (hJold cfg.j g hg).trans cfg.guard_gain.le
    have haccC' : AcceptsThree v profile.c {rho} T Q J := by
      intro S hS g hg
      rw [value_singleton]
      rcases hS with rfl | rfl | rfl
      · exact (value_mono v hnonneg profile.c (Finset.erase_subset g T)).trans hhigh.le
      · exact (hQold profile.c g hg).trans hgainC.le
      · exact (hJold profile.c g hg).trans hgainC.le
    have haccept : ∀ k : Fin 4,
        AcceptsIndexed v (![profile.a, profile.b, cfg.j, profile.c] k)
          (![T, Q, J, {rho}] k) ![T, Q, J, {rho}] := by
      intro k
      fin_cases k
      · exact accepts_three_with_extra_singleton v hnonneg profile.a T T Q J rho haccA'
      · exact accepts_three_with_extra_singleton v hnonneg profile.b Q T Q J rho haccB'
      · exact accepts_three_with_extra_singleton v hnonneg cfg.j J T Q J rho haccJ
      · exact accepts_three_with_extra_singleton v hnonneg profile.c {rho} T Q J rho haccC'
    obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) he
    have hab : ∀ i, i ∈ [profile.a] → i ∈ [profile.b] → False := by
      intro i hiA hiB
      exact profile.ab ((List.mem_singleton.mp hiA).symm.trans (List.mem_singleton.mp hiB))
    have hae := simple_paths_disjoint_of_unreachable (SimpleDirectedPath.single profile.a) pe cfg.guard_not_a
    have hbe := simple_paths_disjoint_of_unreachable (SimpleDirectedPath.single profile.b) pe cfg.guard_not_b
    apply hnone
    apply three_paths_private_four_menu_completion v hnonneg X hXd p profile hc
      profile.a profile.b entry cfg.j rho hentry [profile.a] [profile.b] right
      (SimpleDirectedPath.single profile.a) (SimpleDirectedPath.single profile.b) pe hab hae hbe
      T Q J {rho} hpart hdisjoint _ haccept
    intro i _ _ _ hic k g hg
    fin_cases k
    · exact hTold i hic g hg
    · exact hQold i g hg
    · exact hJold i g hg
    · change g ∈ ({rho} : Finset Good) at hg
      change value v i (({rho} : Finset Good).erase g) ≤ value v i (X i)
      have hgr : g = rho := Finset.mem_singleton.mp hg
      subst g
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i (X i)

theorem no_second_origin_values
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile) :
    v profile.a profile.beta < v profile.a profile.alpha ∧
      profile.coreMaximum v profile.a = v profile.a profile.y ∧
      max (value v profile.a {profile.x, profile.beta})
        (value v profile.a profile.guardComplement) < v profile.a profile.y := by
  obtain ⟨hrejectJ, hrejectT⟩ := no_second_origin_menu_rejections v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  have hnonneg := positive_nonnegative v hv
  have hxβ : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have hβa : v profile.a profile.beta < v profile.a profile.alpha := by
    by_contra hnot
    have hαβ : v profile.a profile.alpha ≤ v profile.a profile.beta := le_of_not_gt hnot
    have hgain : value v profile.a (X profile.a) ≤ value v profile.a {profile.x, profile.beta} := by
      have hA : value v profile.a (X profile.a) = v profile.a profile.x + v profile.a profile.alpha := by
        simp [profile.bundle_a, value, profile.pair_a_ne]
      have hJ : value v profile.a {profile.x, profile.beta} = v profile.a profile.x + v profile.a profile.beta := by
        simp [value, hxβ]
      rw [hA, hJ]
      linarith
    apply hrejectJ
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]) profile.a g hg).trans hgain
    · exact (profile.core_pair_safe v hv hXd hXe hmax p profile.y
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]) profile.a g hg).trans hgain
    · exact ((no_second_complement_safety v hv X hXd hXe hmax hnone p profile ha hb hc cfg).1
        profile.a profile.ac g hg).trans hgain
  have hvalues := rejected_guard_menu_global_favourite v hv X hXd hXe hmax p profile hβa
    hrejectJ hrejectT
  exact ⟨hβa, hvalues.1, hvalues.2⟩

end EFXExcessFour

#print axioms EFXExcessFour.no_second_origin_menu_rejections
#print axioms EFXExcessFour.no_second_origin_values
