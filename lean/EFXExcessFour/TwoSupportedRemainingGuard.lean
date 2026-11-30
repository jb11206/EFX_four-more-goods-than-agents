module

public import EFXExcessFour.TwoSupportedMissingBound
public import EFXExcessFour.TwoSupportedSourceValues

/-!
# A remaining a-region guard for beta-D

The missing beta-D bound completes all three deletion tests for C plus
beta. The derived source inequalities make the direct source menu feasible.
Any surviving nonsource guard must be a-reached, and the second transition
excludes beta-E there. Its actual preferred pair is therefore beta-D.
-/

@[expose] public section

namespace EFXExcessFour

theorem two_supported_Cbeta_bounds
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile) :
    (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
      ∀ g ∈ ({profile.beta, profile.d, profile.e} : Finset Good),
        value v i (({profile.beta, profile.d, profile.e} : Finset Good).erase g) <
          priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k →
      value v k {profile.beta, profile.e} ≤ value v k (X k)) := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hβD : profile.beta ≠ profile.d := by tauto
  have hβE : profile.beta ≠ profile.e := by tauto
  have hCK : ({profile.d, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hβEK : ({profile.beta, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  obtain ⟨_hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hCsub : ({profile.d, profile.e} : Finset Good) ⊆ {profile.alpha, profile.d, profile.e} := by
    intro g hg
    exact Finset.mem_insert_of_mem hg
  have hQβE : Disjoint ({p, profile.y} : Finset Good) {profile.beta, profile.e} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hIβE : Disjoint ({profile.alpha, profile.d} : Finset Good) {profile.beta, profile.e} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hC := initial_supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc cfg
    {profile.d, profile.e} hCK (by simp [profile.pair_c_ne])
    (hQT.mono_right hCsub) (hJT.mono_right hCsub)
  obtain ⟨_hnotA, _hnotB, _houtside, hcutβE, hregionsβE⟩ :=
    second_supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc cfg
      {profile.beta, profile.e} hβEK (by simp [hβE]) hQβE hIβE
  refine ⟨?_, hregionsβE⟩
  intro i hi
  exact triple_deletion_strict_bound_at_observer v i profile.beta profile.d profile.e _
    hβD hβE profile.pair_c_ne
    (two_supported_betaD_cut_bound v hv X hXd hXe hmax hnone p profile ha hb hc cfg i hi)
    (hcutβE i hi) (hC.1 i hi)

set_option maxHeartbeats 800000 in
theorem two_supported_remaining_origin_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile) :
    ∃ k, (∃ w, Envy v X w k) ∧
      Relation.ReflTransGen (Envy v X) profile.a k ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.b k) ∧
      value v k (X k) < value v k {profile.beta, profile.d} := by
  classical
  let A : Finset Good := {profile.x, profile.alpha}
  let Q : Finset Good := {p, profile.y}
  let T : Finset Good := {profile.beta, profile.d, profile.e}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hβD : profile.beta ≠ profile.d := by tauto
  have hβE : profile.beta ≠ profile.e := by tauto
  obtain ⟨hcutT, hregionsβE⟩ := two_supported_Cbeta_bounds v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  obtain ⟨hβα, hDx, hEx⟩ := two_supported_origin_values v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  have hAcard : A.card = 2 := by simp [A, profile.pair_a_ne]
  have hTcard : T.card = 3 := by simp [T, hβD, hβE, profile.pair_c_ne]
  have hQA : Disjoint Q A := by
    simp only [Q, A, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hQT : Disjoint Q T := by
    simp only [Q, T, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hAT : Disjoint A T := by
    simp only [A, T, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hpartition : A ∪ Q ∪ T = profile.core := by
    ext g
    simp only [A, Q, T, ThreePairProfile.core, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hAnonlosing : value v profile.a (X profile.a) ≤ value v profile.a A := by
    rw [profile.bundle_a]
  have hAsafe : DeletionSafe v (profile.coreMaximum v) A :=
    profile.pair_safe_at_coreMaximum v hnonneg profile.x profile.alpha
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hβDsum : value v profile.a {profile.beta, profile.d} =
      v profile.a profile.beta + v profile.a profile.d := by simp [value, hβD]
  have hβEsum : value v profile.a {profile.beta, profile.e} =
      v profile.a profile.beta + v profile.a profile.e := by simp [value, hβE]
  have hAsum : value v profile.a (X profile.a) =
      v profile.a profile.x + v profile.a profile.alpha := by
    simp [profile.bundle_a, value, profile.pair_a_ne]
  have hβDa : value v profile.a {profile.beta, profile.d} ≤ value v profile.a (X profile.a) := by
    rw [hβDsum, hAsum]
    linarith
  have hβEa : value v profile.a {profile.beta, profile.e} ≤ value v profile.a (X profile.a) := by
    rw [hβEsum, hAsum]
    linarith
  have hCa : value v profile.a {profile.d, profile.e} ≤ value v profile.a (X profile.a) := by
    rw [← profile.bundle_c]
    exact le_of_not_gt (hc profile.a)
  have hTa : ∀ g ∈ T, value v profile.a (T.erase g) ≤ value v profile.a (X profile.a) :=
    triple_deletion_bound_at_observer v profile.a profile.beta profile.d profile.e _
      hβD hβE profile.pair_c_ne hβDa hβEa hCa
  have haccA : AcceptsThree v profile.a A A Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hAsafe profile.a g hg).trans ((hcoreOld profile.a).trans hAnonlosing)
    · exact (hQsafe profile.a g hg).trans ((hcoreOld profile.a).trans hAnonlosing)
    · exact (hTa g hg).trans hAnonlosing
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hthetaB : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  have haccB : AcceptsThree v profile.b Q A Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hAsafe profile.b g hg).trans hcoverB
    · exact (hQsafe profile.b g hg).trans hcoverB
    · have hbound := (hcutT profile.b Relation.ReflTransGen.refl g hg).le
      rw [hthetaB] at hbound
      exact hbound.trans hcoverB
  have hCinT : X profile.c ⊆ T := by
    rw [profile.bundle_c]
    intro g hg
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hTfloorC := value_mono v hnonneg profile.c hCinT
  have haccC : AcceptsThree v profile.c T A Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hAsafe profile.c g hg).trans ((hcoreOld profile.c).trans hTfloorC)
    · exact (hQsafe profile.c g hg).trans ((hcoreOld profile.c).trans hTfloorC)
    · exact value_mono v hnonneg profile.c (Finset.erase_subset g T)
  rcases supported_source_menu_or_origin_guard v hv X hXd hXe hmax p profile ha hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
    cfg.target_favourite A T hAcard hTcard hQA hQT hAT hpartition hAnonlosing
    haccA haccB haccC hcutT with hcomplete | ⟨k, hkIn, hak, hnotbk, g, hg, hpref⟩
  · exact (hnone hcomplete).elim
  · have hgCases : g = profile.beta ∨ g = profile.d ∨ g = profile.e := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hg
    rcases hgCases with hβ | hD | hE
    · subst g
      have hdel : T.erase profile.beta = {profile.d, profile.e} := by
        ext z
        simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        aesop
      rw [hdel, ← profile.bundle_c] at hpref
      exact (hc k hpref).elim
    · subst g
      have hdel : T.erase profile.d = {profile.beta, profile.e} := by
        ext z
        simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        aesop
      rw [hdel] at hpref
      exact ((not_lt_of_ge (hregionsβE k (Or.inl hak))) hpref).elim
    · subst g
      have hdel : T.erase profile.e = {profile.beta, profile.d} := by
        ext z
        simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        aesop
      rw [hdel] at hpref
      exact ⟨k, hkIn, hak, hnotbk, hpref⟩

end EFXExcessFour

#print axioms EFXExcessFour.two_supported_Cbeta_bounds
#print axioms EFXExcessFour.two_supported_remaining_origin_guard
