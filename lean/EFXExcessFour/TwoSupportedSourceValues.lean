module

public import EFXExcessFour.TwoSupportedCuts
public import EFXExcessFour.SupportedSourceMenus

/-!
# The origin source's forced inequalities

Supported-pair transitions first bound D and E by x at source a. If beta
were at least alpha, an actual source menu with J at a and C plus alpha at
c would either already be complete EFX or expose a genuine nonsource
guard. Its private-entry completion rules out that alternative as well.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem two_supported_origin_values
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile) :
    v profile.a profile.beta < v profile.a profile.alpha ∧
      v profile.a profile.d ≤ v profile.a profile.x ∧
      v profile.a profile.e ≤ v profile.a profile.x := by
  classical
  let T : Finset Good := {profile.alpha, profile.d, profile.e}
  let Q : Finset Good := {p, profile.y}
  let J : Finset Good := {profile.x, profile.beta}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  obtain ⟨hcutT, hregionsT⟩ := initial_supported_complement_triple_bounds v hv X hXd hXe hmax
    hnone p profile ha hb hc cfg
  have hdelE : ({profile.alpha, profile.d, profile.e} : Finset Good).erase profile.e =
      {profile.alpha, profile.d} := by
    ext g
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hdelD : ({profile.alpha, profile.d, profile.e} : Finset Good).erase profile.d =
      {profile.alpha, profile.e} := by
    ext g
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hAsum : value v profile.a {profile.x, profile.alpha} =
      v profile.a profile.x + v profile.a profile.alpha := by simp [value, profile.pair_a_ne]
  have hαDsum : value v profile.a {profile.alpha, profile.d} =
      v profile.a profile.alpha + v profile.a profile.d := by simp [value, hαD]
  have hαEsum : value v profile.a {profile.alpha, profile.e} =
      v profile.a profile.alpha + v profile.a profile.e := by simp [value, hαE]
  have hD : v profile.a profile.d ≤ v profile.a profile.x := by
    have hbound := hregionsT profile.a (Or.inl Relation.ReflTransGen.refl) profile.e (by simp)
    rw [hdelE, profile.bundle_a, hαDsum, hAsum] at hbound
    linarith
  have hE : v profile.a profile.e ≤ v profile.a profile.x := by
    have hbound := hregionsT profile.a (Or.inl Relation.ReflTransGen.refl) profile.d (by simp)
    rw [hdelD, profile.bundle_a, hαEsum, hAsum] at hbound
    linarith
  refine ⟨?_, hD, hE⟩
  by_contra hnot
  have hαβ : v profile.a profile.alpha ≤ v profile.a profile.beta := le_of_not_gt hnot
  have hJsum : value v profile.a J = v profile.a profile.x + v profile.a profile.beta := by
    simp [J, value, hxβ]
  have hJnonlosing : value v profile.a (X profile.a) ≤ value v profile.a J := by
    rw [profile.bundle_a, hAsum, hJsum]
    linarith
  obtain ⟨hJK, hJcard, _hIK, _hIcard, _hQJ, _hQI, _hJI⟩ := profile.two_supported_geometry
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hTcard : T.card = 3 := by simp [T, hαD, hαE, profile.pair_c_ne]
  have hpartition : J ∪ Q ∪ T = profile.core := by
    ext g
    simp only [J, Q, T, ThreePairProfile.core, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hJsafe : DeletionSafe v (profile.coreMaximum v) J :=
    profile.two_good_subset_safe_coreMaximum v hnonneg J hJK hJcard
  have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have haccA : AcceptsThree v profile.a J J Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hJsafe profile.a g hg).trans ((hcoreOld profile.a).trans hJnonlosing)
    · exact (hQsafe profile.a g hg).trans ((hcoreOld profile.a).trans hJnonlosing)
    · exact (hregionsT profile.a (Or.inl Relation.ReflTransGen.refl) g hg).trans hJnonlosing
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hthetaB : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  have haccB : AcceptsThree v profile.b Q J Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hJsafe profile.b g hg).trans hcoverB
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
  have haccC : AcceptsThree v profile.c T J Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hJsafe profile.c g hg).trans ((hcoreOld profile.c).trans hTfloorC)
    · exact (hQsafe profile.c g hg).trans ((hcoreOld profile.c).trans hTfloorC)
    · exact value_mono v hnonneg profile.c (Finset.erase_subset g T)
  rcases supported_source_menu_or_origin_guard v hv X hXd hXe hmax p profile ha hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
    cfg.target_favourite J T hJcard hTcard hQJ hQT hJT hpartition hJnonlosing
    haccA haccB haccC hcutT with hcomplete | ⟨t, _htIn, hAt, _hnotBt, g, hg, hpref⟩
  · exact hnone hcomplete
  · exact (not_lt_of_ge (hregionsT t (Or.inl hAt) g hg)) hpref

end EFXExcessFour

#print axioms EFXExcessFour.two_supported_origin_values
