module

public import EFXExcessFour.SupportedComplement
public import EFXExcessFour.GuardMenuDichotomy

/-!
# The fixed source-c guard at a general anchor

This configuration does not require an earliest active row or an
exclusive a origin for the anchor. Source c receives its preferred pair
directly. The cut bounds hold independently of the contrary source
priority used later to derive global complementary-triple safety.
-/

@[expose] public section

namespace EFXExcessFour

structure SourceGuardConfiguration
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  q : Fin n
  vertices : List (Fin n)
  anchor_path : SimpleDirectedPath (Envy v X) profile.a q vertices
  anchor_gain : value v q (X q) < value v q {p, profile.y}
  anchor_not_b : ¬ Relation.ReflTransGen (Envy v X) profile.b q
  anchor_before_b : q < profile.b
  target_favourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y
  source_guard_gain : value v profile.c (X profile.c) < value v profile.c {profile.x, profile.beta}

theorem source_guard_complement_cut_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceGuardConfiguration v X p profile)
    (H : Finset Good) (hH : H ⊆ {profile.alpha, profile.d, profile.e}) (hcard : H.card = 2)
    (i : Fin n) (hi : OriginalCutMember v X p profile cfg.q cfg.vertices i) :
    value v i H < priorityThreshold v X (profile.coreMaximum v) cfg.q i := by
  have hnotAC : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.c :=
    fun h => profile.ac (source_reachable_eq profile.c hc h)
  exact disjoint_guard_complementary_pair_bound v hv X hXd hXe hmax p profile ha hb hc
    cfg.q profile.c cfg.vertices [profile.c] cfg.anchor_path (.single _) (Or.inr hnotAC)
    cfg.anchor_gain cfg.source_guard_gain H hH hcard i hi

theorem source_guard_later_threshold
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceGuardConfiguration v X p profile)
    (i : Fin n) (hi : OriginalCutMember v X p profile cfg.q cfg.vertices i) (hqi : cfg.q < i) :
    priorityThreshold v X (profile.coreMaximum v) cfg.q i = profile.coreMaximum v i ∧
      profile.coreMaximum v i = max (v i p) (v i profile.y) := by
  have hnotAC : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.c :=
    fun h => profile.ac (source_reachable_eq profile.c hc h)
  exact disjoint_guard_later_threshold v hv X hXd hXe hmax p profile ha hb hc
    cfg.q profile.c cfg.vertices [profile.c] cfg.anchor_path (.single _) (Or.inr hnotAC)
    cfg.anchor_gain cfg.source_guard_gain i hi hqi

theorem source_guard_complement_old_safe
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceGuardConfiguration v X p profile)
    (hpriority : profile.a < profile.b ∨ profile.c < profile.b) :
    DeletionSafe v (fun i => value v i (X i)) {profile.alpha, profile.d, profile.e} := by
  exact supported_complement_old_safe v hv X hXd hXe hmax hnone p profile ha hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
    cfg.target_favourite profile.c (Or.inr rfl)
    (fun h => profile.ac (source_reachable_eq profile.c hc h))
    (fun h => profile.bc (source_reachable_eq profile.c hc h)) cfg.source_guard_gain hpriority

set_option maxHeartbeats 800000 in
/-- The two source-only complete menus exclude actual acceptance of J
or its complementary triple at a once the triple is globally old-safe. -/
theorem source_guard_origin_menu_rejections
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceGuardConfiguration v X p profile)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) {profile.alpha, profile.d, profile.e}) :
    (¬ AcceptsThree v profile.a {profile.x, profile.beta}
      {profile.x, profile.beta} {p, profile.y} {profile.alpha, profile.d, profile.e}) ∧
    (¬ AcceptsThree v profile.a {profile.alpha, profile.d, profile.e}
      {profile.x, profile.beta} {p, profile.y} {profile.alpha, profile.d, profile.e}) := by
  classical
  let J : Finset Good := {profile.x, profile.beta}
  let Q : Finset Good := {p, profile.y}
  let T : Finset Good := {profile.alpha, profile.d, profile.e}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  have hTcard : T.card = 3 := by simp [T, hαD, hαE, profile.pair_c_ne]
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hpartition : J ∪ Q ∪ T = profile.core := by
    ext g
    simp only [J, Q, T, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hJsafe : DeletionSafe v (profile.coreMaximum v) J :=
    profile.pair_safe_at_coreMaximum v hnonneg profile.x profile.beta
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hJold : DeletionSafe v (fun i => value v i (X i)) J :=
    fun i g hg => (hJsafe i g hg).trans (hcoreOld i)
  have hQold : DeletionSafe v (fun i => value v i (X i)) Q :=
    fun i g hg => (hQsafe i g hg).trans (hcoreOld i)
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
    · have hcard : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg, hTcard]
      have hbound := (source_guard_complement_cut_bound v hv X hXd hXe hmax p profile ha hb hc
        cfg (T.erase g) (Finset.erase_subset g T) hcard profile.b Relation.ReflTransGen.refl).le
      rw [hthetaB] at hbound
      exact hbound.trans hcoverB
  have hCsub : X profile.c ⊆ T := by
    rw [profile.bundle_c]
    intro g hg
    exact Finset.mem_insert_of_mem hg
  have hTfloor := value_mono v hnonneg profile.c hCsub
  have haccCTriple := accepts_three_of_old_floor v _ J Q T T hJold hQold hTsafe
    profile.c hTfloor
  have haccCPair := accepts_three_of_old_floor v _ J Q T J hJold hQold hTsafe
    profile.c cfg.source_guard_gain.le
  constructor
  · intro haccA
    apply hnone
    apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile
      J Q T hQJ.symm hJT hQT hpartition haccA haccB haccCTriple
    intro i _ _ _
    exact accepts_three_of_old_floor v _ J Q T (X i) hJold hQold hTsafe i le_rfl
  · intro haccA
    have hpartition' : T ∪ Q ∪ J = profile.core := by
      rw [← hpartition]
      ac_rfl
    apply hnone
    apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile
      T Q J hQT.symm hJT.symm hQJ hpartition'
      (accepts_three_reorder v profile.a T J Q T T Q J haccA (by intro S hS; tauto))
      (accepts_three_reorder v profile.b Q J Q T T Q J haccB (by intro S hS; tauto))
      (accepts_three_reorder v profile.c J J Q T T Q J haccCPair (by intro S hS; tauto))
    intro i _ _ _
    exact accepts_three_of_old_floor v _ T Q J (X i) hTsafe hQold hJold i le_rfl

end EFXExcessFour

#print axioms EFXExcessFour.source_guard_complement_cut_bound
#print axioms EFXExcessFour.source_guard_later_threshold
#print axioms EFXExcessFour.source_guard_complement_old_safe
#print axioms EFXExcessFour.source_guard_origin_menu_rejections
