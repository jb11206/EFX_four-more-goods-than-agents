module

public import EFXExcessFour.SupportedCuts
public import EFXExcessFour.CutAncestors
public import EFXExcessFour.GuardCutBounds
public import EFXExcessFour.CutCompletion
public import EFXExcessFour.SourceSupportedCuts

/-!
# The two genuinely supported pairs

Only the initial guard is assumed to have exclusive c ancestry. Each
endpoint is either a genuine nonsource, or source c with the explicit
source-priority gate needed by its partial exchange. The second endpoint's
exclusive ancestry and exclusion from the original cut are derived from
the first transition. Both transition systems come from actual preferences.
-/

@[expose] public section

namespace EFXExcessFour

structure TwoSupportedConfiguration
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
  j : Fin n
  first_support : (∃ w, Envy v X w j) ∨
    (j = profile.c ∧ (profile.a < profile.b ∨ profile.c < profile.b))
  first_not_a : ¬ Relation.ReflTransGen (Envy v X) profile.a j
  first_not_b : ¬ Relation.ReflTransGen (Envy v X) profile.b j
  first_preference : value v j (X j) < value v j {profile.x, profile.beta}
  t : Fin n
  second_support : (∃ w, Envy v X w t) ∨
    (t = profile.c ∧ (profile.a < profile.b ∨ profile.c < profile.b))
  second_preference : value v t (X t) < value v t {profile.alpha, profile.d}

theorem ThreePairProfile.two_supported_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    ({profile.x, profile.beta} : Finset Good) ⊆ profile.core ∧
      ({profile.x, profile.beta} : Finset Good).card = 2 ∧
      ({profile.alpha, profile.d} : Finset Good) ⊆ profile.core ∧
      ({profile.alpha, profile.d} : Finset Good).card = 2 ∧
      Disjoint ({p, profile.y} : Finset Good) {profile.x, profile.beta} ∧
      Disjoint ({p, profile.y} : Finset Good) {profile.alpha, profile.d} ∧
      Disjoint ({profile.x, profile.beta} : Finset Good) {profile.alpha, profile.d} := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hJcore : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hIcore : ({profile.alpha, profile.d} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  obtain ⟨hQJ, hQR, hJR⟩ := profile.anchor_guard_complement_disjoint
  have hIsub : ({profile.alpha, profile.d} : Finset Good) ⊆ {profile.alpha, profile.d, profile.e} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  exact ⟨hJcore, by simp [hxβ], hIcore, by simp [hαD], hQJ,
    hQR.mono_right hIsub, hJR.mono_right hIsub⟩

theorem initial_supported_pair_transition
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile)
    (H : Finset Good) (hHcore : H ⊆ profile.core) (hHcard : H.card = 2)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H)
    (hJH : Disjoint ({profile.x, profile.beta} : Finset Good) H) :
    (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
      value v i H < priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k → value v k H ≤ value v k (X k)) := by
  obtain ⟨hJcore, hJcard, _hIcore, _hIcard, hQJ, _hQI, _hJI⟩ := profile.two_supported_geometry
  have hjOutside := original_pool_preferrer_outside v hv X hXd hXe hmax p profile hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain {profile.x, profile.beta}
    (by intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢; tauto)
    hJcard cfg.j cfg.first_preference
  rcases cfg.first_support with hNonsource | ⟨hSource, hpriority⟩
  · exact supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
      cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
      cfg.target_favourite cfg.j hNonsource cfg.first_not_a cfg.first_not_b hjOutside
      {profile.x, profile.beta} H hJcore hHcore hJcard hHcard hQJ hQH hJH cfg.first_preference
  · have hpreferred : value v profile.c (X profile.c) < value v profile.c {profile.x, profile.beta} := by
      have h := cfg.first_preference
      rw [hSource] at h
      exact h
    exact source_supported_pair_transition v hv X hXd hXe hmax p profile ha hb hc
      cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.target_favourite
      hpriority {profile.x, profile.beta} H hJcore hHcore hJcard hHcard hQJ hQH hJH hpreferred

/-- The second endpoint inherits exclusive c ancestry and cut exclusion
from the first transition. Its actual source or nonsource support then
determines which physical transition supplies its disjoint alternatives. -/
theorem second_supported_pair_transition
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile)
    (H : Finset Good) (hHcore : H ⊆ profile.core) (hHcard : H.card = 2)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H)
    (hIH : Disjoint ({profile.alpha, profile.d} : Finset Good) H) :
    (¬ Relation.ReflTransGen (Envy v X) profile.a cfg.t) ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.b cfg.t) ∧
      (¬ OriginalCutMember v X p profile cfg.q cfg.vertices cfg.t) ∧
      (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
        value v i H < priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
      (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
        Relation.ReflTransGen (Envy v X) profile.b k → value v k H ≤ value v k (X k)) := by
  obtain ⟨_hJcore, _hJcard, hIcore, hIcard, _hQJ, hQI, hJI⟩ := profile.two_supported_geometry
  obtain ⟨hIcut, hIregions⟩ := initial_supported_pair_transition v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg {profile.alpha, profile.d} hIcore hIcard hQI hJI
  have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a cfg.t := by
    intro h
    exact (not_lt_of_ge (hIregions cfg.t (Or.inl h))) cfg.second_preference
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b cfg.t := by
    intro h
    exact (not_lt_of_ge (hIregions cfg.t (Or.inr h))) cfg.second_preference
  have htOutside : ¬ OriginalCutMember v X p profile cfg.q cfg.vertices cfg.t := by
    intro h
    have hbound := (hIcut cfg.t h).le.trans (priorityThreshold_le_old v X
      (profile.coreMaximum v) cfg.q (profile.coreMaximum_le_old v hv hXd hXe hmax) cfg.t)
    exact (not_lt_of_ge hbound) cfg.second_preference
  refine ⟨hnotA, hnotB, htOutside, ?_⟩
  rcases cfg.second_support with hNonsource | ⟨hSource, hpriority⟩
  · exact supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
      cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
      cfg.target_favourite cfg.t hNonsource hnotA hnotB htOutside
      {profile.alpha, profile.d} H hIcore hHcore hIcard hHcard hQI hQH hIH cfg.second_preference
  · have hpreferred : value v profile.c (X profile.c) < value v profile.c {profile.alpha, profile.d} := by
      have h := cfg.second_preference
      rw [hSource] at h
      exact h
    exact source_supported_pair_transition v hv X hXd hXe hmax p profile ha hb hc
      cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.target_favourite
      hpriority {profile.alpha, profile.d} H hIcore hHcore hIcard hHcard hQI hQH hIH hpreferred

/-- All three actual deletions of A plus E satisfy the cut bounds. The
same mixed-pair transitions also retain the a/b regional old floors. -/
theorem two_supported_AE_pair_bounds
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
      value v i {profile.x, profile.alpha} < priorityThreshold v X (profile.coreMaximum v) cfg.q i ∧
      value v i {profile.x, profile.e} < priorityThreshold v X (profile.coreMaximum v) cfg.q i ∧
      value v i {profile.alpha, profile.e} < priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k →
      value v k {profile.x, profile.alpha} ≤ value v k (X k) ∧
      value v k {profile.x, profile.e} ≤ value v k (X k) ∧
      value v k {profile.alpha, profile.e} ≤ value v k (X k)) := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxE : profile.x ≠ profile.e := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  have hXEcore : ({profile.x, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hαEcore : ({profile.alpha, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hQXE : Disjoint ({p, profile.y} : Finset Good) {profile.x, profile.e} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hQαE : Disjoint ({p, profile.y} : Finset Good) {profile.alpha, profile.e} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hIXE : Disjoint ({profile.alpha, profile.d} : Finset Good) {profile.x, profile.e} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hJαE : Disjoint ({profile.x, profile.beta} : Finset Good) {profile.alpha, profile.e} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  obtain ⟨hcutαE, hregionsαE⟩ := initial_supported_pair_transition v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg {profile.alpha, profile.e} hαEcore (by simp [hαE]) hQαE hJαE
  obtain ⟨_hnotA, _hnotB, _houtside, hcutXE, hregionsXE⟩ :=
    second_supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc cfg
      {profile.x, profile.e} hXEcore (by simp [hxE]) hQXE hIXE
  constructor
  · intro i hi
    exact ⟨(original_cut_pool_bounds v hv X hXd hXe hmax p profile hb hc
      cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain i hi).2
        profile.x (by simp) profile.alpha (by simp), hcutXE i hi, hcutαE i hi⟩
  · intro k hk
    have hA : value v k {profile.x, profile.alpha} ≤ value v k (X k) := by
      rw [← profile.bundle_a]
      exact le_of_not_gt (ha k)
    exact ⟨hA, hregionsXE k hk, hregionsαE k hk⟩

theorem triple_deletion_strict_bound_at_observer
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (a b c : Good) (bound : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : value v i {a, b} < bound)
    (hAC : value v i {a, c} < bound)
    (hBC : value v i {b, c} < bound) :
    ∀ g ∈ ({a, b, c} : Finset Good), value v i (({a, b, c} : Finset Good).erase g) < bound := by
  let cap := max (value v i {a, b}) (max (value v i {a, c}) (value v i {b, c}))
  have hcap : cap < bound := max_lt_iff.mpr ⟨hAB, max_lt_iff.mpr ⟨hAC, hBC⟩⟩
  have hdeletions := triple_deletion_bound_at_observer v i a b c cap hab hac hbc
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  intro g hg
  exact (hdeletions g hg).trans_lt hcap

theorem two_supported_AE_deletion_bounds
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
      ∀ g ∈ ({profile.x, profile.alpha, profile.e} : Finset Good),
        value v i (({profile.x, profile.alpha, profile.e} : Finset Good).erase g) <
          priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k →
      ∀ g ∈ ({profile.x, profile.alpha, profile.e} : Finset Good),
        value v k (({profile.x, profile.alpha, profile.e} : Finset Good).erase g) ≤ value v k (X k)) := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxE : profile.x ≠ profile.e := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  obtain ⟨hcut, hregions⟩ := two_supported_AE_pair_bounds v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  constructor
  · intro i hi
    obtain ⟨hA, hXE, hαEbound⟩ := hcut i hi
    exact triple_deletion_strict_bound_at_observer v i profile.x profile.alpha profile.e _
      profile.pair_a_ne hxE hαE hA hXE hαEbound
  · intro i hi
    obtain ⟨hA, hXE, hαEbound⟩ := hregions i hi
    exact triple_deletion_bound_at_observer v i profile.x profile.alpha profile.e _
      profile.pair_a_ne hxE hαE hA hXE hαEbound

/-- Every actual deletion of the complementary C-plus-alpha triple is
controlled by the first supported pair, both on the cut and in a/b regions. -/
theorem initial_supported_complement_triple_bounds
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
      ∀ g ∈ ({profile.alpha, profile.d, profile.e} : Finset Good),
        value v i (({profile.alpha, profile.d, profile.e} : Finset Good).erase g) <
          priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k →
      ∀ g ∈ ({profile.alpha, profile.d, profile.e} : Finset Good),
        value v k (({profile.alpha, profile.d, profile.e} : Finset Good).erase g) ≤ value v k (X k)) := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  let T : Finset Good := {profile.alpha, profile.d, profile.e}
  have hTcard : T.card = 3 := by simp [T, hαD, hαE, profile.pair_c_ne]
  have hTK : T ⊆ profile.core := by
    intro g hg
    simp only [T, ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  obtain ⟨_hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have htrans : ∀ g ∈ T,
      (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
        value v i (T.erase g) < priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
      (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
        Relation.ReflTransGen (Envy v X) profile.b k →
        value v k (T.erase g) ≤ value v k (X k)) := by
    intro g hg
    have hsub : T.erase g ⊆ T := Finset.erase_subset g T
    have hcard : (T.erase g).card = 2 := by
      rw [Finset.card_erase_of_mem hg, hTcard]
    exact initial_supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc cfg
      (T.erase g) (hsub.trans hTK) hcard (hQT.mono_right hsub) (hJT.mono_right hsub)
  exact ⟨fun i hi g hg => (htrans g hg).1 i hi,
    fun k hk g hg => (htrans g hg).2 k hk⟩

end EFXExcessFour

#print axioms EFXExcessFour.initial_supported_pair_transition
#print axioms EFXExcessFour.second_supported_pair_transition
#print axioms EFXExcessFour.two_supported_AE_deletion_bounds
#print axioms EFXExcessFour.initial_supported_complement_triple_bounds
