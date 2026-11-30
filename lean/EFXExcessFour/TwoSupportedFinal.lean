module

public import EFXExcessFour.TwoSupportedRemainingGuard
public import EFXExcessFour.ThreeDonorMenus
public import EFXExcessFour.ProfileConstruction

/-!
# Closing the two supported-pair case

An actual a-region guard of beta-D first forces the triple A plus E to
be old deletion-safe at every observer. The final three comparisons at
the original guard then give physical complete EFX allocations. Neither
guard's favourite is supplied as an input.
-/

@[expose] public section

namespace EFXExcessFour

/-- The a/c instance of the three-path constructor, with the original b
row fixed. Only retained rows need old-utility menu safety. -/
theorem ac_path_menu_completion_with_exceptions
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b)
    (ra rc : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pc : SimpleDirectedPath (Envy v X) profile.c rc right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hpartition : A ∪ B ∪ C = profile.core)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v profile.b B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (hremaining : ∀ i, i ≠ ra → i ≠ profile.b → i ≠ rc →
      AcceptsThree v i (X i) A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hbL := simple_path_avoids_distinct_source pa hb profile.ab
  have hbR := simple_path_avoids_distinct_source pc hb profile.bc.symm
  obtain ⟨Y, hYd, hYcomplete, hYe, _⟩ := three_path_menu_completion_with_exceptions
    v hv X hXd p profile ra profile.b rc left [profile.b] right pa (.single _) pc
    (fun i hi hiB => hbL ((List.mem_singleton.mp hiB) ▸ hi)) hpaths
    (fun i hiB hi => hbR ((List.mem_singleton.mp hiB) ▸ hi))
    A B C hAB hAC hBC hpartition haccA haccB haccC hremaining
  exact ⟨Y, hYd, hYcomplete, hYe⟩

set_option maxHeartbeats 800000 in
/-- The remaining regional guard makes A plus E globally old-safe. A
putative exception at c is removed by a complete allocation with c
receiving the triple and the actual a-path endpoint receiving beta-D. -/
theorem two_supported_AE_old_safe
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile)
    (k : Fin n) (hak : Relation.ReflTransGen (Envy v X) profile.a k)
    (hpreferred : value v k (X k) < value v k {profile.beta, profile.d}) :
    DeletionSafe v (fun i => value v i (X i)) {profile.x, profile.alpha, profile.e} := by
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
  have hpartition : R ∪ Q ∪ T = profile.core := by
    ext g
    simp only [R, Q, T, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hTK : T ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right
  have hRK : R ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hRsafe := profile.two_good_subset_safe_coreMaximum v hnonneg R hRK hRcard
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  obtain ⟨hcutT, hregionsT⟩ := two_supported_AE_deletion_bounds v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  have holdExcept := regional_pair_triple_old_safe_except_third v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b
    cfg.anchor_before_b cfg.target_favourite T R hTK hRK hTcard hRcard hQT hQR hTR
    hcutT hregionsT k (Or.inl hak) hpreferred
  have hkc : k ≠ profile.c := by
    intro h
    exact profile.ac (source_reachable_eq profile.c hc (h ▸ hak))
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hthetaB : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  have haccB : AcceptsThree v profile.b Q R Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hRsafe profile.b g hg).trans hcoverB
    · exact (hQsafe profile.b g hg).trans hcoverB
    · have hbound := (hcutT profile.b Relation.ReflTransGen.refl g hg).le
      rw [hthetaB] at hbound
      exact hbound.trans hcoverB
  have haccK : AcceptsThree v k R R Q T := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hRsafe k g hg).trans ((hcoreOld k).trans hpreferred.le)
    · exact (hQsafe k g hg).trans ((hcoreOld k).trans hpreferred.le)
    · exact (holdExcept k hkc g hg).trans hpreferred.le
  intro i g hg
  by_cases hic : i = profile.c
  · subst i
    by_contra hbad
    have hpreferredT : value v profile.c (X profile.c) < value v profile.c T :=
      (lt_of_not_ge hbad).trans_le (value_mono v hnonneg profile.c (Finset.erase_subset g T))
    have haccC : AcceptsThree v profile.c T R Q T := by
      intro S hS f hf
      rcases hS with rfl | rfl | rfl
      · exact (hRsafe profile.c f hf).trans ((hcoreOld profile.c).trans hpreferredT.le)
      · exact (hQsafe profile.c f hf).trans ((hcoreOld profile.c).trans hpreferredT.le)
      · exact value_mono v hnonneg profile.c (Finset.erase_subset f T)
    obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hak
    have hcL := simple_path_avoids_distinct_source pa hc profile.ac
    apply hnone
    apply ac_path_menu_completion_with_exceptions v hnonneg X hXd p profile hb
      k profile.c left [profile.c] pa (.single _)
      (fun i hi hiC => hcL ((List.mem_singleton.mp hiC) ▸ hi))
      R Q T hQR.symm hTR.symm hQT hpartition haccK haccB haccC
    intro i _ _ hic S hS f hf
    rcases hS with rfl | rfl | rfl
    · exact (hRsafe i f hf).trans (hcoreOld i)
    · exact (hQsafe i f hf).trans (hcoreOld i)
    · exact holdExcept i hic f hf
  · exact holdExcept i hic g hg

set_option maxHeartbeats 1000000 in
/-- Two actual supported disjoint pairs close the whole case, including
source-c endpoints under their explicit priority gate. The conclusion
follows from complete EFX allocations, with every old singleton assigned
by a genuine disjoint-path permutation. -/
theorem two_supported_pairs_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : TwoSupportedConfiguration v X p profile) : False := by
  classical
  let T : Finset Good := {profile.x, profile.alpha, profile.e}
  let Q : Finset Good := {p, profile.y}
  let R : Finset Good := {profile.beta, profile.d}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hβD : profile.beta ≠ profile.d := by tauto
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
    simp only [T, Q, R, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hRK : R ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right
  have hRcard : R.card = 2 := by simp [R, hβD]
  have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hRsafe := profile.two_good_subset_safe_coreMaximum v hnonneg R hRK hRcard
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hQold : DeletionSafe v (fun i => value v i (X i)) Q :=
    fun i g hg => (hQsafe i g hg).trans (hcoreOld i)
  have hRold : DeletionSafe v (fun i => value v i (X i)) R :=
    fun i g hg => (hRsafe i g hg).trans (hcoreOld i)
  obtain ⟨k, _hkIn, hak, _hnotbk, hpreferred⟩ := two_supported_remaining_origin_guard
    v hv X hXd hXe hmax hnone p profile ha hb hc cfg
  have hTold : DeletionSafe v (fun i => value v i (X i)) T :=
    two_supported_AE_old_safe v hv X hXd hXe hmax hnone p profile ha hb hc cfg k hak hpreferred
  obtain ⟨hcutT, _hregionsT⟩ := two_supported_AE_deletion_bounds v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  have hTself : ∀ i g, g ∈ T → value v i (T.erase g) ≤ value v i T :=
    fun i g _ => value_mono v hnonneg i (Finset.erase_subset g T)
  have hAinT : X profile.a ⊆ T := by
    rw [profile.bundle_a]
    intro g hg
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hTfloorA := value_mono v hnonneg profile.a hAinT
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hthetaB : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  have haccB : AcceptsThree v profile.b Q T Q R := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · have hbound := (hcutT profile.b Relation.ReflTransGen.refl g hg).le
      rw [hthetaB] at hbound
      exact hbound.trans hcoverB
    · exact (hQsafe profile.b g hg).trans hcoverB
    · exact (hRsafe profile.b g hg).trans hcoverB
  have hcj : Relation.ReflTransGen (Envy v X) profile.c cfg.j := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile cfg.j with h | h | h
    · exact (cfg.first_not_a h).elim
    · exact (cfg.first_not_b h).elim
    · exact h
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hcj
  have haR := simple_path_avoids_distinct_source pc ha profile.ac.symm
  by_cases hTriple : profile.coreMaximum v cfg.j ≤ value v cfg.j T
  · obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hak
    have hpaths := simple_paths_disjoint_of_unreachable pa pc cfg.first_not_a
    have haccK : AcceptsThree v k R R Q T :=
      accepts_three_of_old_floor v _ R Q T R hRold hQold hTold k hpreferred.le
    have haccJ : AcceptsThree v cfg.j T R Q T := by
      intro S hS g hg
      rcases hS with rfl | rfl | rfl
      · exact (hRsafe cfg.j g hg).trans hTriple
      · exact (hQsafe cfg.j g hg).trans hTriple
      · exact hTself cfg.j g hg
    have hpartition' : R ∪ Q ∪ T = profile.core := by
      rw [← hpartition]
      ac_rfl
    apply hnone
    apply ac_path_menu_completion_with_exceptions v hnonneg X hXd p profile hb
      k cfg.j left right pa pc hpaths R Q T hQR.symm hTR.symm hQT hpartition'
      haccK (accepts_three_reorder v profile.b Q T Q R R Q T haccB
        (by intro S hS; tauto)) haccJ
    intro i _ _ _
    exact accepts_three_of_old_floor v _ R Q T (X i) hRold hQold hTold i le_rfl
  · have hTlt : value v cfg.j T < profile.coreMaximum v cfg.j := lt_of_not_ge hTriple
    have hJsum : value v cfg.j (X cfg.j) <
        v cfg.j profile.x + v cfg.j profile.beta := by
      simpa [value, hxβ] using cfg.first_preference
    have hBsum : v cfg.j profile.y + v cfg.j profile.beta ≤ value v cfg.j (X cfg.j) := by
      have h := le_of_not_gt (hb cfg.j)
      simpa [Envy, profile.bundle_b, value, profile.pair_b_ne] using h
    have hyx : v cfg.j profile.y < v cfg.j profile.x := by linarith
    have hindividualT : ∀ g ∈ T, v cfg.j g ≤ value v cfg.j T := by
      intro g hg
      simpa only [value_singleton] using value_mono v hnonneg cfg.j
        (Finset.singleton_subset_iff.mpr hg)
    have hindividualR : ∀ g ∈ R, v cfg.j g ≤ value v cfg.j R := by
      intro g hg
      simpa only [value_singleton] using value_mono v hnonneg cfg.j
        (Finset.singleton_subset_iff.mpr hg)
    have hclass : profile.coreMaximum v cfg.j ≤
        max (value v cfg.j T) (max (value v cfg.j R) (v cfg.j p)) := by
      apply (profile.coreMaximum_le_iff v cfg.j _).mpr
      intro g hg
      rw [← hpartition] at hg
      rcases Finset.mem_union.mp hg with hgTQ | hgR
      · rcases Finset.mem_union.mp hgTQ with hgT | hgQ
        · exact (hindividualT g hgT).trans (le_max_left _ _)
        · have hgCases : g = p ∨ g = profile.y := by
            simpa only [Q, Finset.mem_insert, Finset.mem_singleton] using hgQ
          rcases hgCases with rfl | rfl
          · exact (le_max_right _ _).trans (le_max_right _ _)
          · exact (hyx.le.trans (hindividualT profile.x (by simp [T]))).trans (le_max_left _ _)
      · exact (hindividualR g hgR).trans ((le_max_left _ _).trans (le_max_right _ _))
    by_cases hRcover : profile.coreMaximum v cfg.j ≤ value v cfg.j R
    · have haccJ : AcceptsThree v cfg.j R T Q R := by
        intro S hS g hg
        rcases hS with rfl | rfl | rfl
        · exact (hTself cfg.j g hg).trans (hTlt.le.trans hRcover)
        · exact (hQsafe cfg.j g hg).trans hRcover
        · exact (hRsafe cfg.j g hg).trans hRcover
      apply hnone
      apply ac_path_menu_completion_with_exceptions v hnonneg X hXd p profile hb
        profile.a cfg.j [profile.a] right (.single _) pc
        (fun i hiA hi => haR ((List.mem_singleton.mp hiA) ▸ hi))
        T Q R hQT.symm hTR hQR hpartition
        (accepts_three_of_old_floor v _ T Q R T hTold hQold hRold profile.a hTfloorA)
        haccB haccJ
      intro i _ _ _
      exact accepts_three_of_old_floor v _ T Q R (X i) hTold hQold hRold i le_rfl
    · have hRlt : value v cfg.j R < profile.coreMaximum v cfg.j := lt_of_not_ge hRcover
      have hcoreP : profile.coreMaximum v cfg.j ≤ v cfg.j p := by
        rcases le_max_iff.mp hclass with hbad | hremaining
        · exact ((not_le_of_gt hTlt) hbad).elim
        · rcases le_max_iff.mp hremaining with hbad | hgood
          · exact ((not_le_of_gt hRlt) hbad).elim
          · exact hgood
      let B : Finset Good := {profile.y, profile.beta}
      let D : Finset Good := {p, profile.d}
      have hTB : Disjoint T B := by
        simp only [T, B, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        aesop
      have hTD : Disjoint T D := by
        simp only [T, D, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        aesop
      have hBD : Disjoint B D := by
        simp only [B, D, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        aesop
      have hpartition' : T ∪ B ∪ D = profile.core := by
        ext g
        simp only [T, B, D, ThreePairProfile.core, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hBsafe : DeletionSafe v (profile.coreMaximum v) B :=
        profile.pair_safe_at_coreMaximum v hnonneg profile.y profile.beta
          (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
      have hDsafe : DeletionSafe v (profile.coreMaximum v) D :=
        profile.pair_safe_at_coreMaximum v hnonneg p profile.d
          (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
      have hBold : DeletionSafe v (fun i => value v i (X i)) B :=
        fun i g hg => (hBsafe i g hg).trans (hcoreOld i)
      have hDold : DeletionSafe v (fun i => value v i (X i)) D :=
        fun i g hg => (hDsafe i g hg).trans (hcoreOld i)
      have hcoreD : profile.coreMaximum v cfg.j ≤ value v cfg.j D :=
        hcoreP.trans (individual_le_pair_left v hnonneg cfg.j p profile.d)
      have haccJ : AcceptsThree v cfg.j D T B D := by
        intro S hS g hg
        rcases hS with rfl | rfl | rfl
        · exact (hTself cfg.j g hg).trans (hTlt.le.trans hcoreD)
        · exact (hBsafe cfg.j g hg).trans hcoreD
        · exact (hDsafe cfg.j g hg).trans hcoreD
      have hBfloor : value v profile.b (X profile.b) ≤ value v profile.b B := by
        rw [profile.bundle_b]
      apply hnone
      apply ac_path_menu_completion_with_exceptions v hnonneg X hXd p profile hb
        profile.a cfg.j [profile.a] right (.single _) pc
        (fun i hiA hi => haR ((List.mem_singleton.mp hiA) ▸ hi))
        T B D hTB hTD hBD hpartition'
        (accepts_three_of_old_floor v _ T B D T hTold hBold hDold profile.a hTfloorA)
        (accepts_three_of_old_floor v _ T B D B hTold hBold hDold profile.b hBfloor) haccJ
      intro i _ _ _
      exact accepts_three_of_old_floor v _ T B D (X i) hTold hBold hDold i le_rfl

end EFXExcessFour

#print axioms EFXExcessFour.ac_path_menu_completion_with_exceptions
#print axioms EFXExcessFour.two_supported_AE_old_safe
#print axioms EFXExcessFour.two_supported_pairs_impossible
