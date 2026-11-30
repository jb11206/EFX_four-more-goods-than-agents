module

public import EFXExcessFour.SupportedComplement
public import EFXExcessFour.DetachedSingletonMenu
public import EFXExcessFour.FiniteMenus

/-!
# Completing a normalized own-favourite origin

The initial guard is an actual uniquely c-reached nonsource. The two-pair
closure supplies old safety of its complementary triple. A real private
entry and an actual best pair then give the three complete suffix menus
needed for own-favourite reanchoring.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 1200000 in
theorem own_favourite_supported_origin_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavouriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hab : profile.a < profile.b)
    (hfavouriteA : ∃ f ∈ X profile.a, ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f)
    (j : Fin n) (hIn : ∃ w, Envy v X w j)
    (hnotaj : ¬ Relation.ReflTransGen (Envy v X) profile.a j)
    (hnotbj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) : False := by
  classical
  let T : Finset Good := {profile.alpha, profile.d, profile.e}
  let Q : Finset Good := {p, profile.y}
  let J : Finset Good := {profile.x, profile.beta}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hTcard : T.card = 3 := by simp [T, hαD, hαE, profile.pair_c_ne]
  have hJcard : J.card = 2 := by simp [J, hxβ]
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hpartitionCore : T ∪ Q ∪ J = profile.core := by
    ext g
    simp only [T, Q, J, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hTK : T ⊆ profile.core := by
    rw [← hpartitionCore]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hQK : Q ⊆ profile.core := by
    rw [← hpartitionCore]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hJK : J ⊆ profile.core := by
    rw [← hpartitionCore]
    exact Finset.subset_union_right
  have hTsafe : DeletionSafe v (fun i => value v i (X i)) T :=
    supported_complement_old_safe v hv X hXd hXe hmax hnone p profile ha hb hc
      q vertices path hactive hnotbq hqb hfavouriteB j (Or.inl hIn) hnotaj hnotbj hguard (Or.inl hab)
  have hQcore : DeletionSafe v (profile.coreMaximum v) Q :=
    profile.pair_safe_at_coreMaximum v hnonneg p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hJcore : DeletionSafe v (profile.coreMaximum v) J :=
    profile.pair_safe_at_coreMaximum v hnonneg profile.x profile.beta
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hQold : DeletionSafe v (fun i => value v i (X i)) Q :=
    fun i g hg => (hQcore i g hg).trans (hcoreOld i)
  have hJold : DeletionSafe v (fun i => value v i (X i)) J :=
    fun i g hg => (hJcore i g hg).trans (hcoreOld i)
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr hfavouriteB).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have hthetaB : priorityThreshold v X (profile.coreMaximum v) q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge hqb.le]
  have haccB : AcceptsThree v profile.b Q T Q J := by
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · have hcard : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg, hTcard]
      have hsub := Finset.erase_subset g T
      have htransition := initial_guard_pair_transition v hv X hXd hXe hmax hnone p profile
        ha hb hc q vertices path hactive hnotbq hqb hfavouriteB j (Or.inl hIn) hnotaj hnotbj
        hguard (T.erase g) (hsub.trans hTK) hcard (hQT.mono_right hsub) (hJT.mono_right hsub)
      have hbound := (htransition.1 profile.b Relation.ReflTransGen.refl).le
      rw [hthetaB] at hbound
      exact hbound.trans hcoverB
    · exact (hQcore profile.b g hg).trans hcoverB
    · exact (hJcore profile.b g hg).trans hcoverB
  let relabelled := profile.swapBC.swapAB
  obtain ⟨entry, rho, hentry, hgainC, hprivate, hentryReach, _hminimal⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p relabelled
      hc ha j hIn hnotaj hnotbj
  change value v profile.c (X profile.c) < v profile.c rho at hgainC
  change (∀ i, i ≠ profile.c → v i rho ≤ value v i (X i)) at hprivate
  have hrho := profile.singleton_outside_core hXd entry rho hentry
  have hlowB := original_guard_ancestor_good_low_at_target v hv X hXd hXe hmax p profile
    ha hb hc q vertices path hactive hqb hfavouriteB j hguard entry rho hentry hentryReach
  obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) hentryReach
  have hjc : j ≠ profile.c := by
    intro hj
    obtain ⟨w, hw⟩ := hIn
    exact hc w (hj ▸ hw)
  have hCsub : X profile.c ⊆ T := by
    rw [profile.bundle_c]
    intro g hg
    exact Finset.mem_insert_of_mem hg
  have hTfloorC := value_mono v hnonneg profile.c hCsub
  have haccCTriple := accepts_three_of_old_floor v _ T Q J T hTsafe hQold hJold profile.c hTfloorC
  have haccCSingleton : AcceptsThree v profile.c {rho} T Q J :=
    accepts_three_of_old_floor v _ T Q J {rho} hTsafe hQold hJold profile.c
      (by simpa only [value_singleton] using hgainC.le)
  by_cases hAlpha : profile.coreMaximum v profile.a ≤ v profile.a profile.alpha
  · have hαT : v profile.a profile.alpha ≤ value v profile.a T := by
      simpa only [value_singleton] using value_mono v hnonneg profile.a
        (show ({profile.alpha} : Finset Good) ⊆ T by simp [T])
    have haccA : AcceptsThree v profile.a T T Q J := by
      intro S hS g hg
      rcases hS with rfl | rfl | rfl
      · exact value_mono v hnonneg profile.a (Finset.erase_subset g T)
      · exact (hQcore profile.a g hg).trans (hAlpha.trans hαT)
      · exact (hJcore profile.a g hg).trans (hAlpha.trans hαT)
    exact hnone (detached_singleton_complement_completion v hv X hXd hXe hmax p profile ha hb hc
      entry j rho hentry right pe hguard (fun i _ => hTsafe i) T {rho} (Or.inl ⟨rfl, rfl⟩)
      haccA haccB haccCSingleton)
  · have hX : profile.coreMaximum v profile.a ≤ v profile.a profile.x := by
      obtain ⟨f, hf, hfavorite⟩ := hfavouriteA
      have hfCases : f = profile.x ∨ f = profile.alpha := by
        simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hf
      rcases hfCases with hfx | hfα
      · subst f
        exact (profile.coreMaximum_le_iff v profile.a _).mpr hfavorite
      · subst f
        exact (hAlpha ((profile.coreMaximum_le_iff v profile.a _).mpr hfavorite)).elim
    have hcoreJ : profile.coreMaximum v profile.a ≤ value v profile.a J :=
      hX.trans (individual_le_pair_left v hnonneg profile.a profile.x profile.beta)
    by_cases hTcover : ∀ g ∈ T, value v profile.a (T.erase g) ≤ value v profile.a J
    · have haccA : AcceptsThree v profile.a J T Q J := by
        intro S hS g hg
        rcases hS with rfl | rfl | rfl
        · exact hTcover g hg
        · exact (hQcore profile.a g hg).trans hcoreJ
        · exact (hJcore profile.a g hg).trans hcoreJ
      have hpartition : J ∪ Q ∪ T = profile.core := by
        rw [← hpartitionCore]
        ac_rfl
      apply hnone
      apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile
        J Q T hQJ.symm hJT hQT hpartition
        (accepts_three_reorder v profile.a J T Q J J Q T haccA (by intro S hS; tauto))
        (accepts_three_reorder v profile.b Q T Q J J Q T haccB (by intro S hS; tauto))
        (accepts_three_reorder v profile.c T T Q J J Q T haccCTriple (by intro S hS; tauto))
      intro i _ _ _
      exact accepts_three_of_old_floor v _ J Q T (X i) hJold hQold hTsafe i le_rfl
    · push Not at hTcover
      obtain ⟨g, hg, hbadPair⟩ := hTcover
      have hbadCard : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg, hTcard]
      obtain ⟨D, hbest⟩ := exists_best_pair_within v profile.a T
        ⟨T.erase g, Finset.erase_subset g T, hbadCard⟩
      have hJD : value v profile.a J < value v profile.a D :=
        hbadPair.trans_le (hbest.2.2 (T.erase g) (Finset.erase_subset g T) hbadCard)
      have hcoreD : profile.coreMaximum v profile.a < value v profile.a D := hcoreJ.trans_lt hJD
      have hTbest : ∀ f ∈ T, value v profile.a (T.erase f) ≤ value v profile.a D := by
        intro f hf
        apply hbest.2.2 (T.erase f) (Finset.erase_subset f T)
        rw [Finset.card_erase_of_mem hf, hTcard]
      by_cases hlowA : v profile.a rho ≤ value v profile.a D
      · have hdiff : (T \ D).card = 1 := by
          rw [Finset.card_sdiff_of_subset hbest.1, hTcard, hbest.2.1]
        obtain ⟨ell, hell⟩ := Finset.card_eq_one.mp hdiff
        have hellDiff : ell ∈ T \ D := by simp [hell]
        have hellT := (Finset.mem_sdiff.mp hellDiff).1
        have hellNot := (Finset.mem_sdiff.mp hellDiff).2
        have hellK := hTK hellT
        have hsplit : D ∪ {ell} = T := by
          rw [← hell]
          exact Finset.union_sdiff_of_subset hbest.1
        have hDK := hbest.1.trans hTK
        have hρell : rho ≠ ell := by
          intro heq
          apply hrho
          rw [heq]
          exact hellK
        have hDnew : Disjoint D {rho, ell} := by
          apply Finset.disjoint_left.mpr
          intro f hfD hfR
          rcases Finset.mem_insert.mp hfR with hfr | hfl
          · subst f
            exact hrho (hDK hfD)
          · have hfe := Finset.mem_singleton.mp hfl
            subst f
            exact hellNot hfD
        have hQnew : Disjoint Q {rho, ell} := by
          apply Finset.disjoint_left.mpr
          intro f hfQ hfR
          rcases Finset.mem_insert.mp hfR with hfr | hfl
          · subst f
            exact hrho (hQK hfQ)
          · have hfe := Finset.mem_singleton.mp hfl
            subst f
            exact Finset.disjoint_left.mp hQT hfQ hellT
        have hJnew : Disjoint J {rho, ell} := by
          apply Finset.disjoint_left.mpr
          intro f hfJ hfR
          rcases Finset.mem_insert.mp hfR with hfr | hfl
          · subst f
            exact hrho (hJK hfJ)
          · have hfe := Finset.mem_singleton.mp hfl
            subst f
            exact Finset.disjoint_left.mp hJT hfJ hellT
        have hpartition : D ∪ Q ∪ J ∪ {rho, ell} = profile.core ∪ {rho} := by
          have hpair : ({rho, ell} : Finset Good) = {rho} ∪ {ell} := by simp
          rw [hpair, ← hpartitionCore, ← hsplit]
          ac_rfl
        have hdisjoint := four_blocks_pairwise D Q J {rho, ell}
          (hQT.symm.mono_left hbest.1) (hJT.symm.mono_left hbest.1) hDnew hQJ hQnew hJnew
        have hcard : ∀ k : Fin 4, (![D, Q, J, {rho, ell}] k).card ≤ 2 := by
          intro k
          fin_cases k
          · exact hbest.2.1.le
          · exact profile.fork_pair_card.le
          · exact hJcard.le
          · simp [hρell]
        have hcover : ∀ k : Fin 4, ∀ f ∈ profile.core ∪ {rho},
            v (![profile.a, profile.b, j, profile.c] k) f ≤
              value v (![profile.a, profile.b, j, profile.c] k) (![D, Q, J, {rho, ell}] k) := by
          intro k f hf
          fin_cases k
          · rcases Finset.mem_union.mp hf with hfK | hfR
            · exact (profile.individual_le_coreMaximum v profile.a f hfK).trans hcoreD.le
            · have hfr := Finset.mem_singleton.mp hfR
              subst f
              exact hlowA
          · rcases Finset.mem_union.mp hf with hfK | hfR
            · exact (hfavouriteB f hfK).trans (individual_le_pair_right v hnonneg profile.b p profile.y)
            · have hfr := Finset.mem_singleton.mp hfR
              subst f
              exact hlowB.le.trans (individual_le_pair_right v hnonneg profile.b p profile.y)
          · rcases Finset.mem_union.mp hf with hfK | hfR
            · exact (profile.core_individual_bound v hv hXd hXe hmax j f hfK).trans hguard.le
            · have hfr := Finset.mem_singleton.mp hfR
              subst f
              exact (hprivate j hjc).trans hguard.le
          · have hρpair := individual_le_pair_left v hnonneg profile.c rho ell
            rcases Finset.mem_union.mp hf with hfK | hfR
            · exact (profile.core_individual_bound v hv hXd hXe hmax profile.c f hfK).trans
                (hgainC.le.trans hρpair)
            · have hfr := Finset.mem_singleton.mp hfR
              subst f
              exact hρpair
        apply hnone
        exact private_four_small_menu_completion v hv X hXd hXe hmax p profile hc
          profile.a profile.b entry j rho hentry Relation.ReflTransGen.refl Relation.ReflTransGen.refl
          hentryReach (fun h => profile.ab.symm (source_reachable_eq profile.a ha h))
          hnotaj hnotbj hprivate D Q J {rho, ell} hpartition hdisjoint hcard hcover
      · have hhighA : value v profile.a D < v profile.a rho := lt_of_not_ge hlowA
        have hcoverA : profile.coreMaximum v profile.a ≤ value v profile.a {rho} := by
          rw [value_singleton]
          exact hcoreD.le.trans hhighA.le
        have haccA : AcceptsThree v profile.a {rho} T Q J := by
          intro S hS f hf
          rcases hS with rfl | rfl | rfl
          · simpa only [value_singleton] using (hTbest f hf).trans hhighA.le
          · exact (hQcore profile.a f hf).trans hcoverA
          · exact (hJcore profile.a f hf).trans hcoverA
        exact hnone (detached_singleton_complement_completion v hv X hXd hXe hmax p profile ha hb hc
          entry j rho hentry right pe hguard (fun i _ => hTsafe i) {rho} T (Or.inr ⟨rfl, rfl⟩)
          haccA haccB haccCTriple)

end EFXExcessFour

#print axioms EFXExcessFour.own_favourite_supported_origin_impossible
