module

public import EFXExcessFour.SourceDeadCrossBounds
public import EFXExcessFour.DeadRegionCrosses

/-!
# The third source has an actual favourite in its own pair

Incoming activity is chosen from the actual old source graph. Each
excluded foreign favourite produces either a physical path improvement
or the proved dead-region completion.
-/

@[expose] public section

namespace EFXExcessFour

/-- Replacing H at source c by x preserves its utility whenever x covers
H. An a-path to the pool pair p+H then gives a strict Pareto improvement. -/
theorem third_source_replacement_forbids_pool_pair
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (H F : Good) (hHF : H ≠ F) (hC : X profile.c = {H, F})
    (hHx : v profile.c H ≤ v profile.c profile.x)
    (s : Fin n) (hs : Relation.ReflTransGen (Envy v X) profile.a s) :
    value v s {p, H} ≤ value v s (X s) := by
  classical
  by_contra hbad
  have hgain : value v s (X s) < value v s {p, H} := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hHC : H ∈ X profile.c := by simp [hC]
  have hFC : F ∈ X profile.c := by simp [hC]
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hpH : p ≠ H := fun heq => profile.free profile.c
    ((congrArg (fun g : Good => g ∈ X profile.c) heq).mpr hHC)
  have hpF : p ≠ F := fun heq => profile.free profile.c
    ((congrArg (fun g : Good => g ∈ X profile.c) heq).mpr hFC)
  have hpx : p ≠ profile.x := fun heq => profile.free profile.a
    ((congrArg (fun g : Good => g ∈ X profile.a) heq).mpr hxA)
  have hxH := goods_ne_of_distinct_bundles X hXd profile.ac hxA hHC
  have hxF := goods_ne_of_distinct_bundles X hXd profile.ac hxA hFC
  have hAB : Disjoint ({p, H} : Finset Good) (X profile.b) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgB
    rcases Finset.mem_insert.mp hg with hgp | hgH
    · subst g
      exact profile.free profile.b hgB
    · have hgH' := Finset.mem_singleton.mp hgH
      subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) hgB hHC
  have hAC : Disjoint ({p, H} : Finset Good) {profile.x, F} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hpx, hpF⟩, ⟨hxH.symm, hHF⟩⟩
  have hBC : Disjoint (X profile.b) {profile.x, F} := by
    apply Finset.disjoint_left.mpr
    intro g hgB hg
    rcases Finset.mem_insert.mp hg with hgx | hgF
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ab) hxA hgB
    · have hgF' := Finset.mem_singleton.mp hgF
      subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) hgB hFC
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hxK := profile.pair_a_subset_core hxA
  have hHK := profile.pair_c_subset_core hHC
  have hFK := profile.pair_c_subset_core hFC
  have hAK : ({p, H} : Finset Good) ⊆ profile.core := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hpK hHK
  have hCK : ({profile.x, F} : Finset Good) ⊆ profile.core := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hxK hFK
  have hAsafe := profile.core_pair_safe v hv hXd hXe hmax p H hpK hHK
  have hBsafe := old_bundle_safe v X hXe profile.b
  have hCsafe := profile.core_pair_safe v hv hXd hXe hmax profile.x F hxK hFK
  have hCgain : value v profile.c (X profile.c) ≤ value v profile.c {profile.x, F} := by
    simpa [hC, value, hHF, hxF] using add_le_add_right hHx (v profile.c F)
  exact one_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile hb hc s hs
    {p, H} (X profile.b) {profile.x, F} hAB hAC hBC
    (Finset.union_subset (Finset.union_subset hAK profile.pair_b_subset_core) hCK)
    hAsafe hBsafe hCsafe hgain
    (accepts_three_of_old_floor v _ _ _ _ _ hAsafe hBsafe hCsafe profile.b le_rfl)
    (accepts_three_of_old_floor v _ _ _ _ _ hAsafe hBsafe hCsafe profile.c hCgain)
    (fun _ => le_rfl) (fun _ => hCgain)

theorem source_dead_alpha_cross_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceGuardConfiguration v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (H : Good) (hH : H ∈ X profile.c) :
    value v i {profile.alpha, H} < value v i (X i) := by
  have hαH : profile.alpha ≠ H := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) hH
  have hsubset : ({profile.alpha, H} : Finset Good) ⊆ {profile.alpha, profile.d, profile.e} := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgH
    · exact Finset.mem_insert_self _ _
    · have hgH' := Finset.mem_singleton.mp hgH
      subst g
      exact Finset.mem_insert_of_mem (by simpa only [profile.bundle_c] using hH)
  have hiU := target_region_subset_original_cut v hv X hXd hXe hmax p profile ha hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b hi
  exact (source_guard_complement_cut_bound v hv X hXd hXe hmax p profile ha hb hc cfg
    {profile.alpha, H} hsubset (by simp [hαH]) i hiU).trans_le
    (priorityThreshold_le_old v X (profile.coreMaximum v) cfg.q
      (profile.coreMaximum_le_old v hv hXd hXe hmax) i)

set_option maxHeartbeats 800000 in
/-- The favourite is chosen by finite maximization; no favourite location
is assumed. Pool-bottom handles the possible maximum at the free good. -/
theorem source_dead_third_favourite_in_own_pair
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile) (hbc : profile.b < profile.c) :
    ∃ G ∈ X profile.c, ∀ g ∈ profile.core, v profile.c g ≤ v profile.c G := by
  classical
  have hDead : DeadSource v X p profile.swapBC profile.swapBC.c := by
    intro w hw hactive
    change Relation.ReflTransGen (Envy v X) profile.b w at hw
    exact cfg.target_dead w hw
      (by simpa only [CoreActive, profile.allocatedCore_swapBC] using hactive)
  obtain ⟨_, s, H, hs, hH, hgain⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p
    profile.swapBC ha hc hDead
  change Relation.ReflTransGen (Envy v X) profile.a s at hs
  change H ∈ X profile.c at hH
  have hNotX : ¬ (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.x) := by
    intro hfav
    have hHx := hfav H (profile.pair_c_subset_core hH)
    have hH' : H = profile.d ∨ H = profile.e := by
      simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hH
    rcases hH' with rfl | rfl
    · exact not_lt_of_ge (third_source_replacement_forbids_pool_pair v hv X hXd hXe hmax p
        profile hb hc profile.d profile.e profile.pair_c_ne profile.bundle_c hHx s hs) hgain
    · exact not_lt_of_ge (third_source_replacement_forbids_pool_pair v hv X hXd hXe hmax p
        profile hb hc profile.e profile.d profile.pair_c_ne.symm
        (profile.bundle_c.trans (Finset.pair_comm _ _)) hHx s hs) hgain
  have hNotBeta : ¬ (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.beta) := by
    intro hfav
    apply hnone
    apply dead_target_all_crosses_completion v hv hgeneric X hXd hXe hmax p profile ha hc
      cfg.target_dead
    intro i hi g hg H hH
    have hgalpha : g = profile.x ∨ g = profile.alpha := by
      simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hg
    rcases hgalpha with rfl | rfl
    · apply source_dead_cross_bound_from_third_favourite v hv X hXd hXe hmax p profile ha hb hc
        cfg hbc profile.beta H (by simp [ThreePairProfile.core]) hH _ profile.pair_b_ne.symm _
        hfav i hi
      · intro hbad
        exact Finset.disjoint_left.mp (hXd profile.ab) hbad (by simp [profile.bundle_b])
      · exact goods_ne_of_distinct_bundles X hXd profile.bc (by simp [profile.bundle_b]) hH
    · exact (source_dead_alpha_cross_bound v hv X hXd hXe hmax p profile ha hb hc
        cfg.anchor i hi H hH).le
  obtain ⟨hyx, hαβ⟩ := source_guard_initial_value_comparisons v X p profile ha hb
    cfg.anchor.source_guard_gain
  obtain ⟨f, hf, hmaxf⟩ := Finset.exists_max_image profile.core (v profile.c)
    ⟨p, by simp [ThreePairProfile.core]⟩
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with hfp | hfx | hfa | hfy | hfb | hfd | hfe
  · have hpE := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
      profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c
    refine ⟨profile.e, by simp [profile.bundle_c], ?_⟩
    intro g hg
    have h := hmaxf g hg
    rw [hfp] at h
    exact h.trans hpE
  · exact (hNotX (by simpa only [hfx] using hmaxf)).elim
  · have h := hmaxf profile.beta (by simp [ThreePairProfile.core])
    rw [hfa] at h
    exact (not_lt_of_ge h hαβ).elim
  · have h := hmaxf profile.x (by simp [ThreePairProfile.core])
    rw [hfy] at h
    exact (not_lt_of_ge h hyx).elim
  · exact (hNotBeta (by simpa only [hfb] using hmaxf)).elim
  · exact ⟨profile.d, by simp [profile.bundle_c], by simpa only [hfd] using hmaxf⟩
  · exact ⟨profile.e, by simp [profile.bundle_c], by simpa only [hfe] using hmaxf⟩

end EFXExcessFour

#print axioms EFXExcessFour.third_source_replacement_forbids_pool_pair
#print axioms EFXExcessFour.source_dead_alpha_cross_bound
#print axioms EFXExcessFour.source_dead_third_favourite_in_own_pair
