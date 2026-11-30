module

public import EFXExcessFour.NoSecondSourceMenus
public import EFXExcessFour.Anchor

/-!
# Closing the no-second-nonsource-guard branch

The source comparisons force an actual C observer into the a-region.
Two physical path menus then force b before that observer, and a final
singleton-y menu contradicts the original partial maximum. The only
priority input is the zero-mark record property already used by the anchor.
-/

@[expose] public section

namespace EFXExcessFour

private theorem no_second_cross_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (F : Good) (hF : F ∈ X profile.c) :
    Disjoint ({profile.y, profile.alpha} : Finset Good) {p, F} ∧
      Disjoint ({profile.y, profile.alpha} : Finset Good) {profile.x, profile.beta} ∧
      Disjoint ({p, F} : Finset Good) {profile.x, profile.beta} ∧
      ({profile.y, profile.alpha} : Finset Good) ⊆ profile.core ∧
      ({p, F} : Finset Good) ⊆ profile.core ∧
      ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hFcases : F = profile.d ∨ F = profile.e := by
    simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simp [ThreePairProfile.core]
    · exact profile.pair_c_subset_core hF
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]

theorem no_second_target_no_third
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (F : Good) (hF : F ∈ X profile.c)
    (hgain : value v w (X w) < value v w {p, F}) : False := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨_, _, hdominant⟩ := no_second_origin_values v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  have hxy : v profile.a profile.x < v profile.a profile.y :=
    (individual_le_pair_left v hnonneg profile.a profile.x profile.beta).trans_lt
      (max_lt_iff.mp hdominant).1
  have hyα : profile.y ≠ profile.alpha := goods_ne_of_distinct_bundles X hXd profile.ab.symm
    (by simp [profile.bundle_b]) (by simp [profile.bundle_a])
  have hgainA : value v profile.a (X profile.a) < value v profile.a {profile.y, profile.alpha} := by
    simpa [profile.bundle_a, value, profile.pair_a_ne, hyα] using
      add_lt_add_right hxy (v profile.a profile.alpha)
  obtain ⟨hMH, hMJ, hHJ, hMK, hHK, hJK⟩ := no_second_cross_geometry profile F hF
  have hMold := profile.core_small_safe v hv hXd hXe hmax {profile.y, profile.alpha}
    Finset.card_le_two hMK
  have hHold := profile.core_small_safe v hv hXd hXe hmax {p, F} Finset.card_le_two hHK
  have hJold := profile.core_small_safe v hv hXd hXe hmax {profile.x, profile.beta}
    Finset.card_le_two hJK
  have hnotBa : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.a :=
    fun h => profile.ab.symm (source_reachable_eq profile.a ha h)
  exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
    profile.a w cfg.j Relation.ReflTransGen.refl hw
    (no_second_guard_reach_c v hv X hXd hXe hmax p profile cfg)
    (Or.inl hnotBa) (Or.inr cfg.guard_not_a) (Or.inr cfg.guard_not_b)
    {profile.y, profile.alpha} {p, F} {profile.x, profile.beta} hMH hMJ hHJ hMK hHK hJK
    Finset.card_le_two Finset.card_le_two Finset.card_le_two
    (accepts_three_of_old_floor v _ _ _ _ _ hMold hHold hJold profile.a hgainA.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hMold hHold hJold w hgain.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hMold hHold hJold cfg.j cfg.guard_gain.le)
    w (fun _ => hgainA.le) (fun _ => hgain.le) (fun _ => cfg.guard_gain.le)
    (Or.inr (Or.inl ⟨rfl, hgain⟩))

theorem no_second_target_before_origin
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (cfg : NoSecondConfiguration v X p profile) : profile.b < profile.a := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨s, F, hF, hgain⟩ := unenvied_pair_has_active_observer v hv X hXd hXe hmax
    p profile.free profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c hc
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b s := by
    intro h
    exact no_second_target_no_third v hv X hXd hXe hmax hnone p profile ha hb hc cfg s h F hF hgain
  have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c s := by
    intro h
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.c
      profile.d profile.e profile.pair_c_ne profile.bundle_c ⟨s, F, h, hF, hgain⟩
  have hs : Relation.ReflTransGen (Envy v X) profile.a s := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile s with h | h | h
    · exact h
    · exact (hnotB h).elim
    · exact (hnotC h).elim
  have hFalloc : F ∈ profile.allocatedCore :=
    (profile.mem_allocatedCore_iff F).mpr ⟨profile.c, by simp, hF⟩
  have hsa : s ≤ profile.a := active_endpoint_le_source v hv X hXd hXe hmax p profile
    hNoMarks profile.a s ha hs ⟨F, hFalloc, hgain⟩
  have hsb : s ≠ profile.b := by
    intro h
    apply hnotB
    rw [h]
  have hbs : profile.b < s := by
    by_contra hnot
    have hsb' : s < profile.b := lt_of_le_of_ne (le_of_not_gt hnot) hsb
    obtain ⟨hMH, hMJ, hHJ, hMK, hHK, hJK⟩ := no_second_cross_geometry profile F hF
    have hMold := profile.core_small_safe v hv hXd hXe hmax {profile.y, profile.alpha}
      Finset.card_le_two hMK
    have hHold := profile.core_small_safe v hv hXd hXe hmax {p, F} Finset.card_le_two hHK
    have hJold := profile.core_small_safe v hv hXd hXe hmax {profile.x, profile.beta}
      Finset.card_le_two hJK
    have hcoverB : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b {profile.y, profile.alpha} :=
      fun g hg => (cfg.target_favourite g hg).trans
        (individual_le_pair_left v hnonneg profile.b profile.y profile.alpha)
    exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
      s profile.b cfg.j hs Relation.ReflTransGen.refl
      (no_second_guard_reach_c v hv X hXd hXe hmax p profile cfg)
      (Or.inl hnotB) (Or.inr cfg.guard_not_a) (Or.inr cfg.guard_not_b)
      {p, F} {profile.y, profile.alpha} {profile.x, profile.beta}
      hMH.symm hHJ hMJ hHK hMK hJK Finset.card_le_two Finset.card_le_two Finset.card_le_two
      (accepts_three_of_old_floor v _ _ _ _ _ hHold hMold hJold s hgain.le)
      (accepts_three_of_core_coverage v hnonneg profile.b profile.core
        {profile.y, profile.alpha} {p, F} {profile.y, profile.alpha} {profile.x, profile.beta}
        hcoverB Finset.card_le_two Finset.card_le_two Finset.card_le_two hHK hMK hJK)
      (accepts_three_of_old_floor v _ _ _ _ _ hHold hMold hJold cfg.j cfg.guard_gain.le)
      s (fun _ => hgain.le) (fun h => (lt_asymm hsb' h).elim) (fun _ => cfg.guard_gain.le)
      (Or.inl ⟨rfl, hgain⟩)
  exact hbs.trans_le hsa

end EFXExcessFour

#print axioms EFXExcessFour.no_second_target_no_third
#print axioms EFXExcessFour.no_second_target_before_origin
