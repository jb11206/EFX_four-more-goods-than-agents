module

public import EFXExcessFour.SourceDeadSetup
public import EFXExcessFour.AnchorExchanges

/-!
# Cross guards tested against a genuine third-source favourite

The early allocation has two singleton exceptional rows. The late one
retains A and uses the derived y+H preference at the target-region guard.
Every priority comparison is against the original allocation.
-/

@[expose] public section

namespace EFXExcessFour

theorem accepts_single_pair_single
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent) (D : Finset Good)
    (r x h f : Good) (hx : v i x ≤ value v i D) (hh : v i h ≤ value v i D) :
    AcceptsThree v i D {r} {x, h} {f} := by
  intro S hS g hg
  rcases hS with rfl | rfl | rfl
  · have hgr := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i D
  · exact pair_deletion_bound_at_observer v i x h _ (value_nonnegative v hv i D) hx hh g hg
  · have hgf := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i D

set_option maxHeartbeats 1000000 in
/-- If f is a genuine core favourite at c, is outside A, and is distinct
from y and H, then no b-reached observer can prefer x+H. The endpoint may
equal b, and the anchor may have shared a/c ancestry. -/
theorem source_dead_cross_bound_from_third_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile) (hbc : profile.b < profile.c)
    (f H : Good) (hf : f ∈ profile.core) (hH : H ∈ X profile.c)
    (hfA : f ∉ X profile.a) (hfy : f ≠ profile.y) (hfH : f ≠ H)
    (hfavourite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i) :
    value v i {profile.x, H} ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hpreferred : value v i (X i) < value v i {profile.x, H} := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hxK := profile.pair_a_subset_core hxA
  have hyK := profile.pair_b_subset_core hyB
  have hHK := profile.pair_c_subset_core hH
  have hxH : profile.x ≠ H := goods_ne_of_distinct_bundles X hXd profile.ac hxA hH
  have hyx : profile.y ≠ profile.x := goods_ne_of_distinct_bundles X hXd profile.ab.symm hyB hxA
  have hyH : profile.y ≠ H := goods_ne_of_distinct_bundles X hXd profile.bc hyB hH
  have hfx : f ≠ profile.x := by
    intro heq
    apply hfA
    rw [heq]
    exact hxA
  have hPairCore : ({profile.x, H} : Finset Good) ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgx | hgH
    · subst g
      exact hxK
    · have hgH' := Finset.mem_singleton.mp hgH
      subst g
      exact hHK
  have hYPairCore : ({profile.y, H} : Finset Good) ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgy | hgH
    · subst g
      exact hyK
    · have hgH' := Finset.mem_singleton.mp hgH
      subst g
      exact hHK
  have hnotAC : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.c :=
    fun h => profile.ac (source_reachable_eq profile.c hc h)
  have hnotBC : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.c :=
    fun h => profile.bc (source_reachable_eq profile.c hc h)
  by_cases hEarly : i < cfg.anchor.q
  · have hAB : Disjoint ({profile.y} : Finset Good) {profile.x, H} := by
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hyx, hyH⟩
    have hAC : Disjoint ({profile.y} : Finset Good) {f} :=
      Finset.disjoint_singleton_left.mpr (by simpa only [Finset.mem_singleton] using hfy.symm)
    have hBC : Disjoint ({profile.x, H} : Finset Good) {f} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hfx, hfH⟩
    have hxAllocated : profile.x ∈ profile.allocatedCore :=
      (profile.mem_allocatedCore_iff profile.x).mpr
        ⟨profile.a, by simp [ThreePairProfile.pairOwners], hxA⟩
    have hHAllocated : H ∈ profile.allocatedCore :=
      (profile.mem_allocatedCore_iff H).mpr
        ⟨profile.c, by simp [ThreePairProfile.pairOwners], hH⟩
    have haccQ := accepts_single_pair_single v hnonneg cfg.anchor.q {profile.y}
      profile.y profile.x H f
      (by simpa only [value_singleton] using cfg.anchor_allocated_favourite profile.x hxAllocated)
      (by simpa only [value_singleton] using cfg.anchor_allocated_favourite H hHAllocated)
    have haccI := accepts_single_pair_single v hnonneg i {profile.x, H}
      profile.y profile.x H f (individual_le_pair_left v hnonneg i profile.x H)
      (individual_le_pair_right v hnonneg i profile.x H)
    have haccC := accepts_single_pair_single v hnonneg profile.c {f}
      profile.y profile.x H f
      (by simpa only [value_singleton] using hfavourite profile.x hxK)
      (by simpa only [value_singleton] using hfavourite H hHK)
    exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
      cfg.anchor.q i profile.c cfg.anchor.anchor_path.reachable hi Relation.ReflTransGen.refl
      (Or.inl cfg.anchor.anchor_not_b) (Or.inr hnotAC) (Or.inr hnotBC)
      {profile.y} {profile.x, H} {f} hAB hAC hBC
      (Finset.singleton_subset_iff.mpr hyK) hPairCore (Finset.singleton_subset_iff.mpr hf)
      (by simp) (by simp [hxH]) (by simp) haccQ haccI haccC i
      (fun h => (lt_asymm hEarly h).elim) (fun _ => hpreferred.le)
      (fun h => (lt_asymm (hEarly.trans cfg.anchor_before_c) h).elim)
      (Or.inr (Or.inl ⟨rfl, hpreferred⟩))
  · have hiq : i ≠ cfg.anchor.q := by
      intro heq
      exact cfg.anchor.anchor_not_b (heq ▸ hi)
    have hqi : cfg.anchor.q < i := by omega
    obtain ⟨_hfavI, hpreferredY, hib⟩ := source_dead_late_cross_guard v hv X hXd hXe hmax
      p profile ha hb hc cfg H hH i hi hqi hpreferred
    have hAB : Disjoint (X profile.a) {profile.y, H} := by
      apply Finset.disjoint_left.mpr
      intro g hgA hgPair
      rcases Finset.mem_insert.mp hgPair with hgy | hgH
      · subst g
        exact Finset.disjoint_left.mp (hXd profile.ab) hgA hyB
      · have hgh := Finset.mem_singleton.mp hgH
        subst g
        exact Finset.disjoint_left.mp (hXd profile.ac) hgA hH
    have hAC : Disjoint (X profile.a) {f} := Finset.disjoint_singleton_right.mpr hfA
    have hBC : Disjoint ({profile.y, H} : Finset Good) {f} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hfy, hfH⟩
    have hAc : (X profile.a).card ≤ 2 := by simp [profile.bundle_a, profile.pair_a_ne]
    have hBc : ({profile.y, H} : Finset Good).card ≤ 2 := by simp [hyH]
    have hCc : ({f} : Finset Good).card ≤ 2 := by simp
    have hAsafe := old_bundle_safe v X hXe profile.a
    have hBsafe := profile.core_pair_safe v hv hXd hXe hmax profile.y H hyK hHK
    have hCsafe := singleton_safe v (fun k => value v k (X k))
      (fun k => value_nonnegative v hnonneg k (X k)) f
    have hnotBA : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.a :=
      fun h => profile.ab.symm (source_reachable_eq profile.a ha h)
    have haccA := accepts_three_of_old_floor v _ (X profile.a) {profile.y, H} {f}
      (X profile.a) hAsafe hBsafe hCsafe profile.a le_rfl
    have haccI := accepts_three_of_old_floor v _ (X profile.a) {profile.y, H} {f}
      {profile.y, H} hAsafe hBsafe hCsafe i hpreferredY.le
    have haccC := accepts_three_of_core_coverage v hnonneg profile.c profile.core {f}
      (X profile.a) {profile.y, H} {f}
      (fun g hg => by simpa only [value_singleton] using hfavourite g hg)
      hAc hBc hCc profile.pair_a_subset_core hYPairCore (Finset.singleton_subset_iff.mpr hf)
    exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
      profile.a i profile.c Relation.ReflTransGen.refl hi Relation.ReflTransGen.refl
      (Or.inl hnotBA) (Or.inr hnotAC) (Or.inr hnotBC)
      (X profile.a) {profile.y, H} {f} hAB hAC hBC
      profile.pair_a_subset_core hYPairCore (Finset.singleton_subset_iff.mpr hf)
      hAc hBc hCc haccA haccI haccC i (fun _ => le_rfl) (fun _ => hpreferredY.le)
      (fun h => (lt_asymm (hib.trans_lt hbc) h).elim)
      (Or.inr (Or.inl ⟨rfl, hpreferredY⟩))

end EFXExcessFour

#print axioms EFXExcessFour.accepts_single_pair_single
#print axioms EFXExcessFour.source_dead_cross_bound_from_third_favourite
