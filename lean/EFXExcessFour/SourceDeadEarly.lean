module

public import EFXExcessFour.SourceDeadMenus

/-! # The two physical menus for an early original cross guard -/

@[expose] public section

namespace EFXExcessFour

theorem accepts_single_pair_own
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (D : Finset Good) (r x h : Good)
    (hx : v i x ≤ value v i D) (hh : v i h ≤ value v i D) :
    AcceptsThree v i D {r} {x, h} D := by
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    have hgr := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i D
  · subst S
    exact pair_deletion_bound_at_observer v i x h _ (value_nonnegative v hv i D) hx hh g hg
  · subst S
    exact value_mono v hv i (Finset.erase_subset g D)

set_option maxHeartbeats 1200000 in
/-- Both original-order early rows are realized with three disjoint full
paths. In the high-p row the opposite endpoint covers only the actual
foreign pair tails; the pool good is a singleton and creates no tail. -/
theorem source_dead_early_guard_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : SourceDeadConfiguration v X p profile)
    (targets : SourceDeadOpposingTargets v X p profile cfg.anchor.q)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (hiq : i < cfg.anchor.q)
    (hgainI : value v i (X i) < value v i {profile.x, profile.d}) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hpα : p ≠ profile.alpha := by tauto
  have hxD : profile.x ≠ profile.d := by tauto
  have hαy : profile.alpha ≠ profile.y := by tauto
  have hXDcore : ({profile.x, profile.d} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hPαcore : ({p, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hαYcore : ({profile.alpha, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hPcore : ({p} : Finset Good) ⊆ profile.core := by simp [ThreePairProfile.core]
  have hYcore : ({profile.y} : Finset Good) ⊆ profile.core := by simp [ThreePairProfile.core]
  have hXDc : ({profile.x, profile.d} : Finset Good).card ≤ 2 := by simp [hxD]
  have hPαc : ({p, profile.alpha} : Finset Good).card ≤ 2 := by simp [hpα]
  have hαYc : ({profile.alpha, profile.y} : Finset Good).card ≤ 2 := by simp [hαy]
  have hPc : ({p} : Finset Good).card ≤ 2 := by simp
  have hYc : ({profile.y} : Finset Good).card ≤ 2 := by simp
  have hXDsafe := profile.core_small_safe v hv hXd hXe hmax {profile.x, profile.d} hXDc hXDcore
  have hPαsafe := profile.core_small_safe v hv hXd hXe hmax {p, profile.alpha} hPαc hPαcore
  have hαYsafe := profile.core_small_safe v hv hXd hXe hmax {profile.alpha, profile.y} hαYc hαYcore
  have hPsafe := profile.core_small_safe v hv hXd hXe hmax {p} hPc hPcore
  have hYsafe := profile.core_small_safe v hv hXd hXe hmax {profile.y} hYc hYcore
  by_cases hpy : v cfg.anchor.q p ≤ v cfg.anchor.q profile.y
  · have hAB : Disjoint ({profile.y} : Finset Good) {profile.x, profile.d} := by
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hAC : Disjoint ({profile.y} : Finset Good) {p, profile.alpha} := by
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hBC : Disjoint ({profile.x, profile.d} : Finset Good) {p, profile.alpha} := by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hcover : ∀ g ∈ profile.core, v cfg.anchor.q g ≤ value v cfg.anchor.q {profile.y} := by
      intro g hg
      rw [value_singleton]
      rw [profile.core_eq_insert_allocatedCore] at hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hpy
      · exact cfg.anchor_allocated_favourite g hg
    exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
      cfg.anchor.q i targets.t cfg.anchor.anchor_path.reachable hi targets.reach_t
      (Or.inl cfg.anchor.anchor_not_b) (Or.inr targets.not_a_t) (Or.inr targets.not_b_t)
      {profile.y} {profile.x, profile.d} {p, profile.alpha} hAB hAC hBC
      hYcore hXDcore hPαcore hYc hXDc hPαc
      (accepts_three_of_core_coverage v hnonneg cfg.anchor.q profile.core {profile.y} _ _ _
        hcover hYc hXDc hPαc hYcore hXDcore hPαcore)
      (accepts_three_of_old_floor v _ _ _ _ _ hYsafe hXDsafe hPαsafe i hgainI.le)
      (accepts_three_of_old_floor v _ _ _ _ _ hYsafe hXDsafe hPαsafe targets.t targets.gain_t.le)
      i (fun h => (lt_asymm hiq h).elim) (fun _ => hgainI.le) (fun _ => targets.gain_t.le)
      (Or.inr (Or.inl ⟨rfl, hgainI⟩))
  · have hyp : v cfg.anchor.q profile.y < v cfg.anchor.q p := lt_of_not_ge hpy
    have hAB : Disjoint ({p} : Finset Good) {profile.x, profile.d} := by
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hAC : Disjoint ({p} : Finset Good) {profile.alpha, profile.y} := by
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hBC : Disjoint ({profile.x, profile.d} : Finset Good) {profile.alpha, profile.y} := by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hcover : ∀ g ∈ profile.core, v cfg.anchor.q g ≤ value v cfg.anchor.q {p} := by
      intro g hg
      rw [value_singleton]
      rw [profile.core_eq_insert_allocatedCore] at hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact le_rfl
      · exact (cfg.anchor_allocated_favourite g hg).trans hyp.le
    have hxCover := targets.alpha_above_x.le.trans
      (individual_le_pair_left v hnonneg targets.t profile.alpha profile.y)
    have hDCover := targets.alpha_above_d.le.trans
      (individual_le_pair_left v hnonneg targets.t profile.alpha profile.y)
    exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
      cfg.anchor.q i targets.t cfg.anchor.anchor_path.reachable hi targets.reach_t
      (Or.inl cfg.anchor.anchor_not_b) (Or.inr targets.not_a_t) (Or.inr targets.not_b_t)
      {p} {profile.x, profile.d} {profile.alpha, profile.y} hAB hAC hBC
      hPcore hXDcore hαYcore hPc hXDc hαYc
      (accepts_three_of_core_coverage v hnonneg cfg.anchor.q profile.core {p} _ _ _
        hcover hPc hXDc hαYc hPcore hXDcore hαYcore)
      (accepts_three_of_old_floor v _ _ _ _ _ hPsafe hXDsafe hαYsafe i hgainI.le)
      (accepts_single_pair_own v hnonneg targets.t {profile.alpha, profile.y} p profile.x profile.d
        hxCover hDCover)
      i (fun h => (lt_asymm hiq h).elim) (fun _ => hgainI.le)
      (fun h => (lt_asymm (hiq.trans targets.before_t) h).elim)
      (Or.inr (Or.inl ⟨rfl, hgainI⟩))

end EFXExcessFour

#print axioms EFXExcessFour.accepts_single_pair_own
#print axioms EFXExcessFour.source_dead_early_guard_impossible
