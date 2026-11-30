module

public import EFXExcessFour.SourceDeadFavourite

/-!
# Opposing targets in the remaining source-guard case

The distinguished good d is an actual favourite at source c. The
remaining cross guard is forced by complete allocation existence; its
top-pair test forces the two particular opposing pool targets.
-/

@[expose] public section

namespace EFXExcessFour

theorem source_dead_last_cross_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile) (hbc : profile.b < profile.c)
    (hfavourite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d) :
    (∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      value v i {profile.alpha, profile.e} ≤ value v i (X i) ∧
      value v i {profile.x, profile.e} ≤ value v i (X i) ∧
      value v i {profile.alpha, profile.d} ≤ value v i (X i)) ∧
      ∃ i, Relation.ReflTransGen (Envy v X) profile.b i ∧
        value v i (X i) < value v i {profile.x, profile.d} := by
  have hDnotA : profile.d ∉ X profile.a := by
    intro hD
    exact Finset.disjoint_left.mp (hXd profile.ac) hD (by simp [profile.bundle_c])
  have hDy : profile.d ≠ profile.y := goods_ne_of_distinct_bundles X hXd profile.bc.symm
    (by simp [profile.bundle_c]) (by simp [profile.bundle_b])
  have hXE : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      value v i {profile.x, profile.e} ≤ value v i (X i) :=
    fun i hi => source_dead_cross_bound_from_third_favourite v hv X hXd hXe hmax p profile
      ha hb hc cfg hbc profile.d profile.e (by simp [ThreePairProfile.core])
      (by simp [profile.bundle_c]) hDnotA hDy profile.pair_c_ne hfavourite i hi
  have hCross : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      value v i {profile.alpha, profile.e} ≤ value v i (X i) ∧
      value v i {profile.x, profile.e} ≤ value v i (X i) ∧
      value v i {profile.alpha, profile.d} ≤ value v i (X i) := by
    intro i hi
    exact ⟨(source_dead_alpha_cross_bound v hv X hXd hXe hmax p profile ha hb hc cfg.anchor
      i hi profile.e (by simp [profile.bundle_c])).le, hXE i hi,
      (source_dead_alpha_cross_bound v hv X hXd hXe hmax p profile ha hb hc cfg.anchor
      i hi profile.d (by simp [profile.bundle_c])).le⟩
  refine ⟨hCross, ?_⟩
  by_contra hMissing
  have hXD : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      value v i {profile.x, profile.d} ≤ value v i (X i) := by
    intro i hi
    exact le_of_not_gt (fun hgain => hMissing ⟨i, hi, hgain⟩)
  apply hnone
  apply dead_target_all_crosses_completion v hv hgeneric X hXd hXe hmax p profile ha hc cfg.target_dead
  intro i hi g hg H hH
  have hg' : g = profile.x ∨ g = profile.alpha := by
    simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hg
  have hH' : H = profile.d ∨ H = profile.e := by
    simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hH
  rcases hg' with rfl | rfl <;> rcases hH' with rfl | rfl
  · exact hXD i hi
  · exact (hCross i hi).2.1
  · exact (hCross i hi).2.2
  · exact (hCross i hi).1

set_option maxHeartbeats 800000 in
/-- Every actual pair in alpha,beta,e is strictly below the favourite d
at c. A contrary pair completes the two improving anchor/guard paths
with a physically disjoint, accepting direct row at c. -/
theorem source_dead_third_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile)
    (hfavourite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (hgainI : value v i (X i) < value v i {profile.x, profile.d})
    (P : Finset Good) (hP : P ⊆ {profile.alpha, profile.beta, profile.e}) (hPcard : P.card ≤ 2) :
    value v profile.c P < v profile.c profile.d := by
  classical
  by_contra hbad
  have hcoverD : v profile.c profile.d ≤ value v profile.c P := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hpx : p ≠ profile.x := by tauto
  have hpD : p ≠ profile.d := by tauto
  have hpy : p ≠ profile.y := by tauto
  have hyx : profile.y ≠ profile.x := by tauto
  have hyD : profile.y ≠ profile.d := by tauto
  have hxD : profile.x ≠ profile.d := by tauto
  have hAB : Disjoint ({p, profile.y} : Finset Good) {profile.x, profile.d} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hpx, hpD⟩, ⟨hyx, hyD⟩⟩
  have hAC : Disjoint ({p, profile.y} : Finset Good) P := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgP
    have hgT := hP hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ hgT
    rcases hgQ with rfl | rfl <;> tauto
  have hBC : Disjoint ({profile.x, profile.d} : Finset Good) P := by
    apply Finset.disjoint_left.mpr
    intro g hgB hgP
    have hgT := hP hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgB hgT
    rcases hgB with rfl | rfl <;> tauto
  have hAK : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hBK : ({profile.x, profile.d} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hCK : P ⊆ profile.core := by
    intro g hg
    have hgT := hP hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgT
    rcases hgT with rfl | rfl | rfl <;> simp [ThreePairProfile.core]
  have hAc : ({p, profile.y} : Finset Good).card ≤ 2 := by simp [hpy]
  have hBc : ({profile.x, profile.d} : Finset Good).card ≤ 2 := by simp [hxD]
  have hAsafe := profile.core_small_safe v hv hXd hXe hmax {p, profile.y} hAc hAK
  have hBsafe := profile.core_small_safe v hv hXd hXe hmax {profile.x, profile.d} hBc hBK
  have hCsafe := profile.core_small_safe v hv hXd hXe hmax P hPcard hCK
  have hnotAC : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.c :=
    fun h => profile.ac (source_reachable_eq profile.c hc h)
  have hnotBC : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.c :=
    fun h => profile.bc (source_reachable_eq profile.c hc h)
  exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
    cfg.anchor.q i profile.c cfg.anchor.anchor_path.reachable hi Relation.ReflTransGen.refl
    (Or.inl cfg.anchor.anchor_not_b) (Or.inr hnotAC) (Or.inr hnotBC)
    {p, profile.y} {profile.x, profile.d} P hAB hAC hBC hAK hBK hCK hAc hBc hPcard
    (accepts_three_of_old_floor v _ _ _ _ _ hAsafe hBsafe hCsafe cfg.anchor.q cfg.anchor.anchor_gain.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hAsafe hBsafe hCsafe i hgainI.le)
    (accepts_three_of_core_coverage v hnonneg profile.c profile.core P _ _ _
      (fun g hg => (hfavourite g hg).trans hcoverD) hAc hBc hPcard hAK hBK hCK)
    cfg.anchor.q (fun _ => cfg.anchor.anchor_gain.le) (fun _ => hgainI.le)
    (fun h => (lt_asymm cfg.anchor_before_c h).elim)
    (Or.inl ⟨rfl, cfg.anchor.anchor_gain⟩)

structure SourceDeadOpposingTargets
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (q : Fin n) where
  s : Fin n
  reach_s : Relation.ReflTransGen (Envy v X) profile.a s
  gain_s : value v s (X s) < value v s {p, profile.d}
  t : Fin n
  reach_t : Relation.ReflTransGen (Envy v X) profile.c t
  not_a_t : ¬ Relation.ReflTransGen (Envy v X) profile.a t
  not_b_t : ¬ Relation.ReflTransGen (Envy v X) profile.b t
  gain_t : value v t (X t) < value v t {p, profile.alpha}
  before_t : q < t
  alpha_above_x : v t profile.x < v t profile.alpha
  alpha_above_d : v t profile.d < v t profile.alpha

set_option maxHeartbeats 1000000 in
theorem source_dead_opposing_targets
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile)
    (hfavourite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (hgainI : value v i (X i) < value v i {profile.x, profile.d})
    (hCross : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      value v i {profile.alpha, profile.e} ≤ value v i (X i) ∧
      value v i {profile.x, profile.e} ≤ value v i (X i) ∧
      value v i {profile.alpha, profile.d} ≤ value v i (X i)) :
    Nonempty (SourceDeadOpposingTargets v X p profile cfg.anchor.q) := by
  classical
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hβE : profile.beta ≠ profile.e := by tauto
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hpx : p ≠ profile.x := by tauto
  have hpα : p ≠ profile.alpha := by tauto
  have hpD : p ≠ profile.d := by tauto
  have hpair := source_dead_third_pair_bound v hv X hXd hXe hmax p profile hc cfg hfavourite
    i hi hgainI {profile.beta, profile.e}
    (by intro g hg; exact Finset.mem_insert_of_mem hg) (by simp [hβE])
  have hguard := cfg.anchor.source_guard_gain
  rw [show value v profile.c {profile.beta, profile.e} = v profile.c profile.beta + v profile.c profile.e
      by simp [value, hβE]] at hpair
  rw [profile.bundle_c, show value v profile.c {profile.d, profile.e} =
      v profile.c profile.d + v profile.c profile.e by simp [value, profile.pair_c_ne],
    show value v profile.c {profile.x, profile.beta} = v profile.c profile.x + v profile.c profile.beta
      by simp [value, hxβ]] at hguard
  have hEx : v profile.c profile.e ≤ v profile.c profile.x := by linarith [hv profile.c profile.e]
  have hNoPE : ∀ s, Relation.ReflTransGen (Envy v X) profile.a s →
      value v s {p, profile.e} ≤ value v s (X s) :=
    third_source_replacement_forbids_pool_pair v hv X hXd hXe hmax p profile hb hc
      profile.e profile.d profile.pair_c_ne.symm (profile.bundle_c.trans (Finset.pair_comm _ _)) hEx
  have hDead : DeadSource v X p profile.swapBC profile.swapBC.c := by
    intro w hw hactive
    change Relation.ReflTransGen (Envy v X) profile.b w at hw
    exact cfg.target_dead w hw
      (by simpa only [CoreActive, profile.allocatedCore_swapBC] using hactive)
  obtain ⟨hCA, hAC⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p profile.swapBC ha hc hDead
  change SourceEdge v X p profile.c profile.a at hCA
  change SourceEdge v X p profile.a profile.c at hAC
  obtain ⟨s, H, hs, hH, hgainS⟩ := hAC
  have hHcases : H = profile.d ∨ H = profile.e := by
    simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hH
  have hHd : H = profile.d := by
    rcases hHcases with h | h
    · exact h
    · subst H
      exact (not_lt_of_ge (hNoPE s hs) hgainS).elim
  subst H
  have hNoPX : ∀ t, Relation.ReflTransGen (Envy v X) profile.c t →
      value v t {p, profile.x} ≤ value v t (X t) := by
    intro t ht
    apply le_of_not_gt
    intro hgainT
    exact hnone (dead_region_three_cross_completion v hv hgeneric X hXd hXe hmax p profile ha hc
      cfg.target_dead s t hs ht hgainS hgainT hCross)
  obtain ⟨t, G, ht, hG, hgainT⟩ := hCA
  have hGcases : G = profile.x ∨ G = profile.alpha := by
    simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hG
  have hGα : G = profile.alpha := by
    rcases hGcases with h | h
    · subst G
      exact (not_lt_of_ge (hNoPX t ht) hgainT).elim
    · exact h
  subst G
  have hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t := by
    intro hAt
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨t, profile.alpha, hAt, by simp [profile.bundle_a], hgainT⟩
  have hαAllocated : profile.alpha ∈ profile.allocatedCore :=
    (profile.mem_allocatedCore_iff profile.alpha).mpr
      ⟨profile.a, by simp [ThreePairProfile.pairOwners], by simp [profile.bundle_a]⟩
  have hActive : CoreActive v X p profile t := ⟨profile.alpha, hαAllocated, hgainT⟩
  have hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t :=
    fun hBt => cfg.target_dead t hBt hActive
  have hqt := cfg.earliest t hActive
  have hneq : cfg.anchor.q ≠ t := by
    intro h
    apply hnotAt
    rw [← h]
    exact cfg.anchor.anchor_path.reachable
  have hbefore : cfg.anchor.q < t := by omega
  have hPD : value v t {p, profile.d} ≤ value v t (X t) := by
    apply le_of_not_gt
    intro hgainD
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
      ⟨t, profile.d, ht, by simp [profile.bundle_c], hgainD⟩
  have hPX := hNoPX t ht
  have hsumT : value v t {p, profile.alpha} = v t p + v t profile.alpha := by simp [value, hpα]
  have hsumX : value v t {p, profile.x} = v t p + v t profile.x := by simp [value, hpx]
  have hsumD : value v t {p, profile.d} = v t p + v t profile.d := by simp [value, hpD]
  have hαx : v t profile.x < v t profile.alpha := by rw [hsumT] at hgainT; rw [hsumX] at hPX; linarith
  have hαD : v t profile.d < v t profile.alpha := by rw [hsumT] at hgainT; rw [hsumD] at hPD; linarith
  exact ⟨{
    s := s
    reach_s := hs
    gain_s := hgainS
    t := t
    reach_t := ht
    not_a_t := hnotAt
    not_b_t := hnotBt
    gain_t := hgainT
    before_t := hbefore
    alpha_above_x := hαx
    alpha_above_d := hαD }⟩

end EFXExcessFour

#print axioms EFXExcessFour.source_dead_last_cross_guard
#print axioms EFXExcessFour.source_dead_third_pair_bound
#print axioms EFXExcessFour.source_dead_opposing_targets
