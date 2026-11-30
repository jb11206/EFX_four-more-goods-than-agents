module

public import EFXExcessFour.SourceDeadTargets

/-! # The four actual source-a favourites and late cross-guard menus -/

@[expose] public section

namespace EFXExcessFour

theorem source_dead_origin_cross_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (targets : SourceDeadOpposingTargets v X p profile q)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (H : Good) (hH : H ∈ X profile.c) :
    value v i {profile.x, H} ≤ value v i (X i) := by
  have hnotCs : ¬ Relation.ReflTransGen (Envy v X) profile.c targets.s := by
    intro hCs
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
      ⟨targets.s, profile.d, hCs, by simp [profile.bundle_c], targets.gain_s⟩
  let named := profile.swapWithinA.swapBC
  let pre : OpposingPoolPairs v X p named := {
    xi := targets.t, zeta := targets.s,
    source_a := ha, source_b := hc,
    reach_b_xi := targets.reach_t, reach_a_zeta := targets.reach_s,
    not_a_xi := targets.not_a_t, not_b_zeta := hnotCs,
    gain_q := targets.gain_t, gain_p := targets.gain_s }
  exact opposing_pool_alpha_region_bound v hv X hXd hXe hmax p named pre i hi H hH

theorem source_dead_origin_favourite_four
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (targets : SourceDeadOpposingTargets v X p profile q) :
    ∃ f ∈ ({profile.x, profile.alpha, profile.y, profile.beta} : Finset Good),
      ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f := by
  classical
  have hxD : profile.x ≠ profile.d := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hxE : profile.x ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hD := source_dead_origin_cross_bound v hv X hXd hXe hmax p profile ha hc q targets
    profile.a Relation.ReflTransGen.refl profile.d (by simp [profile.bundle_c])
  have hE := source_dead_origin_cross_bound v hv X hXd hXe hmax p profile ha hc q targets
    profile.a Relation.ReflTransGen.refl profile.e (by simp [profile.bundle_c])
  have hDa : v profile.a profile.d ≤ v profile.a profile.alpha := by
    simpa [profile.bundle_a, value, hxD, profile.pair_a_ne] using hD
  have hEa : v profile.a profile.e ≤ v profile.a profile.alpha := by
    simpa [profile.bundle_a, value, hxE, profile.pair_a_ne] using hE
  have hpα := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
    profile.a profile.x profile.alpha profile.pair_a_ne profile.bundle_a
  obtain ⟨f, hf, hmaxf⟩ := Finset.exists_max_image
    ({profile.x, profile.alpha, profile.y, profile.beta} : Finset Good) (v profile.a)
    ⟨profile.x, by simp⟩
  refine ⟨f, hf, ?_⟩
  intro g hg
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpα.trans (hmaxf profile.alpha (by simp))
  · exact hmaxf profile.x (by simp)
  · exact hmaxf profile.alpha (by simp)
  · exact hmaxf profile.y (by simp)
  · exact hmaxf profile.beta (by simp)
  · exact hDa.trans (hmaxf profile.alpha (by simp))
  · exact hEa.trans (hmaxf profile.alpha (by simp))

/-- The a-source receives a genuine favourite singleton. Both full other
paths improve, and an endpoint before a protects the sole possible loss. -/
theorem two_improving_paths_favourite_source_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (i t : Fin n)
    (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hia : i < profile.a)
    (f : Good) (hf : f ∈ profile.core)
    (hfavourite : ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f)
    (B C : Finset Good)
    (hfB : f ∉ B) (hfC : f ∉ C) (hBC : Disjoint B C)
    (hBK : B ⊆ profile.core) (hCK : C ⊆ profile.core)
    (hBc : B.card ≤ 2) (hCc : C.card ≤ 2)
    (hgainB : value v i (X i) < value v i B)
    (hgainC : value v t (X t) < value v t C) : False := by
  have hnonneg := positive_nonnegative v hv
  have hnotBA : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.a :=
    fun h => profile.ab.symm (source_reachable_eq profile.a ha h)
  have hAK : ({f} : Finset Good) ⊆ profile.core := Finset.singleton_subset_iff.mpr hf
  have hAc : ({f} : Finset Good).card ≤ 2 := by simp
  have hAsafe := profile.core_small_safe v hv hXd hXe hmax {f} hAc hAK
  have hBsafe := profile.core_small_safe v hv hXd hXe hmax B hBc hBK
  have hCsafe := profile.core_small_safe v hv hXd hXe hmax C hCc hCK
  exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
    profile.a i t Relation.ReflTransGen.refl hi ht (Or.inl hnotBA) (Or.inr hnotAt) (Or.inr hnotBt)
    {f} B C (Finset.disjoint_singleton_left.mpr hfB) (Finset.disjoint_singleton_left.mpr hfC) hBC
    hAK hBK hCK hAc hBc hCc
    (accepts_three_of_core_coverage v hnonneg profile.a profile.core {f} _ _ _
      (fun g hg => by simpa only [value_singleton] using hfavourite g hg)
      hAc hBc hCc hAK hBK hCK)
    (accepts_three_of_old_floor v _ _ _ _ _ hAsafe hBsafe hCsafe i hgainB.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hAsafe hBsafe hCsafe t hgainC.le)
    i (fun h => (lt_asymm hia h).elim) (fun _ => hgainB.le) (fun _ => hgainC.le)
    (Or.inr (Or.inl ⟨rfl, hgainB⟩))

set_option maxHeartbeats 1200000 in
theorem source_dead_late_guard_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile) (hba : profile.b < profile.a)
    (targets : SourceDeadOpposingTargets v X p profile cfg.anchor.q)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (hqi : cfg.anchor.q < i)
    (hgainI : value v i (X i) < value v i {profile.x, profile.d}) : False := by
  classical
  obtain ⟨_, hgainY, hib⟩ := source_dead_late_cross_guard v hv X hXd hXe hmax p profile ha hb hc
    cfg profile.d (by simp [profile.bundle_c]) i hi hqi hgainI
  have hia := hib.trans_lt hba
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hpα : p ≠ profile.alpha := by tauto
  have hxD : profile.x ≠ profile.d := by tauto
  have hyD : profile.y ≠ profile.d := by tauto
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hXDcore : ({profile.x, profile.d} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hYDcore : ({profile.y, profile.d} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hPαcore : ({p, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hJcore : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hXDPα : Disjoint ({profile.x, profile.d} : Finset Good) {p, profile.alpha} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  have hYDPα : Disjoint ({profile.y, profile.d} : Finset Good) {p, profile.alpha} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  have hYDJ : Disjoint ({profile.y, profile.d} : Finset Good) {profile.x, profile.beta} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  obtain ⟨f, hf, hfavorite⟩ := source_dead_origin_favourite_four v hv X hXd hXe hmax p profile
    ha hc cfg.anchor.q targets
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact two_improving_paths_favourite_source_contradiction v hv X hXd hXe hmax p profile ha
      i targets.t hi targets.reach_t targets.not_a_t targets.not_b_t hia profile.x
      (by simp [ThreePairProfile.core]) hfavorite {profile.y, profile.d} {p, profile.alpha}
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      hYDPα hYDcore hPαcore (by simp [hyD]) (by simp [hpα]) hgainY targets.gain_t
  · have hnotAC : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.c :=
      fun h => profile.ac (source_reachable_eq profile.c hc h)
    have hnotBC : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.c :=
      fun h => profile.bc (source_reachable_eq profile.c hc h)
    exact two_improving_paths_favourite_source_contradiction v hv X hXd hXe hmax p profile ha
      i profile.c hi Relation.ReflTransGen.refl hnotAC hnotBC hia profile.alpha
      (by simp [ThreePairProfile.core]) hfavorite {profile.y, profile.d} {profile.x, profile.beta}
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      hYDJ hYDcore hJcore (by simp [hyD]) (by simp [hxβ]) hgainY cfg.anchor.source_guard_gain
  · exact two_improving_paths_favourite_source_contradiction v hv X hXd hXe hmax p profile ha
      i targets.t hi targets.reach_t targets.not_a_t targets.not_b_t hia profile.y
      (by simp [ThreePairProfile.core]) hfavorite {profile.x, profile.d} {p, profile.alpha}
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      hXDPα hXDcore hPαcore (by simp [hxD]) (by simp [hpα]) hgainI targets.gain_t
  · exact two_improving_paths_favourite_source_contradiction v hv X hXd hXe hmax p profile ha
      i targets.t hi targets.reach_t targets.not_a_t targets.not_b_t hia profile.beta
      (by simp [ThreePairProfile.core]) hfavorite {profile.x, profile.d} {p, profile.alpha}
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto)
      hXDPα hXDcore hPαcore (by simp [hxD]) (by simp [hpα]) hgainI targets.gain_t

end EFXExcessFour

#print axioms EFXExcessFour.source_dead_origin_favourite_four
#print axioms EFXExcessFour.two_improving_paths_favourite_source_contradiction
#print axioms EFXExcessFour.source_dead_late_guard_impossible
