module

public import EFXExcessFour.PrivateAnchorMenus
public import EFXExcessFour.InitialGuardPriority
public import EFXExcessFour.SupportedCuts
public import EFXExcessFour.CutAncestors
public import EFXExcessFour.GuardCutBounds

/-!
# The no-second-nonsource-guard configuration

The hypotheses describe the actual normalized anchor, first private guard,
and absence of the two remaining nonsource deletion preferences. The old
and cut bounds below are derived from physical supported-pair transitions.
-/

@[expose] public section

namespace EFXExcessFour

def ThreePairProfile.guardComplement
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) : Finset Good :=
  {profile.alpha, profile.d, profile.e}

theorem ThreePairProfile.guard_complement_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.guardComplement.card = 3 ∧
      profile.guardComplement ⊆ profile.allocatedCore ∧
      profile.guardComplement ⊆ profile.core ∧
      ({p, profile.y} ∪ {profile.x, profile.beta} ∪ profile.guardComplement = profile.core) := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [guardComplement, hαD, hαE, profile.pair_c_ne]
  · intro g hg
    simp only [guardComplement, allocatedCore, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  · intro g hg
    simp only [guardComplement, core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  · ext g
    simp only [guardComplement, core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

structure NoSecondConfiguration
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  q : Fin n
  vertices : List (Fin n)
  anchor_path : SimpleDirectedPath (Envy v X) profile.a q vertices
  anchor_gain : value v q (X q) < value v q {p, profile.y}
  anchor_not_b : ¬ Relation.ReflTransGen (Envy v X) profile.b q
  anchor_before_b : q < profile.b
  earliest : ∀ w, CoreActive v X p profile w → q ≤ w
  source_priority : ∀ s, (∀ i, ¬ Envy v X i s) → q ≤ s
  target_favourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y
  j : Fin n
  guard_nonsource : ∃ i, Envy v X i j
  guard_not_a : ¬ Relation.ReflTransGen (Envy v X) profile.a j
  guard_not_b : ¬ Relation.ReflTransGen (Envy v X) profile.b j
  guard_gain : value v j (X j) < value v j {profile.x, profile.beta}
  target_nondead : ¬ DeadSource v X p profile profile.b
  no_second : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
    value v i {profile.alpha, profile.d} ≤ value v i (X i) ∧
    value v i {profile.alpha, profile.e} ≤ value v i (X i)

theorem no_second_initial_transition
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile)
    (H : Finset Good) (hH : H ⊆ profile.guardComplement) (hHcard : H.card = 2) :
    (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
      value v i H < priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
    (∀ i, Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.b i → value v i H ≤ value v i (X i)) := by
  have hxβ : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have hJc : ({profile.x, profile.beta} : Finset Good).card = 2 := by simp [hxβ]
  have hJcore : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hJpool : ({profile.x, profile.beta} : Finset Good) ⊆
      {profile.x, profile.alpha, profile.beta} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hjOutside := original_pool_preferrer_outside v hv X hXd hXe hmax p profile hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain {profile.x, profile.beta} hJpool hJc
    cfg.j cfg.guard_gain
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  exact supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b cfg.anchor_before_b
    cfg.target_favourite cfg.j cfg.guard_nonsource cfg.guard_not_a cfg.guard_not_b hjOutside
    {profile.x, profile.beta} H hJcore (hH.trans profile.guard_complement_geometry.2.2.1)
    hJc hHcard hQJ (hQT.mono_right hH) (hJT.mono_right hH) cfg.guard_gain

theorem no_second_complement_safety
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile) :
    (∀ i, i ≠ profile.c → ∀ g ∈ profile.guardComplement,
      value v i (profile.guardComplement.erase g) ≤ value v i (X i)) ∧
    (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i → ∀ g ∈ profile.guardComplement,
      value v i (profile.guardComplement.erase g) < priorityThreshold v X (profile.coreMaximum v) cfg.q i) := by
  have hcard := profile.guard_complement_geometry.1
  have htransition : ∀ g ∈ profile.guardComplement,
      (∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
        value v i (profile.guardComplement.erase g) < priorityThreshold v X (profile.coreMaximum v) cfg.q i) ∧
      (∀ i, Relation.ReflTransGen (Envy v X) profile.a i ∨
        Relation.ReflTransGen (Envy v X) profile.b i →
        value v i (profile.guardComplement.erase g) ≤ value v i (X i)) := by
    intro g hg
    apply no_second_initial_transition v hv X hXd hXe hmax hnone p profile ha hb hc cfg
      (profile.guardComplement.erase g) (Finset.erase_subset _ _)
    rw [Finset.card_erase_of_mem hg, hcard]
  refine ⟨?_, fun i hi g hg => (htransition g hg).1 i hi⟩
  intro i hic g hg
  by_cases hia : i = profile.a
  · subst i
    exact (htransition g hg).2 profile.a (Or.inl Relation.ReflTransGen.refl)
  by_cases hib : i = profile.b
  · subst i
    exact (htransition g hg).2 profile.b (Or.inr Relation.ReflTransGen.refl)
  have hαD : profile.alpha ≠ profile.d := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hαE : profile.alpha ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hC : value v i {profile.d, profile.e} ≤ value v i (X i) := by
    have hbnd : value v i (X profile.c) ≤ value v i (X i) := le_of_not_gt (hc i)
    simpa only [profile.bundle_c] using hbnd
  exact triple_deletion_bound_at_observer v i profile.alpha profile.d profile.e
    (value v i (X i)) hαD hαE profile.pair_c_ne
    (cfg.no_second i hia hib hic).1 (cfg.no_second i hia hib hic).2 hC g hg

theorem no_second_guard_reach_c
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : NoSecondConfiguration v X p profile) :
    Relation.ReflTransGen (Envy v X) profile.c cfg.j := by
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile cfg.j with h | h | h
  · exact (cfg.guard_not_a h).elim
  · exact (cfg.guard_not_b h).elim
  · exact h

theorem no_second_private_entry_cut_bound
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (he : Relation.ReflTransGen (Envy v X) entry cfg.j) :
    ∀ i, OriginalCutMember v X p profile cfg.q cfg.vertices i →
      v i rho < priorityThreshold v X (profile.coreMaximum v) cfg.q i := by
  have hxβ : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have hJc : ({profile.x, profile.beta} : Finset Good).card = 2 := by simp [hxβ]
  have hJpool : ({profile.x, profile.beta} : Finset Good) ⊆
      {profile.x, profile.alpha, profile.beta} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hjOutside := original_pool_preferrer_outside v hv X hXd hXe hmax p profile hb hc
    cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain {profile.x, profile.beta} hJpool hJc
    cfg.j cfg.guard_gain
  have heOutside := original_cut_ancestor_outside v hv X hXd hXe hmax p profile
    ha hb hc cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain entry cfg.j he hjOutside
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  exact outside_old_good_cut_bound v hv X hXd hXe hmax p profile hb hc cfg.q cfg.vertices
    cfg.anchor_path cfg.anchor_gain entry hea heb hec heOutside rho hentry

theorem no_second_active_target_row
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile) :
    ∃ w, Relation.ReflTransGen (Envy v X) profile.b w ∧ CoreActive v X p profile w ∧
      cfg.q < w ∧ (∀ g ∈ profile.allocatedCore, v w g < v w p) ∧
      OriginalCutMember v X p profile cfg.q cfg.vertices w ∧
      priorityThreshold v X (profile.coreMaximum v) cfg.q w = v w p ∧
      ∀ g ∈ profile.guardComplement, value v w (profile.guardComplement.erase g) < v w p := by
  have hex : ∃ w, Relation.ReflTransGen (Envy v X) profile.b w ∧ CoreActive v X p profile w := by
    by_contra hnot
    apply cfg.target_nondead
    intro w hw haW
    exact hnot ⟨w, hw, haW⟩
  obtain ⟨w, hw, haW⟩ := hex
  have hj := no_second_guard_reach_c v hv X hXd hXe hmax p profile cfg
  obtain ⟨hqw, hpool⟩ := active_target_region_pool_dominance v hv X hXd hXe hmax p profile
    ha hc cfg.q cfg.anchor_path.reachable cfg.anchor_gain cfg.earliest
    cfg.j hj cfg.guard_not_b cfg.guard_gain w hw haW
  have hwCut := target_region_subset_original_cut v hv X hXd hXe hmax p profile
    ha hb hc cfg.q cfg.vertices cfg.anchor_path cfg.anchor_gain cfg.anchor_not_b hw
  have hmaximum : profile.coreMaximum v w = v w p := by
    apply le_antisymm
    · apply (profile.coreMaximum_le_iff v w _).mpr
      intro g hg
      have hcases : g = p ∨ g ∈ profile.allocatedCore := by
        simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
          Finset.mem_insert, Finset.mem_singleton] using hg
      rcases hcases with hgp | hgK
      · subst g
        exact le_rfl
      · exact (hpool g hgK).le
    · exact profile.individual_le_coreMaximum v w p (by simp [ThreePairProfile.core])
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) cfg.q w = v w p := by
    simp [priorityThreshold, not_lt_of_ge hqw.le, hmaximum]
  refine ⟨w, hw, haW, hqw, hpool, hwCut, hthreshold, ?_⟩
  intro g hg
  have hbound := (no_second_complement_safety v hv X hXd hXe hmax hnone p profile
    ha hb hc cfg).2 w hwCut g hg
  simpa only [hthreshold] using hbound

end EFXExcessFour

#print axioms EFXExcessFour.no_second_initial_transition
#print axioms EFXExcessFour.no_second_complement_safety
