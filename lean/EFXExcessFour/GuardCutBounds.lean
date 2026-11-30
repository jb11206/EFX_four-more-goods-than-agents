module

public import EFXExcessFour.GuardCuts
public import EFXExcessFour.SharedOriginCut

/-! # The concrete complementary cut bounds from a genuine old guard -/

@[expose] public section

namespace EFXExcessFour

theorem ThreePairProfile.anchor_guard_complement_disjoint
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint ({p, profile.y} : Finset Good) {profile.x, profile.beta} ∧
      Disjoint ({p, profile.y} : Finset Good) {profile.alpha, profile.d, profile.e} ∧
      Disjoint ({profile.x, profile.beta} : Finset Good) {profile.alpha, profile.d, profile.e} := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  aesop

/-- The old guard and ancestry exclusion produce the complementary strict
pair bounds, with all original matching data retained. -/
theorem disjoint_guard_complementary_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q j : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c j right)
    (hancestry : (¬ Relation.ReflTransGen (Envy v X) profile.c q) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.a j))
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (H : Finset Good) (hH : H ⊆ {profile.alpha, profile.d, profile.e}) (hcard : H.card = 2)
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) :
    value v i H < priorityThreshold v X (profile.coreMaximum v) q i := by
  have hdisjoint : ∀ z, z ∈ left → z ∈ right → False := by
    rcases hancestry with hnot | hnot
    · intro z hzL hzR
      exact simple_paths_disjoint_of_unreachable pc pa hnot z hzR hzL
    · exact simple_paths_disjoint_of_unreachable pa pc hnot
  have hJcore : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hcomplement : ({profile.alpha, profile.d, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> simp [ThreePairProfile.core]
  obtain ⟨hQJ, hQrest, hJrest⟩ := profile.anchor_guard_complement_disjoint
  have hJsafe := profile.pair_safe_at_coreMaximum v (positive_nonnegative v hv)
    profile.x profile.beta (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hHsafe := profile.two_good_subset_safe_coreMaximum v (positive_nonnegative v hv)
    H (hH.trans hcomplement) hcard
  have hJfloor := (priorityThreshold_le_old v X (profile.coreMaximum v) q
    (profile.coreMaximum_le_old v hv hXd hXe hmax) j).trans hguard.le
  exact disjoint_guard_cut_packing v hv X hXd hXe hmax p profile ha hb hc q j left right
    pa pc hdisjoint hactive hguard {profile.x, profile.beta} H hJcore (hH.trans hcomplement)
    hQJ (hQrest.mono_right hH) (hJrest.mono_right hH) hJsafe hHsafe hJfloor i hi

/-- The actual later threshold has only the pool good and active target
as possible maximizing core individuals, in the disjoint-guard case. -/
theorem disjoint_guard_later_threshold
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q j : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c j right)
    (hancestry : (¬ Relation.ReflTransGen (Envy v X) profile.c q) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.a j))
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) (hqi : q < i) :
    priorityThreshold v X (profile.coreMaximum v) q i = profile.coreMaximum v i ∧
      profile.coreMaximum v i = max (v i p) (v i profile.y) := by
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) q i = profile.coreMaximum v i := by
    simp [priorityThreshold, not_lt_of_ge hqi.le]
  have hbase := (original_cut_pool_bounds v hv X hXd hXe hmax p profile hb hc
    q left pa hactive i hi).1
  have hCbound := disjoint_guard_complementary_pair_bound v hv X hXd hXe hmax p profile
    ha hb hc q j left right pa pc hancestry hactive hguard {profile.d, profile.e}
    (by intro g hg; exact Finset.mem_insert_of_mem hg)
    (by simp [profile.pair_c_ne]) i hi
  have hD : v i profile.d ≤ value v i {profile.d, profile.e} := by
    simpa only [value_singleton] using
      value_mono v (positive_nonnegative v hv) i (show ({profile.d} : Finset Good) ⊆ {profile.d, profile.e} by simp)
  have hE : v i profile.e ≤ value v i {profile.d, profile.e} := by
    simpa only [value_singleton] using
      value_mono v (positive_nonnegative v hv) i (show ({profile.e} : Finset Good) ⊆ {profile.d, profile.e} by simp)
  refine ⟨hthreshold, profile.coreMaximum_eq_pool_or_target v i ?_ ?_ ?_ ?_ ?_⟩
  · simpa only [hthreshold] using hbase profile.x (by simp)
  · simpa only [hthreshold] using hbase profile.alpha (by simp)
  · simpa only [hthreshold] using hbase profile.beta (by simp)
  · simpa only [hthreshold] using hD.trans_lt hCbound
  · simpa only [hthreshold] using hE.trans_lt hCbound

end EFXExcessFour

#print axioms EFXExcessFour.disjoint_guard_complementary_pair_bound
#print axioms EFXExcessFour.disjoint_guard_later_threshold
