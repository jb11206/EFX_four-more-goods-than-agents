module

public import EFXExcessFour.BaseAlternatingCut
public import EFXExcessFour.ProfileSymmetry

/-!
# Changing the origin outside the same original cut

The two old paths to a shared anchor are allowed to overlap. All their
vertices are outside the original alternating cut. The new physical
assignment keeps every cut singleton and every original alternating route,
so the second family of strict pair bounds holds in that same cut.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def swapAC (profile : ThreePairProfile X p) : ThreePairProfile X p :=
  profile.swapAB.swapBC.swapAB

theorem swapAC_core (profile : ThreePairProfile X p) :
    profile.swapAC.core = profile.core := by
  ext g
  simp only [swapAC, swapAB, swapBC, core, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem swapAC_coreMaximum (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) : profile.swapAC.coreMaximum v = profile.coreMaximum v := by
  funext i
  apply le_antisymm
  · apply (profile.swapAC.coreMaximum_le_iff v i _).mpr
    intro g hg
    exact profile.individual_le_coreMaximum v i g (by simpa only [profile.swapAC_core] using hg)
  · apply (profile.coreMaximum_le_iff v i _).mpr
    intro g hg
    exact profile.swapAC.individual_le_coreMaximum v i g
      (by simpa only [profile.swapAC_core] using hg)

/-- Once the other five actual core goods are strictly below the maximum,
that maximum is attained by the free good or the active target good. -/
theorem coreMaximum_eq_pool_or_target (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (i : Fin n)
    (hx : v i profile.x < profile.coreMaximum v i)
    (halpha : v i profile.alpha < profile.coreMaximum v i)
    (hbeta : v i profile.beta < profile.coreMaximum v i)
    (hd : v i profile.d < profile.coreMaximum v i)
    (he : v i profile.e < profile.coreMaximum v i) :
    profile.coreMaximum v i = max (v i p) (v i profile.y) := by
  apply le_antisymm
  · by_contra hnot
    have hlarge : max (v i p) (v i profile.y) < profile.coreMaximum v i := lt_of_not_ge hnot
    have hp := (le_max_left (v i p) (v i profile.y)).trans_lt hlarge
    have hy := (le_max_right (v i p) (v i profile.y)).trans_lt hlarge
    have hself : profile.coreMaximum v i < profile.coreMaximum v i :=
      max_lt_iff.mpr ⟨hp, max_lt_iff.mpr ⟨hx, max_lt_iff.mpr ⟨halpha,
        max_lt_iff.mpr ⟨hy, max_lt_iff.mpr ⟨hbeta, max_lt_iff.mpr ⟨hd, he⟩⟩⟩⟩⟩⟩
    exact lt_irrefl _ hself
  · exact max_le_iff.mpr
      ⟨profile.individual_le_coreMaximum v i p (by simp [core]),
       profile.individual_le_coreMaximum v i profile.y (by simp [core])⟩

end ThreePairProfile

/-- The c-origin assignment is an actual anchored matching on the original
cut. Its old-goods assignment is identical on that cut; its free pool is
exactly C plus the unused target good. -/
theorem shared_original_cut_switch {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c q right)
    (hactive : value v q (X q) < value v q {p, profile.y}) :
    let floor := priorityThreshold v X (profile.coreMaximum v) q
    let rows := originalCutRows q profile.c
    let M := originalCutAllocation X profile.b q left {p, profile.y}
    let U := alternatingCut v floor rows profile.b M
    let M' := originalCutAllocation X profile.b q right {p, profile.y}
    AnchoredThresholdMatching v X (profile.coreMaximum v) q U profile.b M' ∧
      (∀ i, i ∈ U → M' i = M i) ∧
      (∀ i, i ∈ U → InAlternatingCut v floor U profile.b M' i) ∧
      (∀ g, Free M' g ↔ g ∈ ({profile.d, profile.e, profile.beta} : Finset Good)) := by
  classical
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  let rows := originalCutRows q profile.c
  let M := originalCutAllocation X profile.b q left {p, profile.y}
  let U := alternatingCut v floor rows profile.b M
  let M' := originalCutAllocation X profile.b q right {p, profile.y}
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q left pa hactive
  have hnew := original_cut_matching v hv X hXd hXe hmax p profile.swapAC hb ha q right pc hactive
  rw [profile.swapAC_coreMaximum v] at hnew
  have hU : ∀ i, i ∈ U ↔ OriginalCutMember v X p profile q left i :=
    mem_alternatingCut v floor rows profile.b M
  have hqoutside : ¬ OriginalCutMember v X p profile q left q := by
    intro hq
    have hrow := alternating_cut_mem_rows v floor rows profile.b M hM.matching hq
    exact ((mem_originalCutRows q profile.c q).mp hrow).1 rfl
  have haoutside : ¬ OriginalCutMember v X p profile q left profile.a :=
    original_cut_path_outside v hv X hXd hXe hmax p profile hb hc q left pa hactive
      profile.a pa.start_mem
  have hsubset : U ⊆ originalCutRows q profile.a := by
    intro i hi
    have hiU := (hU i).mp hi
    apply (mem_originalCutRows q profile.a i).mpr
    exact ⟨fun heq => hqoutside (heq ▸ hiU), fun heq => haoutside (heq ▸ hiU)⟩
  have hroot : profile.b ∈ U :=
    (hU profile.b).mpr (alternating_cut_contains_vacancy v floor rows profile.b M)
  have hrestricted : AnchoredThresholdMatching v X (profile.coreMaximum v) q U profile.b M' :=
    AnchoredThresholdMatching.restrict_rows v X (profile.coreMaximum v) q
      (originalCutRows q profile.a) U profile.b M' hnew hsubset hroot
  have hbq : profile.b ≠ q :=
    ((mem_originalCutRows q profile.c profile.b).mp hM.matching.vacant_mem).1
  have hsame : ∀ i, i ∈ U → M' i = M i := by
    intro i hi
    have hiU := (hU i).mp hi
    change originalCutAllocation X profile.b q right {p, profile.y} i =
      originalCutAllocation X profile.b q left {p, profile.y} i
    by_cases hib : i = profile.b
    · subst i
      rw [originalCutAllocation_vacancy X profile.b q right _ hbq,
        originalCutAllocation_vacancy X profile.b q left _ hbq]
    · have hiq : i ≠ q := fun heq => hqoutside (heq ▸ hiU)
      have hright : i ∉ right := by
        intro hmem
        obtain ⟨suffix, hsuffix⟩ := pc.suffix i hmem
        exact original_cut_ancestor_outside v hv X hXd hXe hmax p profile ha hb hc
          q left pa hactive i q hsuffix.reachable hqoutside hiU
      have hold := original_cut_self_matching v hv X hXd hXe hmax p profile hb hc
        q left pa hactive i hiU hib
      rw [originalCutAllocation_other X profile.b q right _ i hiq hib,
        List.formPerm_apply_of_notMem hright]
      exact hold.symm
  refine ⟨hrestricted, hsame, ?_, ?_⟩
  · intro i hi
    exact original_cut_routes_preserved v floor rows profile.b M M' hsame ((hU i).mp hi)
  · intro g
    exact original_cut_free_iff v X hXd p profile.swapAC hb q right pc g

/-- The second three-good pool is bounded at the same original thresholds,
without rebuilding the original alternating cut. -/
theorem shared_cut_second_pool_bounds {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c q right)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) :
    (∀ g ∈ ({profile.d, profile.e, profile.beta} : Finset Good),
      v i g < priorityThreshold v X (profile.coreMaximum v) q i) ∧
    (∀ g ∈ ({profile.d, profile.e, profile.beta} : Finset Good),
      ∀ h ∈ ({profile.d, profile.e, profile.beta} : Finset Good),
      value v i {g, h} < priorityThreshold v X (profile.coreMaximum v) q i) := by
  classical
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  let M := originalCutAllocation X profile.b q left {p, profile.y}
  let U := alternatingCut v floor (originalCutRows q profile.c) profile.b M
  let M' := originalCutAllocation X profile.b q right {p, profile.y}
  obtain ⟨hnew, _hsame, hroute, hfree⟩ :=
    shared_original_cut_switch v hv X hXd hXe hmax p profile ha hb hc q left right pa pc hactive
  have hiU : i ∈ U := (mem_alternatingCut v floor _ profile.b M i).mpr hi
  have hnonneg := profile.coreMaximum_nonnegative v (positive_nonnegative v hv)
  have hsub : ({profile.d, profile.e, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> simp [ThreePairProfile.core]
  constructor
  · intro g hg
    exact anchored_cut_free_good_strict v X hmax (profile.coreMaximum v) hnonneg
      q U profile.b M' hnew i (hroute i hiU) g ((hfree g).mpr hg)
  · intro g hg h hh
    exact anchored_cut_free_pair_strict v X hmax (profile.coreMaximum v) hnonneg
      q U profile.b M' hnew i (hroute i hiU) g h ((hfree g).mpr hg) ((hfree h).mpr hh)
      (fun j => profile.individual_le_coreMaximum v j g (hsub hg))
      (fun j => profile.individual_le_coreMaximum v j h (hsub hh))

/-- The original threshold at every later row of the fixed shared cut is
the maximum of the pool good and the active target, with no new graph. -/
theorem shared_cut_later_threshold {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c q right)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) (hqi : q < i) :
    priorityThreshold v X (profile.coreMaximum v) q i = profile.coreMaximum v i ∧
      profile.coreMaximum v i = max (v i p) (v i profile.y) := by
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) q i = profile.coreMaximum v i := by
    simp [priorityThreshold, not_lt_of_ge hqi.le]
  have hbase := (original_cut_pool_bounds v hv X hXd hXe hmax p profile hb hc
    q left pa hactive i hi).1
  have hsecond := (shared_cut_second_pool_bounds v hv X hXd hXe hmax p profile ha hb hc
    q left right pa pc hactive i hi).1
  refine ⟨hthreshold, profile.coreMaximum_eq_pool_or_target v i ?_ ?_ ?_ ?_ ?_⟩
  · simpa only [hthreshold] using hbase profile.x (by simp)
  · simpa only [hthreshold] using hbase profile.alpha (by simp)
  · simpa only [hthreshold] using hbase profile.beta (by simp)
  · simpa only [hthreshold] using hsecond profile.d (by simp)
  · simpa only [hthreshold] using hsecond profile.e (by simp)

end EFXExcessFour

#print axioms EFXExcessFour.shared_original_cut_switch
#print axioms EFXExcessFour.shared_cut_second_pool_bounds
#print axioms EFXExcessFour.shared_cut_later_threshold
