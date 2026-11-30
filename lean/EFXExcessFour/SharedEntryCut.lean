module

public import EFXExcessFour.SharedSourceTests
public import EFXExcessFour.GuardCutBounds

/-!
# The fixed alternating cut of the shared-entry setting

Membership of r's original owner is forced by the proved source-b test.
The cut is always the original anchored matching, including the original
matching owner of any good moved on the anchor path.
-/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

def InCut (data : SharedEntryData v X p profile) (i : Fin n) : Prop :=
  OriginalCutMember v X p profile data.q data.anchorVertices i

def threshold (data : SharedEntryData v X p profile) (i : Fin n) : ℝ :=
  priorityThreshold v X (profile.coreMaximum v) data.q i

theorem r_in_cut [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    data.InCut data.entryR := by
  by_contra houtside
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
  have hbound := outside_old_good_cut_bound v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    data.entryR hra hrb hrc houtside data.r data.r_singleton profile.b Relation.ReflTransGen.refl
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) data.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge data.q_before_b.le]
  have hmaxB := (profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b
  rw [hthreshold] at hbound
  have hgreater := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  exact (not_lt_of_ge hgreater.le) (hbound.trans_le hmaxB)

theorem r_descendant_in_cut [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) data.entryR i) : data.InCut i := by
  by_contra houtside
  have hentryOutside := original_cut_ancestor_outside v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    data.entryR i hi houtside
  exact hentryOutside (data.r_in_cut hv hXd hXe hmax hnone)

theorem s_in_cut [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    data.InCut data.s :=
  data.r_descendant_in_cut hv hXd hXe hmax hnone data.s data.rPath.reachable

theorem q_lt_s [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    data.q < data.s := by
  have hsActive : CoreActive v X p profile data.s :=
    ⟨profile.d, by simp [ThreePairProfile.allocatedCore], data.gain_s⟩
  apply lt_of_le_of_ne (data.earliest_q data.s hsActive)
  intro hqs
  have hs := data.s_in_cut hv hXd hXe hmax hnone
  have hq := original_cut_path_outside v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    data.q data.anchorPath.finish_mem
  have hsQ : data.InCut data.q :=
    Eq.mp (congrArg (fun i : Fin n => data.InCut i) hqs.symm) hs
  exact hq hsQ

theorem r_path_inside [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : i ∈ data.rVertices) : data.InCut i :=
  data.r_descendant_in_cut hv hXd hXe hmax hnone i (data.rPath.reaches_mem i hi)

theorem h_path_outside (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) (hi : i ∈ data.hVertices) : ¬ data.InCut i := by
  have hxBeta := goods_ne_of_distinct_bundles X hXd profile.ab
    (show profile.x ∈ X profile.a by simp [profile.bundle_a])
    (show profile.beta ∈ X profile.b by simp [profile.bundle_b])
  have hjOutside := original_pool_preferrer_outside v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    {profile.x, profile.beta} (by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      tauto) (by simp [hxBeta]) data.j data.gain_j
  obtain ⟨suffix, psuffix⟩ := data.hPath.suffix i hi
  exact original_cut_ancestor_outside v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    i data.j psuffix.reachable hjOutside

theorem h_below_cut (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) (hi : data.InCut i) : v i data.h < data.threshold i :=
  original_guard_ancestor_cut_bound v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    data.j data.gain_j data.entryH data.h data.h_singleton data.hPath.reachable i hi

theorem c_reaches_guard (data : SharedEntryData v X p profile) :
    Relation.ReflTransGen (Envy v X) profile.c data.j := by
  have hedge : Envy v X profile.c data.entryH := by
    change value v profile.c (X profile.c) < value v profile.c (X data.entryH)
    simpa only [data.h_singleton, value_singleton] using data.gain_h_c
  exact Relation.ReflTransGen.head hedge data.hPath.reachable

theorem c_pair_cut_bound [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) (hi : data.InCut i) : value v i (X profile.c) < data.threshold i := by
  by_cases hCq : Relation.ReflTransGen (Envy v X) profile.c data.q
  · obtain ⟨cVertices, pc⟩ := exists_simple_directed_path (Envy v X) hCq
    have hbound := (shared_cut_second_pool_bounds v hv X hXd hXe hmax p profile
      data.source_a data.source_b data.source_c data.q data.anchorVertices cVertices
      data.anchorPath pc data.gain_q i hi).2 profile.d (by simp) profile.e (by simp)
    simpa only [profile.bundle_c, threshold] using hbound
  · obtain ⟨cVertices, pc⟩ := exists_simple_directed_path (Envy v X) data.c_reaches_guard
    have hbound := disjoint_guard_complementary_pair_bound v hv X hXd hXe hmax p profile
      data.source_a data.source_b data.source_c data.q data.j data.anchorVertices cVertices
      data.anchorPath pc (Or.inl hCq) data.gain_q data.gain_j {profile.d, profile.e}
      (by intro g hg; exact Finset.mem_insert_of_mem hg)
      (by simp [profile.pair_c_ne]) i hi
    simpa only [profile.bundle_c, threshold] using hbound

theorem later_threshold [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) (hi : data.InCut i) (hqi : data.q < i) :
    data.threshold i = profile.coreMaximum v i ∧
      profile.coreMaximum v i = max (v i p) (v i profile.y) := by
  by_cases hCq : Relation.ReflTransGen (Envy v X) profile.c data.q
  · obtain ⟨cVertices, pc⟩ := exists_simple_directed_path (Envy v X) hCq
    exact shared_cut_later_threshold v hv X hXd hXe hmax p profile
      data.source_a data.source_b data.source_c data.q data.anchorVertices cVertices
      data.anchorPath pc data.gain_q i hi hqi
  · obtain ⟨cVertices, pc⟩ := exists_simple_directed_path (Envy v X) data.c_reaches_guard
    exact disjoint_guard_later_threshold v hv X hXd hXe hmax p profile
      data.source_a data.source_b data.source_c data.q data.j data.anchorVertices cVertices
      data.anchorPath pc (Or.inl hCq) data.gain_q data.gain_j i hi hqi

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.r_in_cut
#print axioms EFXExcessFour.SharedEntryData.h_path_outside
#print axioms EFXExcessFour.SharedEntryData.later_threshold
