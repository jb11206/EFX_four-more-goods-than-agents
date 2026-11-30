module

public import EFXExcessFour.SourceGuardDead
public import EFXExcessFour.PriorityPaths

/-!
# Original-cut facts for a source guard with dead target

Later b-region cross guards have y as their actual core favourite. A
full old-path exchange then places each such guard no later than b.
-/

@[expose] public section

namespace EFXExcessFour

structure SourceDeadConfiguration
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  anchor : SourceGuardConfiguration v X p profile
  target_dead : DeadSource v X p profile profile.b
  anchor_before_c : anchor.q < profile.c
  anchor_allocated_favourite : ∀ g ∈ profile.allocatedCore, v anchor.q g ≤ v anchor.q profile.y
  earliest : ∀ w, CoreActive v X p profile w → anchor.q ≤ w

/-- An endpoint covering the full old deletion floor through the start's
actual bundle cannot lie after that start in the priority order. -/
theorem old_path_core_covered_endpoint_le
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (s i : Fin n) (hreach : Relation.ReflTransGen (Envy v X) s i)
    (hcover : profile.coreMaximum v i ≤ value v i (X s)) : i ≤ s := by
  by_contra hbad
  have hsi : s < i := lt_of_not_ge hbad
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hreach
  apply one_path_priority_contradiction v hv X hXd hXe hmax p profile.free path
    s path.start_mem hsi (X s) Finset.subset_union_left
    (fun k g hg => hXe k s g hg)
  intro k _ g hg
  exact (profile.old_targets_safe_coreMaximum v hv k i g hg).trans hcover

theorem source_guard_initial_value_comparisons
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good)
    (X : Allocation (Fin n) Good) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a) (hb : ∀ i, ¬ Envy v X i profile.b)
    (hguard : value v profile.c (X profile.c) < value v profile.c {profile.x, profile.beta}) :
    v profile.c profile.y < v profile.c profile.x ∧
      v profile.c profile.alpha < v profile.c profile.beta := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hA : value v profile.c {profile.x, profile.alpha} ≤ value v profile.c (X profile.c) := by
    rw [← profile.bundle_a]
    exact le_of_not_gt (ha profile.c)
  have hB : value v profile.c {profile.y, profile.beta} ≤ value v profile.c (X profile.c) := by
    rw [← profile.bundle_b]
    exact le_of_not_gt (hb profile.c)
  rw [show value v profile.c {profile.x, profile.beta} =
    v profile.c profile.x + v profile.c profile.beta by simp [value, hxβ]] at hguard
  rw [show value v profile.c {profile.x, profile.alpha} =
    v profile.c profile.x + v profile.c profile.alpha by simp [value, profile.pair_a_ne]] at hA
  rw [show value v profile.c {profile.y, profile.beta} =
    v profile.c profile.y + v profile.c profile.beta by simp [value, profile.pair_b_ne]] at hB
  constructor <;> linarith

/-- A later target-region preferrer of x+H cannot attain its core maximum
at p, because that would be an actual forbidden active b descendant. -/
theorem source_dead_late_cross_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile)
    (H : Good) (hH : H ∈ X profile.c)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (hqi : cfg.anchor.q < i)
    (hpreferred : value v i (X i) < value v i {profile.x, H}) :
    (∀ g ∈ profile.core, v i g ≤ v i profile.y) ∧
      value v i (X i) < value v i {profile.y, H} ∧ i ≤ profile.b := by
  have hnonneg := positive_nonnegative v hv
  have hiU := target_region_subset_original_cut v hv X hXd hXe hmax p profile ha hb hc
    cfg.anchor.q cfg.anchor.vertices cfg.anchor.anchor_path cfg.anchor.anchor_gain
    cfg.anchor.anchor_not_b hi
  obtain ⟨_hthreshold, hmaximum⟩ := source_guard_later_threshold v hv X hXd hXe hmax p profile
    ha hb hc cfg.anchor i hiU hqi
  have hxH : profile.x ≠ H := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) hH
  have hyH : profile.y ≠ H := goods_ne_of_distinct_bundles X hXd profile.bc
    (by simp [profile.bundle_b]) hH
  have hpH : p ≠ H := by
    intro heq
    exact profile.free profile.c
      ((congrArg (fun g : Good => g ∈ X profile.c) heq).mpr hH)
  have hHallocated : H ∈ profile.allocatedCore :=
    (profile.mem_allocatedCore_iff H).mpr
      ⟨profile.c, by simp [ThreePairProfile.pairOwners], hH⟩
  have hsumX : value v i {profile.x, H} = v i profile.x + v i H := by simp [value, hxH]
  have hsumP : value v i {p, H} = v i p + v i H := by simp [value, hpH]
  have hsumY : value v i {profile.y, H} = v i profile.y + v i H := by simp [value, hyH]
  have hpy : v i p < v i profile.y := by
    by_contra hbad
    have hyp := le_of_not_gt hbad
    have hxP := profile.individual_le_coreMaximum v i profile.x (by simp [ThreePairProfile.core])
    rw [hmaximum, max_eq_left hyp] at hxP
    have hactive : value v i (X i) < value v i {p, H} := by
      rw [hsumX] at hpreferred
      rw [hsumP]
      linarith
    exact cfg.target_dead i hi ⟨H, hHallocated, hactive⟩
  have hcoreY : profile.coreMaximum v i = v i profile.y := by
    rw [hmaximum, max_eq_right hpy.le]
  have hfavorite : ∀ g ∈ profile.core, v i g ≤ v i profile.y := by
    intro g hg
    rw [← hcoreY]
    exact profile.individual_le_coreMaximum v i g hg
  have hpreferY : value v i (X i) < value v i {profile.y, H} := by
    have hxy := hfavorite profile.x (by simp [ThreePairProfile.core])
    rw [hsumX] at hpreferred
    rw [hsumY]
    linarith
  have hcoverB : profile.coreMaximum v i ≤ value v i (X profile.b) := by
    rw [hcoreY, profile.bundle_b]
    exact individual_le_pair_left v hnonneg i profile.y profile.beta
  exact ⟨hfavorite, hpreferY,
    old_path_core_covered_endpoint_le v hnonneg X hXd hXe hmax p profile profile.b i hi hcoverB⟩

end EFXExcessFour

#print axioms EFXExcessFour.old_path_core_covered_endpoint_le
#print axioms EFXExcessFour.source_guard_initial_value_comparisons
#print axioms EFXExcessFour.source_dead_late_cross_guard
