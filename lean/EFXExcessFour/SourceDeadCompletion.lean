module

public import EFXExcessFour.SourceDeadEarly

/-!
# Complete closure of an initial source-c guard with dead target

All cross bounds, the actual third-source favourite, the original guard,
and both opposing targets are derived. The only configuration inputs are
the original source guard and the normalized earliest-anchor properties.
-/

@[expose] public section

namespace EFXExcessFour

def SourceDeadConfiguration.swapWithinC
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (cfg : SourceDeadConfiguration v X p profile) :
    SourceDeadConfiguration v X p profile.swapWithinC where
  anchor := {
    q := cfg.anchor.q
    vertices := cfg.anchor.vertices
    anchor_path := cfg.anchor.anchor_path
    anchor_gain := cfg.anchor.anchor_gain
    anchor_not_b := cfg.anchor.anchor_not_b
    anchor_before_b := cfg.anchor.anchor_before_b
    target_favourite := by
      intro g hg
      rw [profile.core_swapWithinC_eq] at hg
      exact cfg.anchor.target_favourite g hg
    source_guard_gain := cfg.anchor.source_guard_gain }
  target_dead := by
    intro w hw hactive
    change Relation.ReflTransGen (Envy v X) profile.b w at hw
    exact cfg.target_dead w hw
      (by simpa only [CoreActive, profile.allocatedCore_swapWithinC] using hactive)
  anchor_before_c := cfg.anchor_before_c
  anchor_allocated_favourite := by
    intro g hg
    rw [profile.allocatedCore_swapWithinC] at hg
    exact cfg.anchor_allocated_favourite g hg
  earliest := by
    intro w hw
    apply cfg.earliest w
    simpa only [CoreActive, profile.allocatedCore_swapWithinC] using hw

theorem source_dead_oriented_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile)
    (hba : profile.b < profile.a) (hbc : profile.b < profile.c)
    (hfavourite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d) : False := by
  obtain ⟨hCross, i, hi, hgainI⟩ := source_dead_last_cross_guard v hv hgeneric X hXd hXe hmax
    hnone p profile ha hb hc cfg hbc hfavourite
  obtain ⟨targets⟩ := source_dead_opposing_targets v hv hgeneric X hXd hXe hmax hnone p
    profile ha hb hc cfg hfavourite i hi hgainI hCross
  by_cases hiq : i < cfg.anchor.q
  · exact source_dead_early_guard_impossible v hv X hXd hXe hmax p profile cfg targets i hi hiq hgainI
  · have hneq : i ≠ cfg.anchor.q := by
      intro h
      exact cfg.anchor.anchor_not_b (h ▸ hi)
    have hqi : cfg.anchor.q < i := by omega
    exact source_dead_late_guard_impossible v hv X hXd hXe hmax p profile ha hb hc cfg hba
      targets i hi hqi hgainI

/-- Full manuscript source-c/dead-target closure, with arbitrary n and
arbitrary old path lengths. The third-source favourite is selected and
both possible physical names are handled inside the proof. -/
theorem source_guard_dead_target_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceDeadConfiguration v X p profile) : False := by
  obtain ⟨hba, hbc⟩ := source_c_guard_priority v hv X hXd hXe hmax hnone p profile ha hb hc cfg.anchor
  obtain ⟨G, hG, hFavourite⟩ := source_dead_third_favourite_in_own_pair v hv hgeneric X hXd hXe hmax
    hnone p profile ha hb hc cfg hbc
  have hGcases : G = profile.d ∨ G = profile.e := by
    simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hG
  rcases hGcases with rfl | rfl
  · exact source_dead_oriented_completion v hv hgeneric X hXd hXe hmax hnone p profile
      ha hb hc cfg hba hbc hFavourite
  · have hFavourite' : ∀ g ∈ profile.swapWithinC.core,
        v profile.swapWithinC.c g ≤ v profile.swapWithinC.c profile.swapWithinC.d := by
      intro g hg
      rw [profile.core_swapWithinC_eq] at hg
      exact hFavourite g hg
    exact source_dead_oriented_completion v hv hgeneric X hXd hXe hmax hnone p profile.swapWithinC
      ha hb hc cfg.swapWithinC hba hbc hFavourite'

/-- The normalized source-c guard is impossible. Its dead target is
derived from zero marks and the actual own-favourite reanchoring theorem. -/
theorem normalized_source_c_guard_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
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
    (cfg : SourceGuardConfiguration v X p profile)
    (hqc : cfg.q < profile.c)
    (hFavouriteQ : ∀ g ∈ profile.allocatedCore, v cfg.q g ≤ v cfg.q profile.y)
    (hEarliest : ∀ w, CoreActive v X p profile w → cfg.q ≤ w) : False := by
  let deadCfg : SourceDeadConfiguration v X p profile := {
    anchor := cfg
    target_dead := source_guard_target_dead v hv X hXd hXe hmax hnone p profile ha hb hc hNoMarks cfg
    anchor_before_c := hqc
    anchor_allocated_favourite := hFavouriteQ
    earliest := hEarliest }
  exact source_guard_dead_target_impossible v hv hgeneric X hXd hXe hmax hnone p profile ha hb hc deadCfg

end EFXExcessFour

#print axioms EFXExcessFour.source_guard_dead_target_impossible
#print axioms EFXExcessFour.normalized_source_c_guard_impossible
