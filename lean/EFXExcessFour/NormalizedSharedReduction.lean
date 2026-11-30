module

public import EFXExcessFour.InitialSharedEntry
public import EFXExcessFour.SourceDeadCompletion

/-!
# The normalized anchor produces actual ranked shared-entry data

The initial guard cannot be a source: its real c-path would make it c,
and the complete source-c closure applies. The surviving nonsource's
minimal entry is therefore classified by the proved private/shared
entry analysis. No shared-entry or nonsource conclusion is a premise.
-/

@[expose] public section

namespace EFXExcessFour

theorem normalized_initial_guard_has_envier
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile) :
    ∃ k, Envy v X k cfg.j := by
  by_contra hnot
  have hjSource : ∀ k, ¬ Envy v X k cfg.j := fun k h => hnot ⟨k, h⟩
  have hjc : cfg.j = profile.c := (source_reachable_eq cfg.j hjSource cfg.guard_reach).symm
  have hAllocated := (single_active_target_value_consequences v hv X hXd hXe hmax p profile
    cfg.source_b cfg.source_c cfg.q cfg.path.reachable cfg.gain cfg.before_b cfg.target_favourite
    cfg.j cfg.guard_reach cfg.guard_gain).1
  let sourceCfg : SourceGuardConfiguration v X p profile := {
    q := cfg.q
    vertices := cfg.vertices
    anchor_path := cfg.path
    anchor_gain := cfg.gain
    anchor_not_b := cfg.not_b
    anchor_before_b := cfg.before_b
    target_favourite := cfg.target_favourite
    source_guard_gain := by simpa only [hjc] using cfg.guard_gain }
  have hFavourite : ∀ g ∈ profile.allocatedCore, v cfg.q g ≤ v cfg.q profile.y := by
    intro g hg
    by_cases hgy : g = profile.y
    · subst g
      exact le_rfl
    · exact (hAllocated g hg hgy).le
  exact normalized_source_c_guard_impossible v hv hgeneric X hXd hXe hmax hnone p profile
    cfg.source_a cfg.source_b cfg.source_c cfg.no_marks sourceCfg cfg.before_c hFavourite cfg.earliest

/-- From the actual normalized anchor, the entire initial-guard and
minimal-entry case split yields a physical ranked shared-entry profile. -/
theorem normalized_anchor_ranked_shared_data
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile) :
    ∃ named : ThreePairProfile X p, Nonempty (RankedSharedEntryData v X p named) := by
  exact normalized_nonsource_ranked_shared_data v hv X hXd hXe hmax hnone p profile cfg
    (normalized_initial_guard_has_envier v hv hgeneric X hXd hXe hmax hnone p profile cfg)

end EFXExcessFour

#print axioms EFXExcessFour.normalized_initial_guard_has_envier
#print axioms EFXExcessFour.normalized_anchor_ranked_shared_data
