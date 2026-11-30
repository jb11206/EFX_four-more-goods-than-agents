module

public import EFXExcessFour.NormalizedAnchor
public import EFXExcessFour.NoSecondCompletion
public import EFXExcessFour.TwoSupportedFinal

/-! Closing the uniquely-c nonsource initial guard with a nondead target. -/

@[expose] public section

namespace EFXExcessFour

theorem nonsource_row_has_envier
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (i : Fin n) (hia : i ≠ profile.a) (hib : i ≠ profile.b) (hic : i ≠ profile.c) :
    ∃ k, Envy v X k i := by
  classical
  by_contra hnot
  have hsource : ∀ k, ¬ Envy v X k i := fun k h => hnot ⟨k, h⟩
  rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile i hsource with h | h | h
  · exact hia h
  · exact hib h
  · exact hic h

theorem normalized_unique_guard_target_dead
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile)
    (hj : ∃ k, Envy v X k cfg.j)
    (hnotAj : ¬ Relation.ReflTransGen (Envy v X) profile.a cfg.j) :
    DeadSource v X p profile profile.b := by
  classical
  by_contra hnondead
  have hnoD : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      value v i {profile.alpha, profile.d} ≤ value v i (X i) := by
    intro i hia hib hic
    by_contra hnot
    have hgain := lt_of_not_ge hnot
    have hi := nonsource_row_has_envier v hv X hXd hXe hmax p profile i hia hib hic
    let two : TwoSupportedConfiguration v X p profile := {
      q := cfg.q, vertices := cfg.vertices, anchor_path := cfg.path,
      anchor_gain := cfg.gain, anchor_not_b := cfg.not_b, anchor_before_b := cfg.before_b,
      target_favourite := cfg.target_favourite,
      j := cfg.j, first_support := Or.inl hj, first_not_a := hnotAj,
      first_not_b := cfg.guard_not_b, first_preference := cfg.guard_gain,
      t := i, second_support := Or.inl hi, second_preference := hgain }
    exact two_supported_pairs_impossible v hv X hXd hXe hmax hnone p profile
      cfg.source_a cfg.source_b cfg.source_c two
  have hnoE : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
    intro i hia hib hic
    by_contra hnot
    have hgain := lt_of_not_ge hnot
    have hi := nonsource_row_has_envier v hv X hXd hXe hmax p profile i hia hib hic
    let named := profile.swapWithinC
    have hcore : named.core = profile.core := profile.core_swapWithinC_eq
    have hfavourite : ∀ g ∈ named.core, v named.b g ≤ v named.b named.y := by
      intro g hg
      exact cfg.target_favourite g (by simpa only [hcore] using hg)
    let two : TwoSupportedConfiguration v X p named := {
      q := cfg.q, vertices := cfg.vertices, anchor_path := cfg.path,
      anchor_gain := cfg.gain, anchor_not_b := cfg.not_b, anchor_before_b := cfg.before_b,
      target_favourite := hfavourite,
      j := cfg.j, first_support := Or.inl hj, first_not_a := hnotAj,
      first_not_b := cfg.guard_not_b, first_preference := cfg.guard_gain,
      t := i, second_support := Or.inl hi, second_preference := hgain }
    exact two_supported_pairs_impossible v hv X hXd hXe hmax hnone p named
      cfg.source_a cfg.source_b cfg.source_c two
  let noSecond : NoSecondConfiguration v X p profile := {
    q := cfg.q, vertices := cfg.vertices, anchor_path := cfg.path,
    anchor_gain := cfg.gain, anchor_not_b := cfg.not_b, anchor_before_b := cfg.before_b,
    earliest := cfg.earliest, source_priority := cfg.source_priority,
    target_favourite := cfg.target_favourite,
    j := cfg.j, guard_nonsource := hj, guard_not_a := hnotAj,
    guard_not_b := cfg.guard_not_b, guard_gain := cfg.guard_gain,
    target_nondead := hnondead,
    no_second := fun i hia hib hic => ⟨hnoD i hia hib hic, hnoE i hia hib hic⟩ }
  exact no_second_nonsource_guard_impossible v hv X hXd hXe hmax hnone p profile
    cfg.source_a cfg.source_b cfg.source_c cfg.no_marks noSecond

end EFXExcessFour

#print axioms EFXExcessFour.normalized_unique_guard_target_dead
