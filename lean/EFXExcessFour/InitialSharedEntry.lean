module

public import EFXExcessFour.InitialGuardNondead
public import EFXExcessFour.InitialGuardShared
public import EFXExcessFour.SharedEntries

/-!
# Exhausting minimal entries of a nonsource initial guard

A physical minimal old ancestor is selected first. Its actual nonempty
set of source enviers is then classified, and both private alternatives
are excluded by complete allocations. The surviving old singleton is
strictly envied by both a and c.
-/

@[expose] public section

namespace EFXExcessFour

theorem normalized_nonsource_target_dead
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile)
    (hj : ∃ k, Envy v X k cfg.j) : DeadSource v X p profile profile.b := by
  by_cases haj : Relation.ReflTransGen (Envy v X) profile.a cfg.j
  · exact normalized_shared_guard_target_dead v hv X hXd hXe hmax hnone p profile cfg haj
  · exact normalized_unique_guard_target_dead v hv X hXd hXe hmax hnone p profile cfg hj haj

theorem normalized_nonsource_shared_entry
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile)
    (hj : ∃ k, Envy v X k cfg.j) :
    ∃ (entry : Fin n) (h : Good), X entry = {h} ∧
      Relation.ReflTransGen (Envy v X) entry cfg.j ∧
      value v profile.a (X profile.a) < v profile.a h ∧
      value v profile.c (X profile.c) < v profile.c h ∧
      (∀ i, i ≠ profile.a → i ≠ profile.c → v i h ≤ value v i (X i)) := by
  have hbDead := normalized_nonsource_target_dead v hv X hXd hXe hmax hnone p profile cfg hj
  obtain ⟨entry, hentryEnvied, hreach, hminimal⟩ := minimal_nonsource_ancestor (Envy v X)
    (maximal_envy_acyclic v X hXd hXe hmax) cfg.j hj
  have hentryA : entry ≠ profile.a := by
    intro h
    obtain ⟨i, hi⟩ := hentryEnvied
    exact cfg.source_a i (by simpa only [h] using hi)
  have hentryB : entry ≠ profile.b := by
    intro h
    obtain ⟨i, hi⟩ := hentryEnvied
    exact cfg.source_b i (by simpa only [h] using hi)
  have hentryC : entry ≠ profile.c := by
    intro h
    obtain ⟨i, hi⟩ := hentryEnvied
    exact cfg.source_c i (by simpa only [h] using hi)
  obtain ⟨h, hentry⟩ := profile.singletons entry hentryA hentryB hentryC
  have henvyValue : ∀ i, Envy v X i entry ↔ value v i (X i) < v i h := by
    intro i
    change value v i (X i) < value v i (X entry) ↔ _
    rw [hentry, value_singleton]
  have hnotB : ¬ Envy v X profile.b entry :=
    fun hedge => cfg.guard_not_b (Relation.ReflTransGen.head hedge hreach)
  have hshared : ∀ i, i ≠ profile.a → i ≠ profile.c → v i h ≤ value v i (X i) := by
    intro i hia hic
    by_contra hnot
    have hedge : Envy v X i entry := (henvyValue i).mpr (lt_of_not_ge hnot)
    rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile i
        (hminimal i hedge) with hia' | hib | hic'
    · exact hia hia'
    · exact hnotB (by simpa only [hib] using hedge)
    · exact hic hic'
  have hnonempty : value v profile.a (X profile.a) < v profile.a h ∨
      value v profile.c (X profile.c) < v profile.c h := by
    obtain ⟨i, hedge⟩ := hentryEnvied
    rcases ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile i
        (hminimal i hedge) with hia | hib | hic
    · exact Or.inl ((henvyValue profile.a).mp (by simpa only [hia] using hedge))
    · exact (hnotB (by simpa only [hib] using hedge)).elim
    · exact Or.inr ((henvyValue profile.c).mp (by simpa only [hic] using hedge))
  have hgainA : value v profile.a (X profile.a) < v profile.a h := by
    by_contra hnot
    have hgainC := hnonempty.resolve_left hnot
    have hprivate : ∀ i, i ≠ profile.c → v i h ≤ value v i (X i) := by
      intro i hic
      by_cases hia : i = profile.a
      · subst i
        exact le_of_not_gt hnot
      · exact hshared i hia hic
    exact hnone (private_c_initial_entry_completion v hv X hXd hXe hmax p profile
      cfg.source_a cfg.source_b cfg.source_c hbDead cfg.q cfg.path.reachable cfg.gain
      cfg.before_b cfg.target_favourite entry cfg.j h hentry hreach hgainC hprivate cfg.guard_gain)
  have hgainC : value v profile.c (X profile.c) < v profile.c h := by
    by_contra hnot
    have hprivate : ∀ i, i ≠ profile.a → v i h ≤ value v i (X i) := by
      intro i hia
      by_cases hic : i = profile.c
      · subst i
        exact le_of_not_gt hnot
      · exact hshared i hia hic
    exact hnone (private_a_initial_entry_completion v hv X hXd hXe hmax p profile
      cfg.source_a cfg.source_b cfg.source_c cfg.q cfg.path.reachable cfg.gain
      cfg.before_b cfg.target_favourite entry cfg.j h hentry hreach hgainA hprivate cfg.guard_gain)
  exact ⟨entry, h, hentry, hreach, hgainA, hgainC, hshared⟩

theorem normalized_nonsource_ranked_shared_data
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p) (cfg : NormalizedAnchor v X p profile)
    (hj : ∃ k, Envy v X k cfg.j) :
    ∃ named : ThreePairProfile X p, Nonempty (RankedSharedEntryData v X p named) := by
  have hbDead := normalized_nonsource_target_dead v hv X hXd hXe hmax hnone p profile cfg hj
  obtain ⟨entry, h, hentry, hreach, hgainA, hgainC, hshared⟩ :=
    normalized_nonsource_shared_entry v hv X hXd hXe hmax hnone p profile cfg hj
  have hdata := exists_shared_entry_data v hv X hXd hXe hmax p profile
    cfg.source_a cfg.source_b cfg.source_c hbDead cfg.q cfg.path.reachable cfg.gain cfg.before_b
    cfg.earliest cfg.target_favourite cfg.j entry h hentry hreach hgainA hgainC hshared cfg.guard_gain
  rcases hdata with h | h
  · exact ⟨profile, h⟩
  · exact ⟨profile.swapWithinC, h⟩

end EFXExcessFour

#print axioms EFXExcessFour.normalized_nonsource_target_dead
#print axioms EFXExcessFour.normalized_nonsource_ranked_shared_data
