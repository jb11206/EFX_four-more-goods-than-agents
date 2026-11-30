module

public import EFXExcessFour.OwnFavouriteAnchor

/-!
# An earliest own-favourite source is dead

An actual active descendant is earlier than its source by the zero-mark
record theorem. Its target is a different old pair. Physical relabeling
and the proved target-normalization theorem supply the general anchor
used by the own-favourite completion.
-/

@[expose] public section

namespace EFXExcessFour

theorem own_favourite_source_inactive
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hfavourite : ∃ f ∈ X profile.a, ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f) :
    ¬ CoreActive v X p profile profile.a := by
  rintro ⟨g, hg, hgain⟩
  obtain ⟨f, hf, hfavorite⟩ := hfavourite
  have hfCases : f = profile.x ∨ f = profile.alpha := by
    simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hf
  have hgCore : g ∈ profile.core := by
    rw [profile.core_eq_insert_allocatedCore]
    exact Finset.mem_insert_of_mem hg
  have hpg := profile.pool_ne_allocatedCore g hg
  have hsum : value v profile.a {p, g} = v profile.a p + v profile.a g := by
    simp [value, hpg]
  have hOld : value v profile.a (X profile.a) = v profile.a profile.x + v profile.a profile.alpha := by
    simp [profile.bundle_a, value, profile.pair_a_ne]
  have hpα := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.a
    profile.x profile.alpha profile.pair_a_ne profile.bundle_a
  have hpX := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.a
    profile.alpha profile.x profile.pair_a_ne.symm
    (profile.bundle_a.trans (Finset.pair_comm profile.x profile.alpha))
  have hgf := hfavorite g hgCore
  rw [hOld, hsum] at hgain
  rcases hfCases with hfx | hfα
  · subst f
    linarith
  · subst f
    linarith

set_option maxHeartbeats 800000 in
/-- The earliest actual pair source with a global core favourite in its
own bundle has no active old-envy descendant. All relabeling and target
normalization are carried out inside the proof. -/
theorem earliest_own_favourite_source_dead
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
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
    (hab : profile.a < profile.b) (hac : profile.a < profile.c)
    (hfavourite : ∃ f ∈ X profile.a, ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f) :
    DeadSource v X p profile profile.a := by
  intro w hw hactive
  have hinactive := own_favourite_source_inactive v hv X hXd hXe hmax p profile hfavourite
  have hwa : w ≠ profile.a := by
    intro h
    apply hinactive
    rw [← h]
    exact hactive
  have hle := active_endpoint_le_source v hv X hXd hXe hmax p profile hNoMarks
    profile.a w ha hw hactive
  have hbefore : w < profile.a := by omega
  obtain ⟨g, hg, hgain⟩ := hactive
  obtain ⟨s, hsOwner, hgs⟩ := (profile.mem_allocatedCore_iff g).mp hg
  have hsa : s ≠ profile.a := by
    intro h
    subst s
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.a
      profile.x profile.alpha profile.pair_a_ne profile.bundle_a ⟨w, g, hw, hgs, hgain⟩
  have haOwner : profile.a ∈ profile.pairOwners := by simp [ThreePairProfile.pairOwners]
  obtain ⟨renamed, hra, hrb, hrCore, hrOwners⟩ :=
    profile.exists_relabel_two profile.a s haOwner hsOwner hsa.symm
  have hgB : g ∈ X renamed.b := by rw [hrb]; exact hgs
  obtain ⟨named, hna, _hnb, _hnc, _hnx, hny, hnCore, hnOwners⟩ :=
    renamed.exists_named_first_two_goods renamed.x g (by simp [renamed.bundle_a]) hgB
  have hNamedA : named.a = profile.a := hna.trans hra
  have hAllocated : named.allocatedCore = profile.allocatedCore := hnCore.trans hrCore
  have hOwners : named.pairOwners = profile.pairOwners := hnOwners.trans hrOwners
  have hCore : named.core = profile.core := by
    rw [named.core_eq_insert_allocatedCore, profile.core_eq_insert_allocatedCore, hAllocated]
  have hSources : ∀ r ∈ profile.pairOwners, ∀ i, ¬ Envy v X i r := by
    intro r hr
    rcases (profile.mem_pairOwners r).mp hr with hra | hrb | hrc
    · subst r
      exact ha
    · subst r
      exact hb
    · subst r
      exact hc
  have hPriority : ∀ r ∈ profile.pairOwners, r ≠ profile.a → profile.a < r := by
    intro r hr hne
    rcases (profile.mem_pairOwners r).mp hr with hra | hrb | hrc
    · exact (hne hra).elim
    · subst r
      exact hab
    · subst r
      exact hac
  have hnA : named.a ∈ profile.pairOwners := by
    rw [← hOwners]
    simp [ThreePairProfile.pairOwners]
  have hnB : named.b ∈ profile.pairOwners := by
    rw [← hOwners]
    simp [ThreePairProfile.pairOwners]
  have hnC : named.c ∈ profile.pairOwners := by
    rw [← hOwners]
    simp [ThreePairProfile.pairOwners]
  have hbNe : named.b ≠ profile.a :=
    fun h => named.ab (hNamedA.trans h.symm)
  have hcNe : named.c ≠ profile.a :=
    fun h => named.ac (hNamedA.trans h.symm)
  have habNamed : named.a < named.b := by
    rw [hNamedA]
    exact hPriority named.b hnB hbNe
  have hbeforeB : w < named.b := hbefore.trans (hPriority named.b hnB hbNe)
  have hbeforeC : w < named.c := hbefore.trans (hPriority named.c hnC hcNe)
  have hreachNamed : Relation.ReflTransGen (Envy v X) named.a w := by
    rw [hNamedA]
    exact hw
  have hgainNamed : value v w (X w) < value v w {p, named.y} := by
    rw [hny]
    exact hgain
  have htargetStrict := target_favourite_normalization v hv X hXd hXe hmax p named
    (hSources named.a hnA) (hSources named.b hnB) (hSources named.c hnC)
    w hreachNamed hgainNamed hbeforeB hbeforeC hnone
  have htarget : ∀ f ∈ named.core, v named.b f ≤ v named.b named.y := by
    intro f hf
    by_cases hfy : f = named.y
    · subst f
      exact le_rfl
    · exact (htargetStrict f hf hfy).le
  have hown : ∃ f ∈ X named.a, ∀ g ∈ named.core, v named.a g ≤ v named.a f := by
    obtain ⟨f, hf, hfavorite⟩ := hfavourite
    refine ⟨f, ?_, ?_⟩
    · rw [hNamedA]
      exact hf
    · intro z hz
      rw [hNamedA]
      rw [hCore] at hz
      exact hfavorite z hz
  exact normalized_own_favourite_origin_impossible v hv X hXd hXe hmax hnone p named
    (hSources named.a hnA) (hSources named.b hnB) (hSources named.c hnC)
    w hreachNamed hgainNamed hbeforeB htarget habNamed hown

end EFXExcessFour

#print axioms EFXExcessFour.own_favourite_source_inactive
#print axioms EFXExcessFour.earliest_own_favourite_source_dead
