module

public import EFXExcessFour.EarlyDead
public import EFXExcessFour.InitialGuard

/-!
# Constructing the normalized earliest anchor

The data below are obtained from an actual maximal incomplete allocation.
The zero-mark property is an explicit earlier proposition in the proof
chain; the source order, physical favourite, path and initial guard are
derived here rather than assumed in the final case analysis.
-/

@[expose] public section

namespace EFXExcessFour

theorem zero_marks_relabel
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good) (p : Good)
    (profile named : ThreePairProfile X p)
    (hcore : named.allocatedCore = profile.allocatedCore)
    (howners : named.pairOwners = profile.pairOwners)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s) :
    ∀ r s, (r = named.a ∨ r = named.b ∨ r = named.c) →
      (s = named.a ∨ s = named.b ∨ s = named.c) →
      ¬ MarkedSourceEdge v X p named r s := by
  intro r s hr hs hmark
  have hr' : r ∈ profile.pairOwners := by
    rw [← howners]
    exact (named.mem_pairOwners r).mpr hr
  have hs' : s ∈ profile.pairOwners := by
    rw [← howners]
    exact (named.mem_pairOwners s).mpr hs
  exact hNoMarks r s ((profile.mem_pairOwners r).mp hr') ((profile.mem_pairOwners s).mp hs')
    (markedSourceEdge_of_same_core v X p named profile hcore.symm hmark)

structure PreNormalizedAnchor
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  source_a : ∀ i, ¬ Envy v X i profile.a
  source_b : ∀ i, ¬ Envy v X i profile.b
  source_c : ∀ i, ¬ Envy v X i profile.c
  no_marks : ∀ r s,
    (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
    (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
    ¬ MarkedSourceEdge v X p profile r s
  q : Fin n
  vertices : List (Fin n)
  path : SimpleDirectedPath (Envy v X) profile.a q vertices
  gain : value v q (X q) < value v q {p, profile.y}
  not_b : ¬ Relation.ReflTransGen (Envy v X) profile.b q
  before_b : q < profile.b
  before_c : q < profile.c
  earliest : ∀ w, CoreActive v X p profile w → q ≤ w
  source_priority : ∀ s, (∀ i, ¬ Envy v X i s) → q ≤ s
  target_favourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y

structure NormalizedAnchor
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p)
    extends PreNormalizedAnchor v X p profile where
  j : Fin n
  guard_reach : Relation.ReflTransGen (Envy v X) profile.c j
  guard_not_b : ¬ Relation.ReflTransGen (Envy v X) profile.b j
  guard_gain : value v j (X j) < value v j {profile.x, profile.beta}
  guard_orientation : v j profile.alpha < v j profile.x

theorem exists_prenormalized_anchor
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ named : ThreePairProfile X p, Nonempty (PreNormalizedAnchor v X p named) := by
  obtain ⟨ha, _, _⟩ := three_pair_owners_are_sources v hv hgeneric X hXd hXe hmax p profile hnone
  obtain ⟨q, hactive, hmin⟩ := exists_earliest_active v hv X hXd hXe hmax p profile ha
  have hsourceOrder := earliest_active_anchor_from_early_dead_exclusion
    v hv X hXd hXe hmax p profile hNoMarks q hmin
    (early_dead_source_exclusion v hv hgeneric X hXd hXe hmax p profile hNoMarks q hactive hmin hnone)
  have hsourcePriority : ∀ s, (∀ i, ¬ Envy v X i s) → q ≤ s := by
    intro s hs
    by_cases hsq : s = q
    · exact hsq.symm.le
    · exact (hsourceOrder s hs hsq).le
  obtain ⟨f, hf, _, hgain⟩ := coreActive_exists_favorite v X p profile q hactive
  obtain ⟨s, hsOwner, hfs⟩ := allocated_core_owner_exists X p profile f hf
  have hs : s ∈ profile.pairOwners := (profile.mem_pairOwners s).mpr hsOwner
  obtain ⟨r, hrSource, hrq⟩ := maximal_source_ancestor v X hXd hXe hmax q
  have hr : r ∈ profile.pairOwners := (profile.mem_pairOwners r).mpr
    (ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile r hrSource)
  have hrs : r ≠ s := by
    intro h
    have hsReach : Relation.ReflTransGen (Envy v X) s q := by simpa only [h] using hrq
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile s hs
      ⟨q, f, hsReach, hfs, hgain⟩
  obtain ⟨owners, hoa, hob, hocore, hoowners⟩ := profile.exists_relabel_two r s hr hs hrs
  have hfB : f ∈ X owners.b := by simpa only [hob] using hfs
  obtain ⟨named, hna, hnb, _hnc, _hnx, hny, hncore, hnowners⟩ :=
    owners.exists_named_first_two_goods owners.x f (by simp [owners.bundle_a]) hfB
  have hcore : named.allocatedCore = profile.allocatedCore := hncore.trans hocore
  have howners : named.pairOwners = profile.pairOwners := hnowners.trans hoowners
  obtain ⟨haN, hbN, hcN⟩ := three_pair_owners_are_sources v hv hgeneric X hXd hXe hmax p named hnone
  have hreach : Relation.ReflTransGen (Envy v X) named.a q := by
    simpa only [hna, hoa] using hrq
  have hgainN : value v q (X q) < value v q {p, named.y} := by simpa only [hny] using hgain
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) named.b q := by
    intro h
    exact source_edge_no_loop v hv X hXd hXe hmax p named.free named.b named.y named.beta
      named.pair_b_ne named.bundle_b ⟨q, named.y, h, by simp [named.bundle_b], hgainN⟩
  have hbeforeB : q < named.b := by
    apply hsourceOrder named.b hbN
    intro h
    apply hnotB
    rw [h]
  have hbeforeC : q < named.c := by
    apply hsourceOrder named.c hcN
    intro h
    have hreachC : Relation.ReflTransGen (Envy v X) named.a named.c := by
      simpa only [h] using hreach
    exact named.ac (source_reachable_eq named.c hcN hreachC)
  have hstrict := target_favourite_normalization v hv X hXd hXe hmax p named
    haN hbN hcN q hreach hgainN hbeforeB hbeforeC hnone
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hreach
  refine ⟨named, ⟨{
    source_a := haN, source_b := hbN, source_c := hcN,
    no_marks := zero_marks_relabel v X p profile named hcore howners hNoMarks,
    q := q, vertices := vertices, path := path, gain := hgainN,
    not_b := hnotB, before_b := hbeforeB, before_c := hbeforeC,
    earliest := ?_, source_priority := hsourcePriority, target_favourite := ?_ }⟩⟩
  · simpa only [CoreActive, hcore] using hmin
  · intro g hg
    by_cases hgy : g = named.y
    · exact hgy ▸ le_rfl
    · exact (hstrict g hg hgy).le

def PreNormalizedAnchor.swapWithinA
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good} {p : Good}
    {profile : ThreePairProfile X p} (cfg : PreNormalizedAnchor v X p profile) :
    PreNormalizedAnchor v X p profile.swapWithinA := by
  have hcore : profile.swapWithinA.core = profile.core := by
    rw [profile.swapWithinA.core_eq_insert_allocatedCore, profile.core_eq_insert_allocatedCore,
      profile.allocatedCore_swapWithinA]
  refine {
    source_a := cfg.source_a, source_b := cfg.source_b, source_c := cfg.source_c,
    no_marks := zero_marks_relabel v X p profile profile.swapWithinA
      profile.allocatedCore_swapWithinA rfl cfg.no_marks,
    q := cfg.q, vertices := cfg.vertices, path := cfg.path, gain := cfg.gain,
    not_b := cfg.not_b, before_b := cfg.before_b, before_c := cfg.before_c,
    earliest := ?_, source_priority := cfg.source_priority, target_favourite := ?_ }
  · simpa only [CoreActive, profile.allocatedCore_swapWithinA] using cfg.earliest
  · intro g hg
    change v profile.b g ≤ v profile.b profile.y
    exact cfg.target_favourite g (by simpa only [hcore] using hg)

theorem exists_normalized_anchor
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ named : ThreePairProfile X p, Nonempty (NormalizedAnchor v X p named) := by
  obtain ⟨named, ⟨cfg⟩⟩ := exists_prenormalized_anchor v hv hgeneric X hXd hXe hmax
    p profile hNoMarks hnone
  obtain ⟨j, hj, hnotBj, hguard⟩ := initial_complementary_guard_orientation v hv hgeneric
    X hXd hXe hmax p named cfg.source_a cfg.source_b cfg.source_c cfg.q cfg.path.reachable
    cfg.gain cfg.before_b cfg.target_favourite hnone
  rcases hguard with ⟨hgain, horder⟩ | ⟨hgain, horder⟩
  · exact ⟨named, ⟨{
      toPreNormalizedAnchor := cfg, j := j, guard_reach := hj, guard_not_b := hnotBj,
      guard_gain := hgain, guard_orientation := horder }⟩⟩
  · exact ⟨named.swapWithinA, ⟨{
      toPreNormalizedAnchor := cfg.swapWithinA, j := j, guard_reach := hj, guard_not_b := hnotBj,
      guard_gain := hgain, guard_orientation := horder }⟩⟩

end EFXExcessFour

#print axioms EFXExcessFour.exists_prenormalized_anchor
#print axioms EFXExcessFour.exists_normalized_anchor
