module

public import EFXExcessFour.ProfileConstruction
public import EFXExcessFour.MarkedEdges
public import EFXExcessFour.ProfileSymmetry

/-!
# The concrete active source graph

Activity, deadness and marked edges refer to physical allocated core goods
and actual old paths. The graph facts use the maximal allocation directly;
no marked-edge exclusion or terminal case exhaustion is assumed.
-/

@[expose] public section

namespace EFXExcessFour

/-- An actual allocated-core good forms a strictly preferred pair with the
unique free good. -/
def CoreActive {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (w : Fin n) : Prop :=
  ∃ f ∈ profile.allocatedCore, value v w (X w) < value v w {p, f}

/-- The old region of a dead vertex contains no active endpoint. Source
membership is imposed explicitly when using this on the source graph. -/
def DeadSource {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (r : Fin n) : Prop :=
  ∀ w, Relation.ReflTransGen (Envy v X) r w → ¬ CoreActive v X p profile w

/-- A marked ordered edge has a physical favourite target and a specified
simple path containing a strictly earlier participant. -/
def MarkedSourceEdge {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (r s : Fin n) : Prop :=
  ∃ (w : Fin n) (f : Good) (vertices : List (Fin n)),
    SimpleDirectedPath (Envy v X) r w vertices ∧ f ∈ X s ∧
    (∀ g ∈ profile.allocatedCore, v w g ≤ v w f) ∧
    value v w (X w) < value v w {p, f} ∧
    ∃ earlier ∈ vertices, earlier < w

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def pairOwners (profile : ThreePairProfile X p) : Finset (Fin n) :=
  {profile.a, profile.b, profile.c}

@[simp] theorem mem_pairOwners (profile : ThreePairProfile X p) (s : Fin n) :
    s ∈ profile.pairOwners ↔ s = profile.a ∨ s = profile.b ∨ s = profile.c := by
  simp [pairOwners]

@[simp] theorem card_pairOwners (profile : ThreePairProfile X p) :
    profile.pairOwners.card = 3 := by
  simp [pairOwners, profile.ab, profile.ac, profile.bc]

theorem allocatedCore_eq_pair_union (profile : ThreePairProfile X p) :
    profile.allocatedCore = X profile.a ∪ X profile.b ∪ X profile.c := by
  ext g
  simp only [allocatedCore, profile.bundle_a, profile.bundle_b, profile.bundle_c,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem allocatedCore_eq_of_owners (profile q : ThreePairProfile X p)
    (ha : q.a = profile.a) (hb : q.b = profile.b) (hc : q.c = profile.c) :
    q.allocatedCore = profile.allocatedCore := by
  rw [q.allocatedCore_eq_pair_union, profile.allocatedCore_eq_pair_union, ha, hb, hc]

@[simp] theorem allocatedCore_swapWithinA (profile : ThreePairProfile X p) :
    profile.swapWithinA.allocatedCore = profile.allocatedCore :=
  profile.allocatedCore_eq_of_owners profile.swapWithinA rfl rfl rfl

@[simp] theorem allocatedCore_swapWithinB (profile : ThreePairProfile X p) :
    profile.swapWithinB.allocatedCore = profile.allocatedCore :=
  profile.allocatedCore_eq_of_owners profile.swapWithinB rfl rfl rfl

@[simp] theorem allocatedCore_swapWithinC (profile : ThreePairProfile X p) :
    profile.swapWithinC.allocatedCore = profile.allocatedCore :=
  profile.allocatedCore_eq_of_owners profile.swapWithinC rfl rfl rfl

/-- Name two specified physical goods as the first goods of their source
pairs. The actual allocation, source vertices, and allocated core stay fixed. -/
theorem exists_named_first_two_goods (profile : ThreePairProfile X p)
    (g h : Good) (hg : g ∈ X profile.a) (hh : h ∈ X profile.b) :
    ∃ q : ThreePairProfile X p,
      q.a = profile.a ∧ q.b = profile.b ∧ q.c = profile.c ∧
      q.x = g ∧ q.y = h ∧ q.allocatedCore = profile.allocatedCore ∧
      q.pairOwners = profile.pairOwners := by
  rw [profile.bundle_a] at hg
  rw [profile.bundle_b] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg hh
  rcases hg with hg | hg <;> rcases hh with hh | hh
  · subst g
    subst h
    exact ⟨profile, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · subst g
    subst h
    exact ⟨profile.swapWithinB, rfl, rfl, rfl, rfl, rfl,
      profile.allocatedCore_swapWithinB, rfl⟩
  · subst g
    subst h
    exact ⟨profile.swapWithinA, rfl, rfl, rfl, rfl, rfl,
      profile.allocatedCore_swapWithinA, rfl⟩
  · subst g
    subst h
    exact ⟨profile.swapWithinA.swapWithinB, rfl, rfl, rfl, rfl, rfl,
      profile.allocatedCore_eq_of_owners profile.swapWithinA.swapWithinB rfl rfl rfl, rfl⟩

theorem exists_named_three_goods (profile : ThreePairProfile X p)
    (g h k : Good) (hg : g ∈ X profile.a) (hh : h ∈ X profile.b) (hk : k ∈ X profile.c) :
    ∃ q : ThreePairProfile X p,
      q.a = profile.a ∧ q.b = profile.b ∧ q.c = profile.c ∧
      q.x = g ∧ q.y = h ∧ q.d = k ∧ q.allocatedCore = profile.allocatedCore ∧
      q.pairOwners = profile.pairOwners := by
  obtain ⟨q, hqa, hqb, hqc, hqx, hqy, hcore, howners⟩ :=
    profile.exists_named_first_two_goods g h hg hh
  have hkq : k ∈ X q.c := by simpa only [hqc] using hk
  rw [q.bundle_c] at hkq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkq
  rcases hkq with hkq | hkq
  · exact ⟨q, hqa, hqb, hqc, hqx, hqy, hkq.symm, hcore, howners⟩
  · refine ⟨q.swapWithinC, hqa, hqb, hqc, hqx, hqy, hkq.symm, ?_, ?_⟩
    · exact q.allocatedCore_swapWithinC.trans hcore
    · exact howners

theorem mem_allocatedCore_iff (profile : ThreePairProfile X p) (g : Good) :
    g ∈ profile.allocatedCore ↔ ∃ s ∈ profile.pairOwners, g ∈ X s := by
  rw [profile.allocatedCore_eq_pair_union]
  constructor
  · intro hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact ⟨profile.a, by simp, hg⟩
      · exact ⟨profile.b, by simp, hg⟩
    · exact ⟨profile.c, by simp, hg⟩
  · rintro ⟨s, hs, hg⟩
    rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
    · subst s
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
    · subst s
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
    · subst s
      exact Finset.mem_union_right _ hg

theorem pair_owner_pair (profile : ThreePairProfile X p)
    (s : Fin n) (hs : s ∈ profile.pairOwners) :
    ∃ g h, g ≠ h ∧ X s = {g, h} := by
  rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
  · subst s
    exact ⟨profile.x, profile.alpha, profile.pair_a_ne, profile.bundle_a⟩
  · subst s
    exact ⟨profile.y, profile.beta, profile.pair_b_ne, profile.bundle_b⟩
  · subst s
    exact ⟨profile.d, profile.e, profile.pair_c_ne, profile.bundle_c⟩

theorem pool_ne_allocatedCore (profile : ThreePairProfile X p)
    (g : Good) (hg : g ∈ profile.allocatedCore) : p ≠ g := by
  obtain ⟨s, _, hgs⟩ := (profile.mem_allocatedCore_iff g).mp hg
  intro hpg
  subst g
  exact profile.free s hgs

theorem allocatedCore_nonempty (profile : ThreePairProfile X p) :
    profile.allocatedCore.Nonempty :=
  ⟨profile.x, by simp [allocatedCore]⟩

@[simp] theorem allocatedCore_swapAB (profile : ThreePairProfile X p) :
    profile.swapAB.allocatedCore = profile.allocatedCore := by
  ext g
  simp only [allocatedCore, swapAB, Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] theorem allocatedCore_swapBC (profile : ThreePairProfile X p) :
    profile.swapBC.allocatedCore = profile.allocatedCore := by
  ext g
  simp only [allocatedCore, swapBC, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem core_eq_insert_allocatedCore (profile : ThreePairProfile X p) :
    profile.core = insert p profile.allocatedCore := rfl

@[simp] theorem core_swapBC_eq (profile : ThreePairProfile X p) :
    profile.swapBC.core = profile.core := by
  rw [profile.swapBC.core_eq_insert_allocatedCore, profile.core_eq_insert_allocatedCore,
    profile.allocatedCore_swapBC]

@[simp] theorem pairOwners_swapAB (profile : ThreePairProfile X p) :
    profile.swapAB.pairOwners = profile.pairOwners := by
  ext i
  simp only [mem_pairOwners, swapAB]
  tauto

@[simp] theorem pairOwners_swapBC (profile : ThreePairProfile X p) :
    profile.swapBC.pairOwners = profile.pairOwners := by
  ext i
  simp only [mem_pairOwners, swapBC]
  tauto

@[simp] theorem allocatedCore_rotate (profile : ThreePairProfile X p) :
    profile.rotate.allocatedCore = profile.allocatedCore := by
  simp only [rotate, allocatedCore_swapBC, allocatedCore_swapAB]

@[simp] theorem pairOwners_rotate (profile : ThreePairProfile X p) :
    profile.rotate.pairOwners = profile.pairOwners := by
  simp only [rotate, pairOwners_swapBC, pairOwners_swapAB]

/-- Relabel any two distinct actual pair owners as the first two owners,
preserving both the physical six-good set and the vertex set. -/
theorem exists_relabel_two (profile : ThreePairProfile X p)
    (r s : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (hrs : r ≠ s) :
    ∃ q : ThreePairProfile X p, q.a = r ∧ q.b = s ∧
      q.allocatedCore = profile.allocatedCore ∧ q.pairOwners = profile.pairOwners := by
  rcases (profile.mem_pairOwners r).mp hr with hra | hrb | hrc
  · subst r
    rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
    · exact False.elim (hrs hsa.symm)
    · subst s
      exact ⟨profile, rfl, rfl, rfl, rfl⟩
    · subst s
      exact ⟨profile.swapBC, rfl, rfl, profile.allocatedCore_swapBC,
        profile.pairOwners_swapBC⟩
  · subst r
    rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
    · subst s
      exact ⟨profile.swapAB, rfl, rfl, profile.allocatedCore_swapAB,
        profile.pairOwners_swapAB⟩
    · exact False.elim (hrs hsb.symm)
    · subst s
      exact ⟨profile.rotate, rfl, rfl, profile.allocatedCore_rotate,
        profile.pairOwners_rotate⟩
  · subst r
    rcases (profile.mem_pairOwners s).mp hs with hsa | hsb | hsc
    · subst s
      refine ⟨profile.rotate.rotate, rfl, rfl, ?_, ?_⟩ <;> simp
    · subst s
      refine ⟨profile.rotate.swapAB, rfl, rfl, ?_, ?_⟩ <;> simp
    · exact False.elim (hrs hsc.symm)

/-- Three distinct members exhaust the actual three-owner graph. -/
theorem three_distinct_cover (profile : ThreePairProfile X p)
    (r s t : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (ht : t ∈ profile.pairOwners) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∀ u ∈ profile.pairOwners, u = r ∨ u = s ∨ u = t := by
  obtain ⟨q, hqa, hqb, _, howners⟩ := profile.exists_relabel_two r s hr hs hrs
  have htq : t ∈ q.pairOwners := by simpa only [howners] using ht
  have htc : t = q.c := by
    rcases (q.mem_pairOwners t).mp htq with hta | htb | htc
    · exact False.elim (hrt (hta.trans hqa).symm)
    · exact False.elim (hst (htb.trans hqb).symm)
    · exact htc
  intro u hu
  have huq : u ∈ q.pairOwners := by simpa only [howners] using hu
  simpa only [hqa, hqb, ← htc] using (q.mem_pairOwners u).mp huq

end ThreePairProfile

/-- Finite maximization preserves the strict active pair inequality. -/
theorem coreActive_exists_favorite {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (w : Fin n)
    (hactive : CoreActive v X p profile w) :
    ∃ f, f ∈ profile.allocatedCore ∧
      (∀ g ∈ profile.allocatedCore, v w g ≤ v w f) ∧
      value v w (X w) < value v w {p, f} := by
  obtain ⟨g, hg, hgain⟩ := hactive
  obtain ⟨f, hf, hbest⟩ := Finset.exists_max_image profile.allocatedCore (v w)
    profile.allocatedCore_nonempty
  refine ⟨f, hf, hbest, ?_⟩
  have hpg := profile.pool_ne_allocatedCore g hg
  have hpf := profile.pool_ne_allocatedCore f hf
  have hsumG : value v w {p, g} = v w p + v w g := by simp [value, hpg]
  have hsumF : value v w {p, f} = v w p + v w f := by simp [value, hpf]
  rw [hsumG] at hgain
  rw [hsumF]
  linarith [hbest g hg]

theorem markedSourceEdge_sourceEdge {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) {r s : Fin n}
    (hmark : MarkedSourceEdge v X p profile r s) : SourceEdge v X p r s := by
  obtain ⟨w, f, vertices, path, hf, _, hgain, _⟩ := hmark
  exact ⟨w, f, path.reachable, hf, hgain⟩

theorem markedSourceEdge_of_same_core {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile q : ThreePairProfile X p)
    (hcore : q.allocatedCore = profile.allocatedCore) {r s : Fin n}
    (hmark : MarkedSourceEdge v X p profile r s) : MarkedSourceEdge v X p q r s := by
  unfold MarkedSourceEdge
  rw [hcore]
  exact hmark

/-- Deadness is exactly zero outdegree in the graph on the three actual
pair owners; no disjointness of source regions is presumed. -/
theorem deadSource_iff_no_outgoing {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (r : Fin n) :
    DeadSource v X p profile r ↔
      ∀ s ∈ profile.pairOwners, ¬ SourceEdge v X p r s := by
  constructor
  · intro hdead s hs hedge
    obtain ⟨w, f, hpath, hf, hgain⟩ := hedge
    exact hdead w hpath ⟨f, (profile.mem_allocatedCore_iff f).mpr ⟨s, hs, hf⟩, hgain⟩
  · intro hnone w hpath hactive
    obtain ⟨f, hf, hgain⟩ := hactive
    obtain ⟨s, hs, hfs⟩ := (profile.mem_allocatedCore_iff f).mp hf
    exact hnone s hs ⟨w, f, hpath, hfs, hgain⟩

theorem not_deadSource_iff_outgoing {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (r : Fin n) :
    ¬ DeadSource v X p profile r ↔
      ∃ s ∈ profile.pairOwners, SourceEdge v X p r s := by
  classical
  rw [deadSource_iff_no_outgoing]
  constructor
  · intro hnot
    by_contra hnone
    exact hnot (fun s hs hedge => hnone ⟨s, hs, hedge⟩)
  · rintro ⟨s, hs, hedge⟩ hnone
    exact hnone s hs hedge

theorem deadSource_inactive {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (r : Fin n)
    (hdead : DeadSource v X p profile r) : ¬ CoreActive v X p profile r :=
  hdead r Relation.ReflTransGen.refl

theorem deadSource_descendant {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) {r s : Fin n}
    (hdead : DeadSource v X p profile r)
    (hpath : Relation.ReflTransGen (Envy v X) r s) :
    DeadSource v X p profile s := by
  intro w hsw
  exact hdead w (hpath.trans hsw)

theorem profile_sourceEdge_irrefl {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (s : Fin n) (hs : s ∈ profile.pairOwners) : ¬ SourceEdge v X p s s := by
  obtain ⟨g, h, hgh, hXs⟩ := profile.pair_owner_pair s hs
  exact source_edge_no_loop v hv X hXd hXe hmax p profile.free s g h hgh hXs

/-- Every unenvied pair owner has an incoming edge from a distinct actual
source, which is itself one of the three pair owners. -/
theorem profile_sourceEdge_incoming {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (s : Fin n) (hs : s ∈ profile.pairOwners)
    (hsource : ∀ i, ¬ Envy v X i s) :
    ∃ r, r ∈ profile.pairOwners ∧ r ≠ s ∧
      (∀ i, ¬ Envy v X i r) ∧ SourceEdge v X p r s := by
  obtain ⟨g, h, hgh, hXs⟩ := profile.pair_owner_pair s hs
  obtain ⟨r, hrs, hrSource, hedge⟩ := source_pair_has_incoming_edge
    v hv X hXd hXe hmax p profile.free s g h hgh hXs hsource
  have hrOwner : r ∈ profile.pairOwners := (profile.mem_pairOwners r).mpr
    (ThreePairProfile.source_eq_one_of v hv X hXd hXe hmax p profile r hrSource)
  exact ⟨r, hrOwner, hrs, hrSource, hedge⟩

theorem exists_coreActive {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a) :
    ∃ w, CoreActive v X p profile w := by
  obtain ⟨w, f, hf, hgain⟩ := unenvied_pair_has_active_observer
    v hv X hXd hXe hmax p profile.free profile.a profile.x profile.alpha
      profile.pair_a_ne profile.bundle_a haSource
  exact ⟨w, f, (profile.mem_allocatedCore_iff f).mpr ⟨profile.a, by simp, hf⟩, hgain⟩

/-- Two dead vertices cannot account for all possible distinct incoming
tails of an unenvied third pair owner. -/
theorem deadSources_exclude_third {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (r s t : Fin n)
    (hcover : ∀ u ∈ profile.pairOwners, u = r ∨ u = s ∨ u = t)
    (ht : t ∈ profile.pairOwners) (htSource : ∀ i, ¬ Envy v X i t)
    (hrDead : DeadSource v X p profile r)
    (hsDead : DeadSource v X p profile s) : False := by
  obtain ⟨u, hu, hut, _, hedge⟩ :=
    profile_sourceEdge_incoming v hv X hXd hXe hmax p profile t ht htSource
  rcases hcover u hu with hur | hus | hut'
  · subst u
    exact (deadSource_iff_no_outgoing v X p profile r).mp hrDead t ht hedge
  · subst u
    exact (deadSource_iff_no_outgoing v X p profile s).mp hsDead t ht hedge
  · exact hut hut'

/-- With all three pair owners unenvied, at most one of them is dead. -/
theorem at_most_one_deadSource {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (hrDead : DeadSource v X p profile r)
    (hsDead : DeadSource v X p profile s) : r = s := by
  by_contra hrs
  obtain ⟨q, hqa, hqb, _, howners⟩ := profile.exists_relabel_two r s hr hs hrs
  have hcover : ∀ u ∈ profile.pairOwners, u = r ∨ u = s ∨ u = q.c := by
    intro u hu
    have hq : u ∈ q.pairOwners := by simpa only [howners] using hu
    simpa only [hqa, hqb] using (q.mem_pairOwners u).mp hq
  have hqc : q.c ∈ profile.pairOwners := by
    rw [← howners]
    simp
  exact deadSources_exclude_third v hv X hXd hXe hmax p profile r s q.c
    hcover hqc (hSources q.c hqc) hrDead hsDead

end EFXExcessFour

#print axioms EFXExcessFour.coreActive_exists_favorite
#print axioms EFXExcessFour.deadSource_iff_no_outgoing
#print axioms EFXExcessFour.profile_sourceEdge_incoming
