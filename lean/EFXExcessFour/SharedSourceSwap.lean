module

public import EFXExcessFour.SharedOppositeTests

/-!
# The exact shared-entry source swap

The old graph, utilities, priority and anchor are unchanged. The selected
private-c entry is an actual old singleton. The new active target is x;
no comparison between x and alpha at that endpoint is required.
-/

@[expose] public section

namespace EFXExcessFour
namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def sharedSourceSwap (profile : ThreePairProfile X p) : ThreePairProfile X p :=
  profile.swapAC.swapWithinA

@[simp] theorem sharedSourceSwap_allocatedCore (profile : ThreePairProfile X p) :
    profile.sharedSourceSwap.allocatedCore = profile.allocatedCore := by
  simp only [sharedSourceSwap, swapAC, allocatedCore_swapWithinA,
    allocatedCore_swapAB, allocatedCore_swapBC]

@[simp] theorem sharedSourceSwap_core (profile : ThreePairProfile X p) :
    profile.sharedSourceSwap.core = profile.core := by
  rw [profile.sharedSourceSwap.core_eq_insert_allocatedCore, profile.core_eq_insert_allocatedCore,
    profile.sharedSourceSwap_allocatedCore]

end ThreePairProfile

/-- The exact dictionary is a'=c, c'=a, x'=e, alpha'=d, d'=x,
e'=alpha. The original shared h entry is retained, while the private
entry to the original opposite-x endpoint becomes the new r entry. -/
theorem exists_source_swapped_shared_data
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hcQ : Relation.ReflTransGen (Envy v X) profile.c data.q)
    (jstar : Fin n) (hjstar : Relation.ReflTransGen (Envy v X) data.entryH jstar)
    (hgainJstar : value v jstar (X jstar) < value v jstar {profile.beta, profile.e})
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.x}) :
    ∃ swapped : SharedEntryData v X p profile.sharedSourceSwap,
      swapped.q = data.q ∧ swapped.s = w ∧ swapped.j = jstar ∧
      swapped.h = data.h ∧ swapped.entryH = data.entryH := by
  let named := profile.sharedSourceSwap
  have halloc : named.allocatedCore = profile.allocatedCore := profile.sharedSourceSwap_allocatedCore
  have hcore : named.core = profile.core := profile.sharedSourceSwap_core
  have hdead : DeadSource v X p named named.b := by
    change DeadSource v X p named profile.b
    intro i hi hactive
    apply data.dead_b i hi
    rcases hactive with ⟨g, hg, hgain⟩
    exact ⟨g, by simpa only [halloc] using hg, hgain⟩
  have hwActive : CoreActive v X p profile w :=
    ⟨profile.x, by simp [ThreePairProfile.allocatedCore], hgainW⟩
  have hnbW : ¬ Relation.ReflTransGen (Envy v X) profile.b w :=
    fun h => data.dead_b w h hwActive
  have hncW : w ≠ profile.c := by
    exact active_c_target_not_source_a v hv X hXd hXe hmax p named
      data.source_c data.source_a hdead w profile.x
      (by change profile.x ∈ X profile.a; simp [profile.bundle_a]) hcW hgainW
  have hnaw : w ≠ profile.a := by intro heq; apply hnaW; rw [heq]
  have hnbw : w ≠ profile.b := by intro heq; apply hnbW; rw [heq]
  obtain ⟨good, hsingle⟩ := profile.singletons w hnaw hnbw hncW
  have henvied := singleton_has_envier v hv X hXd hXe hmax p profile.free w good hsingle
  obtain ⟨entry, sigma, hentry, hgainSigma, hprivateSigma, hentryW, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p named
      data.source_c data.source_b w henvied hnbW hnaW
  obtain ⟨anchorVertices, anchorPath⟩ := exists_simple_directed_path (Envy v X) hcQ
  obtain ⟨rVertices, rPath⟩ := exists_simple_directed_path (Envy v X) hentryW
  obtain ⟨hVertices, hPath⟩ := exists_simple_directed_path (Envy v X) hjstar
  have hpaths : ∀ i, i ∈ rVertices → i ∈ hVertices → False := by
    intro i hiR hiH
    have haI := data.h_supported_a_reached i (hPath.reaches_mem i hiH)
    obtain ⟨suffix, hsuffix⟩ := rPath.suffix i hiR
    exact hnaW (haI.trans hsuffix.reachable)
  have hearliest : ∀ i, CoreActive v X p named i → data.q ≤ i := by
    intro i hactive
    apply data.earliest_q i
    rcases hactive with ⟨g, hg, hgain⟩
    exact ⟨g, by simpa only [halloc] using hg, hgain⟩
  have hfavouriteB : ∀ g ∈ named.core, v named.b g ≤ v named.b named.y := by
    intro g hg
    change v profile.b g ≤ v profile.b profile.y
    exact data.favourite_b g (by simpa only [hcore] using hg)
  have hshared : ∀ i, i ≠ named.a → i ≠ named.c → v i data.h ≤ value v i (X i) := by
    intro i hic hia
    exact data.shared_h i hia hic
  have hnewGuard : value v jstar (X jstar) < value v jstar {named.x, named.beta} := by
    change value v jstar (X jstar) < value v jstar {profile.e, profile.beta}
    simpa only [Finset.pair_comm profile.beta profile.e] using hgainJstar
  refine ⟨{
    q := data.q, s := w, j := jstar, entryR := entry, entryH := data.entryH
    r := sigma, h := data.h
    source_a := data.source_c, source_b := data.source_b, source_c := data.source_a
    dead_b := hdead, anchorVertices := anchorVertices, anchorPath := anchorPath
    gain_q := data.gain_q, q_before_b := data.q_before_b, earliest_q := hearliest
    favourite_b := hfavouriteB, gain_j := hnewGuard
    r_singleton := hentry, h_singleton := data.h_singleton
    gain_r_a := hgainSigma, gain_h_a := data.gain_h_c, gain_h_c := data.gain_h_a
    private_r := hprivateSigma, shared_h := hshared
    rVertices := rVertices, hVertices := hVertices, rPath := rPath, hPath := hPath
    paths_disjoint := hpaths, not_b_s := hnbW, not_c_s := hnaW, gain_s := hgainW },
    rfl, rfl, rfl, rfl, rfl⟩

end EFXExcessFour

#print axioms EFXExcessFour.exists_source_swapped_shared_data
