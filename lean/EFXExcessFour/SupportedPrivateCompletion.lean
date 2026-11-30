module

public import EFXExcessFour.SupportedCuts

/-!
# Completing a private supported guard with a nonlosing origin source

The origin source can keep any disjoint core pair worth its old utility.
The private third-source entry is obtained from exclusive ancestry and is
proved low at the target source by original matching ownership. Exact
counting supplies the remaining core good, and the four actual pairs cover
all goods. No active endpoint in the target source's region is required.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem supported_guard_direct_origin_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (t : Fin n) (htIn : ∃ w, Envy v X w t)
    (hnotat : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotbt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (htoutside : ¬ OriginalCutMember v X p profile q vertices t)
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hPcard : P.card = 2) (hHcard : H.card = 2)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hpreferred : value v t (X t) < value v t P)
    (hHnonlosing : value v profile.a (X profile.a) ≤ value v profile.a H) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  let relabelled := profile.swapBC.swapAB
  have hcoreRelabelled : relabelled.core = profile.core := by
    ext g
    simp only [relabelled, ThreePairProfile.core, ThreePairProfile.swapBC,
      ThreePairProfile.swapAB, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨entry, rho, hentry, hgainC, hprivate, hentryReach, _hminimal⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p relabelled
      hc ha t htIn hnotat hnotbt
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hentryOutside := original_cut_ancestor_outside v hv X hXd hXe hmax p profile
    ha hb hc q vertices path hactive entry t hentryReach htoutside
  have hrhoBound := outside_old_good_cut_bound v hv X hXd hXe hmax p profile hb hc
    q vertices path hactive entry hea heb hec hentryOutside rho hentry profile.b
    (Relation.ReflTransGen.refl)
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge hqb.le]
  rw [hthreshold] at hrhoBound
  have hrhoLow : v profile.b rho ≤ value v profile.b {profile.y, p} :=
    (hrhoBound.le.trans ((profile.coreMaximum_le_iff v profile.b _).mpr hfavourite)).trans
      (individual_le_pair_left v (positive_nonnegative v hv) profile.b profile.y p)
  have hQcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  obtain ⟨z, hzK, hzP, hzH, hzQ, hpartitionCore⟩ :=
    three_pairs_residual_singleton profile.core P H {p, profile.y} profile.core_card
      hPcard hHcard profile.fork_pair_card hPcore hHcore hQcore
      hPH hQP.symm hQH.symm
  have hrhoK := profile.singleton_outside_core hXd entry rho hentry
  have hrhoP : rho ∉ P := fun h => hrhoK (hPcore h)
  have hrhoH : rho ∉ H := fun h => hrhoK (hHcore h)
  have hrhoQ : rho ∉ ({p, profile.y} : Finset Good) := fun h => hrhoK (hQcore h)
  have hRP : Disjoint ({rho, z} : Finset Good) P := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hrhoP, hzP⟩
  have hRH : Disjoint ({rho, z} : Finset Good) H := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hrhoH, hzH⟩
  have hRQ : Disjoint ({rho, z} : Finset Good) {profile.y, p} := by
    rw [Finset.pair_comm profile.y p]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hrhoQ, hzQ⟩
  have hPQ : Disjoint P ({profile.y, p} : Finset Good) := by
    simpa only [Finset.pair_comm profile.y p] using hQP.symm
  have hHQ : Disjoint H ({profile.y, p} : Finset Good) := by
    simpa only [Finset.pair_comm profile.y p] using hQH.symm
  have hpartition : {rho, z} ∪ P ∪ H ∪ {profile.y, p} = relabelled.core ∪ {rho} := by
    have hpairUnion : ({rho, z} : Finset Good) = {rho} ∪ {z} := by simp
    rw [hcoreRelabelled, ← hpartitionCore, hpairUnion, Finset.pair_comm profile.y p]
    ac_rfl
  have hPshape : ∃ u w, u ∈ relabelled.core ∧ w ∈ relabelled.core ∧ P = {u, w} := by
    obtain ⟨u, w, _hne, hpair⟩ := Finset.card_eq_two.mp hPcard
    rw [hcoreRelabelled]
    exact ⟨u, w, hPcore (by simp [hpair]), hPcore (by simp [hpair]), hpair⟩
  have hHshape : ∃ u w, u ∈ relabelled.core ∧ w ∈ relabelled.core ∧ H = {u, w} := by
    obtain ⟨u, w, _hne, hpair⟩ := Finset.card_eq_two.mp hHcard
    rw [hcoreRelabelled]
    exact ⟨u, w, hHcore (by simp [hpair]), hHcore (by simp [hpair]), hpair⟩
  have hnotba : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.a := by
    intro h
    exact profile.ab.symm (source_reachable_eq profile.a ha h)
  obtain ⟨entryPath, pe⟩ := exists_simple_directed_path (Envy v X) hentryReach
  apply low_private_entry_paths_completion_weak v hv X hXd hXe hmax p relabelled hc
    entry t profile.a rho z profile.y p P H hentry hprivate hgainC hpreferred hHnonlosing
    hnotat hnotbt hnotba entryPath [profile.a] pe (SimpleDirectedPath.single profile.a)
    (by simpa only [hcoreRelabelled] using hzK)
    (by rw [hcoreRelabelled]; simp [ThreePairProfile.core])
    (by rw [hcoreRelabelled]; simp [ThreePairProfile.core])
    hPshape hHshape hpartition
    (four_blocks_pairwise _ _ _ _ hRP hRH hRQ hPH hPQ hHQ) _ hrhoLow
  intro g hg
  exact hfavourite g (by simpa only [hcoreRelabelled] using hg)

end EFXExcessFour

#print axioms EFXExcessFour.supported_guard_direct_origin_completion
