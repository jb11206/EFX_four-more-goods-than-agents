module

public import EFXExcessFour.GuardCuts
public import EFXExcessFour.ForkCompletion
public import EFXExcessFour.ProfileSymmetry
public import EFXExcessFour.IndexedMenus

/-!
# Supported pairs, cut thresholds, and regional exclusions

The cut bound uses an actual second old path outside the original cut and
the existing physical alternating reroute. The regional bound additionally
uses a genuine private singleton entry and a complete four-pair allocation.
The core's residual good is obtained by exact finite-set counting.
-/

@[expose] public section

namespace EFXExcessFour

/-- Three disjoint actual pairs in seven goods leave one physical good. -/
theorem three_pairs_residual_singleton
    {Good : Type*} [DecidableEq Good]
    (K A B C : Finset Good) (hK : K.card = 7)
    (hA : A.card = 2) (hB : B.card = 2) (hC : C.card = 2)
    (hAK : A ⊆ K) (hBK : B ⊆ K) (hCK : C ⊆ K)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ z, z ∈ K ∧ z ∉ A ∧ z ∉ B ∧ z ∉ C ∧ A ∪ B ∪ C ∪ {z} = K := by
  have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hcard : (A ∪ B ∪ C).card = 6 := by
    rw [Finset.card_union_of_disjoint hAB_C, Finset.card_union_of_disjoint hAB,
      hA, hB, hC]
  have hsubset : A ∪ B ∪ C ⊆ K := Finset.union_subset (Finset.union_subset hAK hBK) hCK
  have hresidual : (K \ (A ∪ B ∪ C)).card = 1 := by
    have hcount := Finset.card_sdiff_add_card_eq_card hsubset
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hresidual
  have hzmem : z ∈ K \ (A ∪ B ∪ C) := by rw [hz]; simp
  obtain ⟨hzK, hzout⟩ := Finset.mem_sdiff.mp hzmem
  have hzA : z ∉ A := fun h => hzout (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hzB : z ∉ B := fun h => hzout (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hzC : z ∉ C := fun h => hzout (Finset.mem_union_right _ h)
  refine ⟨z, hzK, hzA, hzB, hzC, ?_⟩
  ext g
  constructor
  · intro hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact hsubset hg
    · have hgz := Finset.mem_singleton.mp hg
      subst g
      exact hzK
  · intro hg
    by_cases hgin : g ∈ A ∪ B ∪ C
    · exact Finset.mem_union_left _ hgin
    · have hgres : g ∈ K \ (A ∪ B ∪ C) := Finset.mem_sdiff.mpr ⟨hg, hgin⟩
      rw [hz] at hgres
      exact Finset.mem_union_right _ hgres

/-- A genuine old-preferred pair at an outside endpoint excludes every
disjoint core pair at every original cut threshold. No preference for the
initial labelled guard pair is assumed of this second endpoint. -/
theorem outside_supported_pair_cut_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q t : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c t right)
    (hdisjoint : ∀ z, z ∈ left → z ∈ right → False)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (htoutside : ¬ OriginalCutMember v X p profile q left t)
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hPcard : P.card = 2) (hHcard : H.card = 2)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hpreferred : value v t (X t) < value v t P)
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) :
    value v i H < priorityThreshold v X (profile.coreMaximum v) q i := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hPsafe := profile.two_good_subset_safe_coreMaximum v hnonneg P hPcore hPcard
  have hHsafe := profile.two_good_subset_safe_coreMaximum v hnonneg H hHcore hHcard
  have hPfloor := (priorityThreshold_le_old v X (profile.coreMaximum v) q
    (profile.coreMaximum_le_old v hv hXd hXe hmax) t).trans hpreferred.le
  obtain ⟨N, hN, _hsame, hroute, hfree, _hretained⟩ :=
    original_cut_two_path_menu v hv X hXd hXe hmax p profile ha hb hc q t left right
      pa pc hdisjoint hactive htoutside P hPcore hQP hPsafe hPfloor
  have hiU := (mem_alternatingCut v (priorityThreshold v X (profile.coreMaximum v) q)
    (originalCutRows q profile.c) profile.b
    (originalCutAllocation X profile.b q left {p, profile.y}) i).mpr hi
  apply anchored_cut_fresh_safe_block_strict v X hmax (profile.coreMaximum v) q
    _ profile.b N hN i (hroute i hiU) H _ hHsafe
  intro k
  apply Finset.disjoint_left.mpr
  intro g hgH hgN
  have hgQ : g ∉ ({p, profile.y} : Finset Good) :=
    fun hg => Finset.disjoint_left.mp hQH hg hgH
  have hgP : g ∉ P := fun hg => Finset.disjoint_left.mp hPH hg hgH
  exact hfree g (hHcore hgH) hgQ hgP k hgN

set_option maxHeartbeats 800000 in
/-- The supported-pair transition, including the regional old-utility
bound. The private entry is obtained from exclusive ancestry, its target
source bound comes from original matching ownership, and an alleged
regional preference produces a complete four-pair EFX allocation. -/
theorem supported_pair_transition
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (t : Fin n) (htIn : ∃ w, Envy v X w t)
    (hnotat : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotbt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (htoutside : ¬ OriginalCutMember v X p profile q left t)
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hPcard : P.card = 2) (hHcard : H.card = 2)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hpreferred : value v t (X t) < value v t P) :
    (∀ i, OriginalCutMember v X p profile q left i →
      value v i H < priorityThreshold v X (profile.coreMaximum v) q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k → value v k H ≤ value v k (X k)) := by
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
  have hsourceEntry : Envy v X profile.c entry := by
    have haRelabelled : relabelled.a = profile.c := rfl
    have hgain := hgainC
    rw [haRelabelled] at hgain
    change value v profile.c (X profile.c) < value v profile.c (X entry)
    rw [hentry, value_singleton]
    exact hgain
  have hct : Relation.ReflTransGen (Envy v X) profile.c t :=
    Relation.ReflTransGen.head hsourceEntry hentryReach
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hct
  have hpaths : ∀ z, z ∈ left → z ∈ right → False :=
    simple_paths_disjoint_of_unreachable pa pc hnotat
  have hcut : ∀ i, OriginalCutMember v X p profile q left i →
      value v i H < priorityThreshold v X (profile.coreMaximum v) q i := by
    intro i hi
    exact outside_supported_pair_cut_bound v hv X hXd hXe hmax p profile
      ha hb hc q t left right pa pc hpaths hactive htoutside P H hPcore hHcore
      hPcard hHcard hQP hQH hPH hpreferred i hi
  have hregionB : ∀ k, Relation.ReflTransGen (Envy v X) profile.b k →
      value v k H ≤ value v k (X k) := by
    intro k hk
    have hkU := target_region_subset_original_cut v hv X hXd hXe hmax p profile
      ha hb hc q left pa hactive hnotbq hk
    exact (hcut k hkU).le.trans (priorityThreshold_le_old v X (profile.coreMaximum v) q
      (profile.coreMaximum_le_old v hv hXd hXe hmax) k)
  refine ⟨hcut, ?_⟩
  intro k hk
  rcases hk with hka | hkb
  · by_contra hbad
    have hpreferredH : value v k (X k) < value v k H := lt_of_not_ge hbad
    have hnotbk : ¬ Relation.ReflTransGen (Envy v X) profile.b k := by
      intro hbk
      exact (not_lt_of_ge (hregionB k hbk)) hpreferredH
    obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
    have hentryOutside := original_cut_ancestor_outside v hv X hXd hXe hmax p profile
      ha hb hc q left pa hactive entry t hentryReach htoutside
    have hrhoBound := outside_old_good_cut_bound v hv X hXd hXe hmax p profile hb hc
      q left pa hactive entry hea heb hec hentryOutside rho hentry profile.b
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
    obtain ⟨entryPath, pe⟩ := exists_simple_directed_path (Envy v X) hentryReach
    obtain ⟨aPath, pk⟩ := exists_simple_directed_path (Envy v X) hka
    apply hnone
    apply low_private_entry_paths_completion v hv X hXd hXe hmax p relabelled hc
      entry t k rho z profile.y p P H hentry hprivate hgainC hpreferred hpreferredH
      hnotat hnotbt hnotbk entryPath aPath pe pk
      (by simpa only [hcoreRelabelled] using hzK)
      (by rw [hcoreRelabelled]; simp [ThreePairProfile.core])
      (by rw [hcoreRelabelled]; simp [ThreePairProfile.core])
      hPshape hHshape hpartition
      (four_blocks_pairwise _ _ _ _ hRP hRH hRQ hPH hPQ hHQ) _ hrhoLow
    intro g hg
    exact hfavourite g (by simpa only [hcoreRelabelled] using hg)
  · exact hregionB k hkb

end EFXExcessFour

#print axioms EFXExcessFour.three_pairs_residual_singleton
#print axioms EFXExcessFour.outside_supported_pair_cut_bound
#print axioms EFXExcessFour.supported_pair_transition
