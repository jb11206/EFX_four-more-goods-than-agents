module

public import EFXExcessFour.NondeadSpokes

/-! The two remaining pool pairs are unpreferred, giving a new safe triple. -/

@[expose] public section

namespace EFXExcessFour

theorem nondead_pool_alpha_unpreferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data) :
    ∀ i, value v i {p, profile.alpha} ≤ value v i (X i) := by
  intro i
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hex := marked_b_to_a_exclusive v hv X hXd hXe hmax p profile data.sources data.mark
    i profile.alpha haA hgain
  have hiB : Relation.ReflTransGen (Envy v X) profile.b i := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hi | hi | hi
    · exact False.elim (hex.1 hi)
    · exact hi
    · exact False.elim (hex.2 hi)
  have hpx := profile.pool_ne_allocatedCore profile.x (by simp [ThreePairProfile.allocatedCore])
  have hpb := profile.pool_ne_allocatedCore profile.beta (by simp [ThreePairProfile.allocatedCore])
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hAB := marked_pairs_disjoint_of_ne profile.x profile.beta p profile.alpha
    hpx.symm profile.pair_a_ne hpb.symm hab.symm
  have hAC : Disjoint ({profile.x, profile.beta} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgA
    rcases hgA with hg | hg
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hxA hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) hbB hgC
  have hBC : Disjoint ({p, profile.alpha} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgB hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgB
    rcases hgB with hg | hg
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) haA hgC
  have hAcore : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hBcore : ({p, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hdC : v data.w profile.d ≤ value v data.w (X profile.c) := by
    simpa only [value_singleton] using value_mono v hnonneg data.w
      (Finset.singleton_subset_iff.mpr (show profile.d ∈ X profile.c by simp [profile.bundle_c]))
  have hdA := hdC.trans (nondead_marked_x_beta_above_c v hv X hXd hXe hmax p profile data menu).le
  exact nondead_marked_nonlosing_pairs_contradiction v hv X hXd hXe hmax p profile data i profile.c
    hiB Relation.ReflTransGen.refl hex.1 (Or.inl hex.2)
    {profile.x, profile.beta} {p, profile.alpha} (X profile.c)
    Finset.card_le_two Finset.card_le_two (by rw [profile.bundle_c]; exact Finset.card_le_two)
    hAcore hBcore profile.pair_c_subset_core hAB hAC hBC
    (nondead_marked_bundle_covers_core v hv X hXd hXe hmax p profile data _ hdA) hgain.le le_rfl

theorem nondead_pool_beta_unpreferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∀ i, value v i {p, profile.beta} ≤ value v i (X i) := by
  intro i
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have hcLive : ¬ DeadSource v X p profile profile.c := by
    intro hdead
    exact hdead data.eta data.path_c.reachable
      ⟨profile.y, by simp [ThreePairProfile.allocatedCore], data.gain_eta⟩
  have hnoAB := marked_nondead_no_ab v hv hgeneric X hXd hXe hmax p profile data.sources hnone data.mark hcLive
  have hiNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
    intro hi
    exact hnoAB ⟨i, profile.beta, hi, hbB, hgain⟩
  have hiNotB : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hi
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b (by simp)
      ⟨i, profile.beta, hi, hbB, hgain⟩
  have hiC : Relation.ReflTransGen (Envy v X) profile.c i := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hi | hi | hi
    · exact False.elim (hiNotA hi)
    · exact False.elim (hiNotB hi)
    · exact hi
  obtain ⟨t, htB, htNotA, htNotC, htGain⟩ :=
    nondead_preferred_cross_observer v hv X hXd hXe hmax p profile data menu
  have hpd := profile.pool_ne_allocatedCore profile.d (by simp [ThreePairProfile.allocatedCore])
  have hpx := profile.pool_ne_allocatedCore profile.x (by simp [ThreePairProfile.allocatedCore])
  have hpa := profile.pool_ne_allocatedCore profile.alpha (by simp [ThreePairProfile.allocatedCore])
  have hpy := profile.pool_ne_allocatedCore profile.y (by simp [ThreePairProfile.allocatedCore])
  have had := goods_ne_of_distinct_bundles X hXd profile.ac haA hdC
  have hyd := goods_ne_of_distinct_bundles X hXd profile.bc hyB hdC
  have hbd := goods_ne_of_distinct_bundles X hXd profile.bc hbB hdC
  have hxy := goods_ne_of_distinct_bundles X hXd profile.ab hxA hyB
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hAB := marked_pairs_disjoint_of_ne profile.d profile.x profile.alpha profile.y
    had.symm hyd.symm profile.pair_a_ne hxy
  have hAC := marked_pairs_disjoint_of_ne profile.d profile.x p profile.beta
    hpd.symm hbd.symm hpx.symm hxb
  have hBC := marked_pairs_disjoint_of_ne profile.alpha profile.y p profile.beta
    hpa.symm hab hpy.symm profile.pair_b_ne
  have hAcore : ({profile.d, profile.x} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hBcore : ({profile.alpha, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hCcore : ({p, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  exact nondead_marked_nonlosing_pairs_contradiction v hv X hXd hXe hmax p profile data t i
    htB hiC htNotA (Or.inl htNotC) {profile.d, profile.x} {profile.alpha, profile.y} {p, profile.beta}
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hAcore hBcore hCcore hAB hAC hBC
    (nondead_marked_bundle_covers_core v hv X hXd hXe hmax p profile data {profile.d, profile.x}
      (individual_le_pair_left v hnonneg data.w profile.d profile.x)) htGain.le hgain.le

theorem erase_middle_of_three {Good : Type*} [DecidableEq Good]
    (a b c : Good) (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset Good).erase b = {a, c} := by
  ext g
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hgb, hga | hgb' | hgc⟩
    · exact Or.inl hga
    · exact False.elim (hgb hgb')
    · exact Or.inr hgc
  · rintro (hga | hgc)
    · refine ⟨?_, Or.inl hga⟩
      intro hgb
      exact hab (hga.symm.trans hgb)
    · refine ⟨?_, Or.inr (Or.inr hgc)⟩
      intro hgb
      exact hbc (hgb.symm.trans hgc)

theorem nondead_new_triple_safe
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    DeletionSafe v (fun i => value v i (X i)) {p, profile.alpha, profile.beta} := by
  have hpa := profile.pool_ne_allocatedCore profile.alpha (by simp [ThreePairProfile.allocatedCore])
  have hpb := profile.pool_ne_allocatedCore profile.beta (by simp [ThreePairProfile.allocatedCore])
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  apply triple_safe v (fun i => value v i (X i)) p profile.alpha profile.beta hpa hpb hab
    (nondead_pool_alpha_unpreferred v hv X hXd hXe hmax p profile data menu)
    (nondead_pool_beta_unpreferred v hv hgeneric X hXd hXe hmax p profile data menu hnone)
  intro i
  have hxT : profile.x ∈ profile.forkTriple := Finset.mem_union_left _ hxA
  have hdel := menu.safe_triple i profile.x hxT
  have hT : profile.forkTriple = {profile.beta, profile.x, profile.alpha} := by
    rw [profile.forkTriple_eq_insert, profile.bundle_a]
  rw [hT, erase_middle_of_three profile.beta profile.x profile.alpha hxb.symm profile.pair_a_ne] at hdel
  simpa only [Finset.pair_comm profile.alpha profile.beta] using hdel

end EFXExcessFour

#print axioms EFXExcessFour.nondead_new_triple_safe
