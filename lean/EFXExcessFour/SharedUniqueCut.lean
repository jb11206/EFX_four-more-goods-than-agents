module

public import EFXExcessFour.SharedOppositeAlpha

/-! The original unique-anchor cut and its actual outside-entry bounds. -/

@[expose] public section

namespace EFXExcessFour

theorem SharedEntryData.unique_anchor_pair_cut_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p} (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (E : Finset Good) (hE : E ⊆ {profile.alpha, profile.d, profile.e}) (hcard : E.card = 2)
    (i : Fin n) (hi : data.InCut i) : value v i E < data.threshold i := by
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) data.c_reaches_guard
  exact disjoint_guard_complementary_pair_bound v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.j data.anchorVertices right
    data.anchorPath pc (Or.inl hunique) data.gain_q data.gain_j E hE hcard i hi

theorem shared_unique_pair_ancestor_low_at_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (E : Finset Good) (hE : E ⊆ {profile.alpha, profile.d, profile.e}) (hcard : E.card = 2)
    (i : Fin n) (hgain : value v i (X i) < value v i E)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hpath : Relation.ReflTransGen (Envy v X) entry i) :
    v profile.b rho < v profile.b profile.y := by
  have hiOutside : ¬ data.InCut i := by
    intro hi
    have hbound := data.unique_anchor_pair_cut_bound hv hXd hXe hmax hunique E hE hcard i hi
    have hfloor := priorityThreshold_le_old v X (profile.coreMaximum v) data.q
      (profile.coreMaximum_le_old v hv hXd hXe hmax) i
    exact (not_lt_of_ge hfloor) (hgain.trans hbound)
  have hentryOutside := original_cut_ancestor_outside v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    entry i hpath hiOutside
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hbound := outside_old_good_cut_bound v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    entry hea heb hec hentryOutside rho hentry profile.b Relation.ReflTransGen.refl
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) data.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge data.q_before_b.le]
  rw [hthreshold] at hbound
  exact hbound.trans_le ((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b)

theorem shared_opposite_x_a_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.x})
    (D : Finset Good) (hDK : D ⊆ profile.core) (hDcard : D.card ≤ 2)
    (hDB : Disjoint D (X profile.b)) (hDQ : Disjoint D ({p, profile.x} : Finset Good))
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i) :
    value v i D ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainI
  have hnotAB : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.b :=
    fun h => profile.ab (source_reachable_eq profile.b data.source_b h)
  have hnotCB : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.b :=
    fun h => profile.bc.symm (source_reachable_eq profile.b data.source_b h)
  have hBcard : (X profile.b).card ≤ 2 := by rw [profile.bundle_b]; exact Finset.card_le_two
  have hQB : Disjoint ({p, profile.x} : Finset Good) (X profile.b) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgB
    rcases Finset.mem_insert.mp hg with hgp | hgx
    · subst g
      exact profile.free profile.b hgB
    · have heq := Finset.mem_singleton.mp hgx
      subst g
      exact Finset.disjoint_left.mp (hXd profile.ab)
        (show profile.x ∈ X profile.a by simp [profile.bundle_a]) hgB
  exact three_reachable_small_improvement v hv X hXd hXe hmax p profile i profile.b w
    hi Relation.ReflTransGen.refl hcW (Or.inl hnotAB) (Or.inl hnaW) (Or.inr hnotCB)
    D (X profile.b) {p, profile.x} hDB hDQ hQB.symm hDK profile.pair_b_subset_core
    (by intro g hg; simp only [ThreePairProfile.core, Finset.mem_insert,
      Finset.mem_singleton] at hg ⊢; tauto) hDcard hBcard Finset.card_le_two
    hgainI le_rfl hgainW.le

theorem shared_unique_anchor_b_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (D : Finset Good) (hDK : D ⊆ profile.core) (hDcard : D.card ≤ 2)
    (hDQ : Disjoint D ({p, profile.y} : Finset Good))
    (hDJ : Disjoint D ({profile.x, profile.beta} : Finset Good))
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i) :
    value v i D ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainI
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b data.q :=
    fun h => data.dead_b data.q h
      ⟨profile.y, by simp [ThreePairProfile.allocatedCore], data.gain_q⟩
  have hQJ := profile.anchor_guard_complement_disjoint.1
  exact three_reachable_small_improvement v hv X hXd hXe hmax p profile data.q i data.j
    data.anchorPath.reachable hi data.c_reaches_guard (Or.inr hnotBq)
    (Or.inr hunique) (Or.inl (data.not_b_guard hv hXd hXe hmax))
    {p, profile.y} D {profile.x, profile.beta} hDQ.symm hQJ hDJ
    (by intro g hg; simp only [ThreePairProfile.core, Finset.mem_insert,
      Finset.mem_singleton] at hg ⊢; tauto) hDK
    (by intro g hg; simp only [ThreePairProfile.core, Finset.mem_insert,
      Finset.mem_singleton] at hg ⊢; tauto)
    Finset.card_le_two hDcard Finset.card_le_two data.gain_q hgainI.le data.gain_j.le

end EFXExcessFour

#print axioms EFXExcessFour.shared_unique_pair_ancestor_low_at_b
#print axioms EFXExcessFour.shared_unique_anchor_b_pair_bound
