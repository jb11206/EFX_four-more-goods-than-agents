module

public import EFXExcessFour.NondeadSource

/-! Regional exclusions for the two remaining e-spokes. -/

@[expose] public section

namespace EFXExcessFour

/-- An a-region e-spoke would improve its endpoint and xi, while the
actual c-source can safely take d-alpha after the earlier xi improves. -/
theorem nondead_a_e_b_spoke_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < profile.c)
    (bounds : NondeadSourceBounds v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (z : Good) (hz : z ∈ X profile.b) :
    value v i {profile.e, z} ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hpe := profile.pool_ne_allocatedCore profile.e (by simp [ThreePairProfile.allocatedCore])
  have hpz := profile.pool_ne_allocatedCore z ((profile.mem_allocatedCore_iff z).mpr ⟨profile.b, by simp, hz⟩)
  have hpd := profile.pool_ne_allocatedCore profile.d (by simp [ThreePairProfile.allocatedCore])
  have hpa := profile.pool_ne_allocatedCore profile.alpha (by simp [ThreePairProfile.allocatedCore])
  have hxe := goods_ne_of_distinct_bundles X hXd profile.ac hxA heC
  have hxz := goods_ne_of_distinct_bundles X hXd profile.ab hxA hz
  have hae := goods_ne_of_distinct_bundles X hXd profile.ac haA heC
  have hzd := goods_ne_of_distinct_bundles X hXd profile.bc hz hdC
  have haz := goods_ne_of_distinct_bundles X hXd profile.ab haA hz
  have hxd := goods_ne_of_distinct_bundles X hXd profile.ac hxA hdC
  have hAB := marked_pairs_disjoint_of_ne profile.e z p profile.x hpe.symm hxe.symm hpz.symm hxz.symm
  have hAC := marked_pairs_disjoint_of_ne profile.e z profile.d profile.alpha
    profile.pair_c_ne.symm hae.symm hzd haz.symm
  have hBC := marked_pairs_disjoint_of_ne p profile.x profile.d profile.alpha hpd hpa hxd profile.pair_a_ne
  have hAcore : ({profile.e, z} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact profile.pair_c_subset_core heC
    · subst g
      exact profile.pair_b_subset_core hz
  have hBcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hCcore : ({profile.d, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hstock : {profile.e, z} ∪ {p, profile.x} ∪ {profile.d, profile.alpha} ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hAcore hBcore) hCcore
  have hsafeA := small_core_deletion_safe v hv X hXd hXe hmax p profile _ Finset.card_le_two hAcore
  have hsafeB := small_core_deletion_safe v hv X hXd hXe hmax p profile _ Finset.card_le_two hBcore
  have hsafeC := small_core_deletion_safe v hv X hXd hXe hmax p profile _ Finset.card_le_two hCcore
  have hcoverC : ∀ g ∈ profile.core, v profile.c g ≤ value v profile.c {profile.d, profile.alpha} := by
    intro g hg
    exact (bounds.core_covered g hg).trans
      (individual_le_pair_left v hnonneg profile.c profile.d profile.alpha)
  have ha := accepts_three_of_old_floor v _ {profile.e, z} {p, profile.x} {profile.d, profile.alpha}
    {profile.e, z} hsafeA hsafeB hsafeC i hgain.le
  have hb := accepts_three_of_old_floor v _ {profile.e, z} {p, profile.x} {profile.d, profile.alpha}
    {p, profile.x} hsafeA hsafeB hsafeC data.xi data.gain_xi.le
  have hc := accepts_three_of_core_coverage v hnonneg profile.c profile.core {profile.d, profile.alpha}
    {profile.e, z} {p, profile.x} {profile.d, profile.alpha} hcoverC
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hAcore hBcore hCcore
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hi
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    i data.xi profile.c left data.middle [profile.c] pa data.path_b (SimpleDirectedPath.single profile.c)
    (simple_paths_disjoint_of_unreachable pa data.path_b data.not_a_xi) _ _
    {profile.e, z} {p, profile.x} {profile.d, profile.alpha} hAB hAC hBC hstock
    hsafeA hsafeB hsafeC ha hb hc data.xi (fun _ => hgain.le) (fun _ => data.gain_xi.le)
    (fun hlt => False.elim ((lt_asymm horder) hlt)) (Or.inr (Or.inl ⟨rfl, data.gain_xi⟩))
  · intro j hjA hjC
    have hjc := List.mem_singleton.mp hjC
    subst j
    exact simple_path_avoids_distinct_source pa data.source_c profile.ac hjA
  · intro j hjB hjC
    have hjc := List.mem_singleton.mp hjC
    subst j
    exact simple_path_avoids_unreachable data.path_b data.not_c_xi hjB

/-- A c-region e-spoke takes its preferred pair while the marked row
receives d and the complementary B-good. Both other path endpoints gain. -/
theorem nondead_c_e_b_spoke_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (z : Good) (hz : z ∈ X profile.b) :
    value v i {profile.e, z} ≤ value v i (X i) := by
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  obtain ⟨h, hzh, hB⟩ := profile.swapAB.other_a_good z hz
  change X profile.b = {z, h} at hB
  have hhB : h ∈ X profile.b := by rw [hB]; simp
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hpd := profile.pool_ne_allocatedCore profile.d (by simp [ThreePairProfile.allocatedCore])
  have hph := profile.pool_ne_allocatedCore h ((profile.mem_allocatedCore_iff h).mpr ⟨profile.b, by simp, hhB⟩)
  have hpe := profile.pool_ne_allocatedCore profile.e (by simp [ThreePairProfile.allocatedCore])
  have hpz := profile.pool_ne_allocatedCore z ((profile.mem_allocatedCore_iff z).mpr ⟨profile.b, by simp, hz⟩)
  have hxd := goods_ne_of_distinct_bundles X hXd profile.ac hxA hdC
  have hxh := goods_ne_of_distinct_bundles X hXd profile.ab hxA hhB
  have hzd := goods_ne_of_distinct_bundles X hXd profile.bc hz hdC
  have hhe := goods_ne_of_distinct_bundles X hXd profile.bc hhB heC
  have hxe := goods_ne_of_distinct_bundles X hXd profile.ac hxA heC
  have hxz := goods_ne_of_distinct_bundles X hXd profile.ab hxA hz
  have hAB := marked_pairs_disjoint_of_ne profile.d h p profile.x hpd.symm hxd.symm hph.symm hxh.symm
  have hAC := marked_pairs_disjoint_of_ne profile.d h profile.e z profile.pair_c_ne hzd.symm hhe hzh.symm
  have hBC := marked_pairs_disjoint_of_ne p profile.x profile.e z hpe hpz hxe hxz
  have hAcore : ({profile.d, h} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact profile.pair_c_subset_core hdC
    · subst g
      exact profile.pair_b_subset_core hhB
  have hBcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hCcore : ({profile.e, z} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact profile.pair_c_subset_core heC
    · subst g
      exact profile.pair_b_subset_core hz
  exact nondead_marked_nonlosing_pairs_contradiction v hv X hXd hXe hmax p profile data data.xi i
    data.path_b.reachable hi data.not_a_xi (Or.inl data.not_c_xi)
    {profile.d, h} {p, profile.x} {profile.e, z}
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hAcore hBcore hCcore hAB hAC hBC
    (nondead_marked_bundle_covers_core v hv X hXd hXe hmax p profile data {profile.d, h}
      (individual_le_pair_left v hnonneg data.w profile.d h)) data.gain_xi.le hgain.le

theorem nondead_b_beta_e_spoke_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i) :
    value v i {profile.beta, profile.e} ≤ value v i (X i) := by
  let q := profile.rotate
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hsub : ({profile.beta, profile.e} : Finset Good) ⊆ X q.a ∪ X q.b := by
    change ({profile.beta, profile.e} : Finset Good) ⊆ X profile.b ∪ X profile.c
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact Finset.mem_union_left _ hbB
    · subst g
      exact Finset.mem_union_right _ heC
  have hyNot : profile.y ∉ ({profile.beta, profile.e} : Finset Good) := by
    intro hyD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyD
    rcases hyD with hyb | hye
    · exact profile.pair_b_ne hyb
    · exact Finset.disjoint_left.mp (hXd profile.bc) hyB (hye.symm ▸ heC)
  exact regional_residual_pair_bound v hv X hXd hXe hmax p q data.source_a data.eta
    data.path_c.reachable profile.y hyB data.gain_eta i hi {profile.beta, profile.e}
    hsub Finset.card_le_two hyNot

theorem nondead_spoke_regions
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < profile.c)
    (bounds : NondeadSourceBounds v X p profile) :
    (∀ i, value v i {profile.beta, profile.e} ≤ value v i (X i)) ∧
      (∀ i, value v i (X i) < value v i {profile.y, profile.e} →
        Relation.ReflTransGen (Envy v X) profile.b i ∧
        ¬ Relation.ReflTransGen (Envy v X) profile.a i ∧
        ¬ Relation.ReflTransGen (Envy v X) profile.c i) := by
  constructor
  · intro i
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hi | hi | hi
    · simpa only [Finset.pair_comm profile.beta profile.e] using
        nondead_a_e_b_spoke_bound v hv X hXd hXe hmax p profile data horder bounds i hi
          profile.beta (by simp [profile.bundle_b])
    · exact nondead_b_beta_e_spoke_bound v hv X hXd hXe hmax p profile data i hi
    · simpa only [Finset.pair_comm profile.beta profile.e] using
        nondead_c_e_b_spoke_bound v hv X hXd hXe hmax p profile data i hi
          profile.beta (by simp [profile.bundle_b])
  · intro i hgain
    have hgain' : value v i (X i) < value v i {profile.e, profile.y} := by
      simpa only [Finset.pair_comm profile.e profile.y] using hgain
    have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
      intro hi
      exact (not_lt_of_ge (nondead_a_e_b_spoke_bound v hv X hXd hXe hmax p profile data
        horder bounds i hi profile.y (by simp [profile.bundle_b]))) hgain'
    have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
      intro hi
      exact (not_lt_of_ge (nondead_c_e_b_spoke_bound v hv X hXd hXe hmax p profile data
        i hi profile.y (by simp [profile.bundle_b]))) hgain'
    have hb : Relation.ReflTransGen (Envy v X) profile.b i := by
      rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hi | hi | hi
      · exact False.elim (hnotA hi)
      · exact hi
      · exact False.elim (hnotC hi)
    exact ⟨hb, hnotA, hnotC⟩

end EFXExcessFour

#print axioms EFXExcessFour.nondead_a_e_b_spoke_bound
#print axioms EFXExcessFour.nondead_spoke_regions
