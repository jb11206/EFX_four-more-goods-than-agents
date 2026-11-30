module

public import EFXExcessFour.NondeadPoolPairs

/-! The two complete exits of the new menu and the final source triple. -/

@[expose] public section

namespace EFXExcessFour

theorem ThreePairProfile.nondead_new_menu_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (hXd : DisjointBundles X) :
    Disjoint ({p, profile.alpha, profile.beta} : Finset Good) {profile.x, profile.d} ∧
    Disjoint ({p, profile.alpha, profile.beta} : Finset Good) {profile.y, profile.e} ∧
    Disjoint ({profile.x, profile.d} : Finset Good) {profile.y, profile.e} ∧
    {p, profile.alpha, profile.beta} ∪ {profile.x, profile.d} ∪ {profile.y, profile.e} = profile.core := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hpx := profile.pool_ne_allocatedCore profile.x (by simp [ThreePairProfile.allocatedCore])
  have hpd := profile.pool_ne_allocatedCore profile.d (by simp [ThreePairProfile.allocatedCore])
  have hpy := profile.pool_ne_allocatedCore profile.y (by simp [ThreePairProfile.allocatedCore])
  have hpe := profile.pool_ne_allocatedCore profile.e (by simp [ThreePairProfile.allocatedCore])
  have had := goods_ne_of_distinct_bundles X hXd profile.ac haA hdC
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hbd := goods_ne_of_distinct_bundles X hXd profile.bc hbB hdC
  have hay := goods_ne_of_distinct_bundles X hXd profile.ab haA hyB
  have hae := goods_ne_of_distinct_bundles X hXd profile.ac haA heC
  have hbe := goods_ne_of_distinct_bundles X hXd profile.bc hbB heC
  have hxy := goods_ne_of_distinct_bundles X hXd profile.ab hxA hyB
  have hxe := goods_ne_of_distinct_bundles X hXd profile.ac hxA heC
  have hyd := goods_ne_of_distinct_bundles X hXd profile.bc hyB hdC
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_insert_left.mpr
    refine ⟨?_, marked_pairs_disjoint_of_ne profile.alpha profile.beta profile.x profile.d
      profile.pair_a_ne.symm had hxb.symm hbd⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hpx hpd
  · apply Finset.disjoint_insert_left.mpr
    refine ⟨?_, marked_pairs_disjoint_of_ne profile.alpha profile.beta profile.y profile.e
      hay hae profile.pair_b_ne.symm hbe⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hpy hpe
  · exact marked_pairs_disjoint_of_ne profile.x profile.d profile.y profile.e
      hxy hxe hyd.symm profile.pair_c_ne
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem nondead_new_menu_source_acceptance
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (bounds : NondeadSourceBounds v X p profile) :
    AcceptsThree v profile.c {profile.x, profile.d}
      {p, profile.alpha, profile.beta} {profile.x, profile.d} {profile.y, profile.e} := by
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hpa := profile.pool_ne_allocatedCore profile.alpha (by simp [ThreePairProfile.allocatedCore])
  have hpb := profile.pool_ne_allocatedCore profile.beta (by simp [ThreePairProfile.allocatedCore])
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hae := goods_ne_of_distinct_bundles X hXd profile.ac haA heC
  have hbe := goods_ne_of_distinct_bundles X hXd profile.bc hbB heC
  have hdPair : v profile.c profile.d ≤ value v profile.c {profile.x, profile.d} := by
    simpa only [Finset.pair_comm profile.d profile.x] using
      individual_le_pair_left v hv profile.c profile.d profile.x
  have hEA : value v profile.c {profile.e, profile.alpha} < v profile.c profile.d := by
    apply bounds.residual_pairs
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg <;> subst g <;>
        simp [ThreePairProfile.markedResidual, ThreePairProfile.markedBottoms]
    · simp [hae.symm]
  have hEB : value v profile.c {profile.e, profile.beta} < v profile.c profile.d := by
    apply bounds.residual_pairs
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg <;> subst g <;>
        simp [ThreePairProfile.markedResidual, ThreePairProfile.markedBottoms]
    · simp [hbe.symm]
  have hAB : value v profile.c {profile.alpha, profile.beta} < v profile.c profile.d := by
    apply bounds.residual_pairs
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg <;> subst g <;>
        simp [ThreePairProfile.markedResidual, ThreePairProfile.markedBottoms]
    · simp [hab]
  have hPA : value v profile.c {p, profile.alpha} ≤ value v profile.c {profile.e, profile.alpha} := by
    have hP : value v profile.c {p, profile.alpha} = v profile.c p + v profile.c profile.alpha := by
      simp [value, hpa]
    have hE : value v profile.c {profile.e, profile.alpha} = v profile.c profile.e + v profile.c profile.alpha := by
      simp [value, hae.symm]
    rw [hP, hE]
    linarith [bounds.pool_le_e]
  have hPB : value v profile.c {p, profile.beta} ≤ value v profile.c {profile.e, profile.beta} := by
    have hP : value v profile.c {p, profile.beta} = v profile.c p + v profile.c profile.beta := by
      simp [value, hpb]
    have hE : value v profile.c {profile.e, profile.beta} = v profile.c profile.e + v profile.c profile.beta := by
      simp [value, hbe.symm]
    rw [hP, hE]
    linarith [bounds.pool_le_e]
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact triple_deletion_bound_at_observer v profile.c p profile.alpha profile.beta
      (value v profile.c {profile.x, profile.d}) hpa hpb hab
      (hPA.trans (hEA.le.trans hdPair)) (hPB.trans (hEB.le.trans hdPair))
      (hAB.le.trans hdPair) g hg
  · subst S
    exact value_mono v hv profile.c (Finset.erase_subset _ _)
  · subst S
    exact pair_deletion_bound_at_observer v profile.c profile.y profile.e
      (value v profile.c {profile.x, profile.d}) (value_nonnegative v hv _ _)
      ((bounds.core_covered profile.y (by simp [ThreePairProfile.core])).trans hdPair)
      ((bounds.core_covered profile.e (by simp [ThreePairProfile.core])).trans hdPair) g hg

theorem nondead_new_menu_eta_acceptance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < data.eta) :
    AcceptsThree v data.eta {p, profile.alpha, profile.beta}
      {p, profile.alpha, profile.beta} {profile.x, profile.d} {profile.y, profile.e} := by
  have hnonneg := positive_nonnegative v hv
  have hlow := nondead_eta_allocated_below_pool v hv X hXd hXe hmax p profile data horder
  have hpZ : v data.eta p ≤ value v data.eta {p, profile.alpha, profile.beta} := by
    simpa only [value_singleton] using value_mono v hnonneg data.eta
      (Finset.singleton_subset_iff.mpr (show p ∈ ({p, profile.alpha, profile.beta} : Finset Good) by simp))
  have hbound (g : Good) (hg : g ∈ profile.allocatedCore) :
      v data.eta g ≤ value v data.eta {p, profile.alpha, profile.beta} := (hlow g hg).le.trans hpZ
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact value_mono v hnonneg data.eta (Finset.erase_subset _ _)
  · subst S
    exact pair_deletion_bound_at_observer v data.eta profile.x profile.d _
      (value_nonnegative v hnonneg _ _) (hbound profile.x (by simp [ThreePairProfile.allocatedCore]))
      (hbound profile.d (by simp [ThreePairProfile.allocatedCore])) g hg
  · subst S
    exact pair_deletion_bound_at_observer v data.eta profile.y profile.e _
      (value_nonnegative v hnonneg _ _) (hbound profile.y (by simp [ThreePairProfile.allocatedCore]))
      (hbound profile.e (by simp [ThreePairProfile.allocatedCore])) g hg

theorem erase_first_of_pair {Good : Type*} [DecidableEq Good]
    (a b : Good) (hab : a ≠ b) : ({a, b} : Finset Good).erase a = {b} := by
  ext g
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hga, hga' | hgb⟩
    · exact False.elim (hga hga')
    · exact hgb
  · intro hgb
    refine ⟨?_, Or.inr hgb⟩
    intro hga
    exact hab (hga.symm.trans hgb)

theorem nondead_y_e_unpreferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data)
    (hXiEta : data.xi < data.eta) (hXiC : data.xi < profile.c)
    (bounds : NondeadSourceBounds v X p profile)
    (hZ : DeletionSafe v (fun i => value v i (X i)) {p, profile.alpha, profile.beta})
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∀ i, value v i {profile.y, profile.e} ≤ value v i (X i) := by
  intro i
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hex := (nondead_spoke_regions v hv X hXd hXe hmax p profile data hXiC bounds).2 i hgain
  let Z : Finset Good := {p, profile.alpha, profile.beta}
  let D : Finset Good := {profile.x, profile.d}
  let E : Finset Good := {profile.y, profile.e}
  obtain ⟨hZD, hZE, hDE, hparts⟩ := profile.nondead_new_menu_geometry hXd
  have hDsafe : DeletionSafe v (fun j => value v j (X j)) D :=
    profile.core_pair_safe v hv hXd hXe hmax profile.x profile.d
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hEsafe : DeletionSafe v (fun j => value v j (X j)) E :=
    profile.core_pair_safe v hv hXd hXe hmax profile.y profile.e
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcAcc := nondead_new_menu_source_acceptance v hnonneg X hXd p profile bounds
  have hetaAcc := nondead_new_menu_eta_acceptance v hv X hXd hXe hmax p profile data hXiEta
  have hwNotE : ¬ AcceptsThree v data.w E Z D E := by
    intro hacc
    have hxd := goods_ne_of_distinct_bundles X hXd profile.ac
      (show profile.x ∈ X profile.a by simp [profile.bundle_a])
      (show profile.d ∈ X profile.c by simp [profile.bundle_c])
    have htest := hacc D (Or.inr (Or.inl rfl)) profile.x (by simp [D])
    change value v data.w (({profile.x, profile.d} : Finset Good).erase profile.x) ≤ value v data.w E at htest
    rw [erase_first_of_pair profile.x profile.d hxd, value_singleton] at htest
    exact (not_lt_of_ge htest) (nondead_marked_y_e_below_d v hv X hXd hXe hmax p profile data menu)
  rcases accepts_one_of_three v hnonneg data.w Z D E with hwZ | hwD | hwE
  · have hparts' : Z ∪ E ∪ D = profile.core := by
      calc
        Z ∪ E ∪ D = Z ∪ D ∪ E := by ac_rfl
        _ = profile.core := hparts
    exact hnone (two_reachable_safe_menu_completion v hnonneg X hXd hXe p profile data.source_c
      data.w i data.path_a.reachable hex.1 hex.2.1 Z E D hZE hZD hDE.symm hparts'
      hZ hEsafe hDsafe hwZ.swap_last
      (accepts_three_of_old_floor v _ Z E D E hZ hEsafe hDsafe i hgain.le) hcAcc.swap_last)
  · have hparts' : D ∪ E ∪ Z = profile.core := by
      calc
        D ∪ E ∪ Z = Z ∪ D ∪ E := by ac_rfl
        _ = profile.core := hparts
    exact hnone (three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
      data.w i data.eta data.path_a.reachable hex.1 data.path_c.reachable hex.2.1 data.not_c_w hex.2.2
      D E Z hDE hZD.symm hZE.symm hparts' hDsafe hEsafe hZ hwD.rotate_right.rotate_right
      (accepts_three_of_old_floor v _ D E Z E hDsafe hEsafe hZ i hgain.le)
      hetaAcc.rotate_right.rotate_right)
  · exact hwNotE hwE

theorem ThreePairProfile.nondead_final_menu_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (hXd : DisjointBundles X) :
    Disjoint (X profile.a) (insert profile.e (X profile.b)) ∧
    Disjoint (X profile.a) ({p, profile.d} : Finset Good) ∧
    Disjoint (insert profile.e (X profile.b)) ({p, profile.d} : Finset Good) ∧
    X profile.a ∪ insert profile.e (X profile.b) ∪ {p, profile.d} = profile.core := by
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro g hgA hgS
    rcases Finset.mem_insert.mp hgS with hge | hgB
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hgA heC
    · exact Finset.disjoint_left.mp (hXd profile.ab) hgA hgB
  · apply Finset.disjoint_left.mpr
    intro g hgA hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgP
    rcases hgP with hgp | hgd
    · subst g
      exact profile.free profile.a hgA
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hgA hdC
  · apply Finset.disjoint_left.mpr
    intro g hgS hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgP
    rcases Finset.mem_insert.mp hgS with hge | hgB
    · subst g
      rcases hgP with hep | hed
      · exact profile.free profile.c
          (Eq.mp (congrArg (fun z : Good => z ∈ X profile.c) hep) heC)
      · exact profile.pair_c_ne hed.symm
    · rcases hgP with hgp | hgd
      · subst g
        exact profile.free profile.b hgB
      · subst g
        exact Finset.disjoint_left.mp (hXd profile.bc) hgB hdC
  · ext g
    simp only [ThreePairProfile.core, profile.bundle_a, profile.bundle_b,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- Once the two e-spokes are globally unpreferred, B+e is globally safe
and the c-path can end in p-d. Eta's earlier derived pool bounds protect
its actual row, even if it receives less utility than before. -/
theorem nondead_final_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < data.eta)
    (hYE : ∀ i, value v i {profile.y, profile.e} ≤ value v i (X i))
    (hBE : ∀ i, value v i {profile.beta, profile.e} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hye := goods_ne_of_distinct_bundles X hXd profile.bc hyB heC
  have hbe := goods_ne_of_distinct_bundles X hXd profile.bc hbB heC
  let S : Finset Good := insert profile.e (X profile.b)
  have hS : DeletionSafe v (fun i => value v i (X i)) S := by
    change DeletionSafe v (fun i => value v i (X i)) (insert profile.e (X profile.b))
    rw [profile.bundle_b]
    apply triple_safe v (fun i => value v i (X i)) profile.e profile.y profile.beta
      hye.symm hbe.symm profile.pair_b_ne
    · intro i
      simpa only [Finset.pair_comm profile.e profile.y] using hYE i
    · intro i
      simpa only [Finset.pair_comm profile.e profile.beta] using hBE i
    · intro i
      simpa only [profile.bundle_b] using le_of_not_gt (data.source_b i)
  have hA := old_bundle_safe v X hXe profile.a
  have hP := profile.core_pair_safe v hv hXd hXe hmax p profile.d
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  obtain ⟨hAS, hAP, hSP, hparts⟩ := profile.nondead_final_menu_geometry hXd
  have hpP : v data.eta p ≤ value v data.eta {p, profile.d} :=
    individual_le_pair_left v hnonneg data.eta p profile.d
  have hlow := nondead_eta_allocated_below_pool v hv X hXd hXe hmax p profile data horder
  have hYB := nondead_eta_bottom_pair_bound v hv X hXd hXe hmax p profile data horder
    profile.beta (by simp [ThreePairProfile.markedBottoms])
  have hYEeta := nondead_eta_bottom_pair_bound v hv X hXd hXe hmax p profile data horder
    profile.e (by simp [ThreePairProfile.markedBottoms])
  have hBEle : value v data.eta {profile.beta, profile.e} ≤ value v data.eta {profile.y, profile.e} := by
    have hBEeq : value v data.eta {profile.beta, profile.e} = v data.eta profile.beta + v data.eta profile.e := by
      simp [value, hbe]
    have hYEeq : value v data.eta {profile.y, profile.e} = v data.eta profile.y + v data.eta profile.e := by
      simp [value, hye]
    rw [hBEeq, hYEeq]
    linarith [data.favourite_eta profile.beta (by simp [ThreePairProfile.allocatedCore])]
  have hetaAcc : AcceptsThree v data.eta {p, profile.d} (X profile.a) S {p, profile.d} := by
    intro U hU g hg
    rcases hU with hU | hU | hU
    · subst U
      rw [profile.bundle_a] at hg ⊢
      exact pair_deletion_bound_at_observer v data.eta profile.x profile.alpha _
        (value_nonnegative v hnonneg _ _)
        ((hlow profile.x (by simp [ThreePairProfile.allocatedCore])).le.trans hpP)
        ((hlow profile.alpha (by simp [ThreePairProfile.allocatedCore])).le.trans hpP) g hg
    · subst U
      have hSeq : S = {profile.e, profile.y, profile.beta} := by change insert profile.e (X profile.b) = _; rw [profile.bundle_b]
      rw [hSeq] at hg ⊢
      exact triple_deletion_bound_at_observer v data.eta profile.e profile.y profile.beta
        (value v data.eta {p, profile.d}) hye.symm hbe.symm profile.pair_b_ne
        (by simpa only [Finset.pair_comm profile.e profile.y] using hYEeta.le.trans hpP)
        (by simpa only [Finset.pair_comm profile.e profile.beta] using hBEle.trans (hYEeta.le.trans hpP))
        (hYB.le.trans hpP) g hg
    · subst U
      exact value_mono v hnonneg data.eta (Finset.erase_subset _ _)
  have hbFloor : value v profile.b (X profile.b) ≤ value v profile.b S :=
    value_mono v hnonneg profile.b (Finset.subset_insert _ _)
  have hnotAB : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.b := by
    intro hpath
    exact profile.ab (source_reachable_eq profile.b data.source_b hpath)
  have hnotCA : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.a := by
    intro hpath
    exact profile.ac.symm (source_reachable_eq profile.a data.source_a hpath)
  have hnotCB : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.b := by
    intro hpath
    exact profile.bc.symm (source_reachable_eq profile.b data.source_b hpath)
  exact three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
    profile.a profile.b data.eta Relation.ReflTransGen.refl Relation.ReflTransGen.refl data.path_c.reachable
    hnotAB hnotCA hnotCB (X profile.a) S {p, profile.d} hAS hAP hSP hparts hA hS hP
    (accepts_three_of_old_floor v _ (X profile.a) S {p, profile.d} (X profile.a) hA hS hP profile.a le_rfl)
    (accepts_three_of_old_floor v _ (X profile.a) S {p, profile.d} S hA hS hP profile.b hbFloor) hetaAcc

/-- The full nondead marked configuration has a complete physical EFX
allocation. All source thresholds, regional exclusions, and menu exits
are derived here from the concrete named data. -/
theorem nondead_marked_data_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have menu := nondead_original_menu v hv X hXd hXe hmax p profile data hnone
  have hXiEta := nondead_xi_lt_eta v hv X hXd hXe hmax p profile data menu
  have hEtaC := nondead_eta_le_c v hv hgeneric X hXd hXe hmax p profile data hnone
  have hXiC := hXiEta.trans_le hEtaC
  have bounds := nondead_source_bounds v hv X hXd hXe hmax p profile data hXiC
  have hZ := nondead_new_triple_safe v hv hgeneric X hXd hXe hmax p profile data menu hnone
  have hYE := nondead_y_e_unpreferred v hv X hXd hXe hmax p profile data menu hXiEta hXiC bounds hZ hnone
  have hBE := (nondead_spoke_regions v hv X hXd hXe hmax p profile data hXiC bounds).1
  exact hnone (nondead_final_menu_completion v hv X hXd hXe hmax p profile data hXiEta hYE hBE)

theorem marked_nondead_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcLive : ¬ DeadSource v X p profile profile.c) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  obtain ⟨q, _, _, _, _, ⟨data⟩⟩ := exists_nondead_marked_data v hv hgeneric X hXd hXe hmax p
    profile hSources hnone hmark hcLive
  exact hnone (nondead_marked_data_completion v hv hgeneric X hXd hXe hmax p q data)

end EFXExcessFour

#print axioms EFXExcessFour.nondead_y_e_unpreferred
#print axioms EFXExcessFour.nondead_marked_data_completion
#print axioms EFXExcessFour.marked_nondead_completion
