module

public import EFXExcessFour.NondeadMarked

/-! The actual complete exits of the original nondead marked menu. -/

@[expose] public section

namespace EFXExcessFour

structure NondeadOriginalMenu
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) : Prop where
  safe_triple : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple
  unsafe_opposite : ¬ DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b))
  xi_accepts : AcceptsThree v data.xi profile.forkTriple profile.forkTriple {p, profile.y} (X profile.c)
  xi_rejects_p : ¬ AcceptsThree v data.xi {p, profile.y} profile.forkTriple {p, profile.y} (X profile.c)
  xi_rejects_c : ¬ AcceptsThree v data.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c)
  w_accepts : AcceptsThree v data.w profile.forkTriple profile.forkTriple {p, profile.y} (X profile.c)
  w_rejects_p : ¬ AcceptsThree v data.w {p, profile.y} profile.forkTriple {p, profile.y} (X profile.c)
  w_rejects_c : ¬ AcceptsThree v data.w (X profile.c) profile.forkTriple {p, profile.y} (X profile.c)

theorem nondead_original_menu
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    NondeadOriginalMenu v X p profile data := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hT, hNotT'⟩ := marked_cycle_safe_triple v hv X hXd hXe hmax p profile data.sources
    hnone data.mark data.xi data.eta data.path_b.reachable data.path_c.reachable data.gain_xi data.gain_eta
  let T := profile.forkTriple
  let P : Finset Good := {p, profile.y}
  have hP : DeletionSafe v (fun i => value v i (X i)) P :=
    profile.core_pair_safe v hv hXd hXe hmax p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hC := old_bundle_safe v X hXe profile.c
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hparts := profile.fork_partition
  have haFloor : value v profile.a (X profile.a) ≤ value v profile.a T :=
    value_mono v hnonneg profile.a Finset.subset_union_left
  have hnotCA : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.a := by
    intro hpath
    exact profile.ac.symm (source_reachable_eq profile.a data.source_a hpath)
  have hxiRejectP : ¬ AcceptsThree v data.xi P T P (X profile.c) := by
    intro hacc
    exact hnone (two_reachable_safe_menu_completion v hnonneg X hXd hXe p profile data.source_c
      profile.a data.xi Relation.ReflTransGen.refl data.path_b.reachable data.not_a_xi
      T P (X profile.c) hTP hTC hPC hparts hT hP hC
      (accepts_three_of_old_floor v _ T P (X profile.c) T hT hP hC profile.a haFloor) hacc
      (accepts_three_of_old_floor v _ T P (X profile.c) (X profile.c) hT hP hC profile.c le_rfl))
  have hxiRejectC : ¬ AcceptsThree v data.xi (X profile.c) T P (X profile.c) := by
    intro hacc
    have hparts' : T ∪ X profile.c ∪ P = profile.core := by
      calc
        T ∪ X profile.c ∪ P = T ∪ P ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    exact hnone (three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
      profile.a data.xi data.eta Relation.ReflTransGen.refl data.path_b.reachable data.path_c.reachable
      data.not_a_xi hnotCA data.not_c_xi T (X profile.c) P hTC hTP hPC.symm hparts' hT hC hP
      (accepts_three_of_old_floor v _ T (X profile.c) P T hT hC hP profile.a haFloor)
      hacc.swap_last
      (accepts_three_of_old_floor v _ T (X profile.c) P P hT hC hP data.eta data.gain_eta.le))
  have hxiAcceptT : AcceptsThree v data.xi T T P (X profile.c) := by
    rcases accepts_one_of_three v hnonneg data.xi T P (X profile.c) with h | h | h
    · exact h
    · exact False.elim (hxiRejectP h)
    · exact False.elim (hxiRejectC h)
  have hwRejectP : ¬ AcceptsThree v data.w P T P (X profile.c) := by
    intro hacc
    have hparts' : P ∪ T ∪ X profile.c = profile.core := by
      calc
        P ∪ T ∪ X profile.c = T ∪ P ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    exact hnone (two_reachable_safe_menu_completion v hnonneg X hXd hXe p profile data.source_c
      data.w data.xi data.path_a.reachable data.path_b.reachable data.not_a_xi
      P T (X profile.c) hTP.symm hPC hTC hparts' hP hT hC hacc.swap_first hxiAcceptT.swap_first
      (accepts_three_of_old_floor v _ P T (X profile.c) (X profile.c) hP hT hC profile.c le_rfl))
  have hwRejectC : ¬ AcceptsThree v data.w (X profile.c) T P (X profile.c) := by
    intro hacc
    have hparts' : X profile.c ∪ T ∪ P = profile.core := by
      calc
        X profile.c ∪ T ∪ P = T ∪ P ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    exact hnone (three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
      data.w data.xi data.eta data.path_a.reachable data.path_b.reachable data.path_c.reachable
      data.not_a_xi data.not_c_w data.not_c_xi (X profile.c) T P hTC.symm hPC.symm hTP
      hparts' hC hT hP hacc.rotate_right hxiAcceptT.rotate_right
      (accepts_three_of_old_floor v _ (X profile.c) T P P hC hT hP data.eta data.gain_eta.le))
  have hwAcceptT : AcceptsThree v data.w T T P (X profile.c) := by
    rcases accepts_one_of_three v hnonneg data.w T P (X profile.c) with h | h | h
    · exact h
    · exact False.elim (hwRejectP h)
    · exact False.elim (hwRejectC h)
  exact ⟨hT, hNotT', hxiAcceptT, hxiRejectP, hxiRejectC, hwAcceptT, hwRejectP, hwRejectC⟩

/-- The c-path's own source cannot precede its favourite-target endpoint,
since that would create a second marked ordered edge. -/
theorem nondead_eta_le_c
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    data.eta ≤ profile.c := by
  apply le_of_not_gt
  intro hlt
  have hsecond : MarkedSourceEdge v X p profile profile.c profile.b :=
    ⟨data.eta, profile.y, data.right, data.path_c, by simp [profile.bundle_b],
      data.favourite_eta, data.gain_eta, profile.c, data.path_c.start_mem, hlt⟩
  have heq := markedSourceEdge_unique v hv hgeneric X hXd hXe hmax p profile data.sources hnone
    profile.a profile.c profile.c profile.b (by simp) (by simp) (by simp) (by simp) data.mark hsecond
  exact profile.ac heq.1

/-- The unsafe opposite triple has an actual preferred alpha-y deletion,
whose observer has exclusive b-ancestry. -/
theorem nondead_preferred_cross_observer
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data) :
    ∃ t, Relation.ReflTransGen (Envy v X) profile.b t ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.a t ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.c t ∧
      value v t (X t) < value v t {profile.alpha, profile.y} := by
  classical
  have hAlpha := marked_alpha_cross_bound_general v hv X hXd hXe hmax p profile data.sources
    data.mark data.xi data.path_b.reachable data.gain_xi
  have hBeta := marked_beta_cross_bound_outside_first v hv X hXd hXe hmax p profile data.source_a
    data.mark data.eta data.path_c.reachable data.gain_eta
  have hAlphaBeta : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i) := by
    intro i
    by_cases hiA : Relation.ReflTransGen (Envy v X) profile.a i
    · exact hAlpha i (Or.inl hiA) profile.beta (by simp [profile.bundle_b])
    · rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hi | hi | hi
      · exact False.elim (hiA hi)
      · have hbound := hBeta i hi hiA profile.alpha (by simp [profile.bundle_a])
        simpa only [Finset.pair_comm profile.alpha profile.beta] using hbound
      · exact hAlpha i (Or.inr hi) profile.beta (by simp [profile.bundle_b])
  have hex : ∃ t, value v t (X t) < value v t {profile.alpha, profile.y} := by
    by_contra hnone
    have hH : ∀ i, value v i {profile.y, profile.alpha} ≤ value v i (X i) := by
      intro i
      have hbound := le_of_not_gt (fun h => hnone ⟨i, h⟩)
      simpa only [Finset.pair_comm profile.y profile.alpha] using hbound
    have hAB : ∀ i, value v i {profile.beta, profile.alpha} ≤ value v i (X i) := by
      intro i
      simpa only [Finset.pair_comm profile.beta profile.alpha] using hAlphaBeta i
    exact menu.unsafe_opposite (source_cross_triple_safe v X hXd p profile.swapAB data.source_b hH hAB)
  obtain ⟨t, ht⟩ := hex
  have hEx := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile hAlpha
    t profile.y (by simp [profile.bundle_b]) ht
  exact ⟨t, hEx.1, hEx.2.1, hEx.2.2, ht⟩

/-- The seven numerical tail bounds of the original physical fork menu
suffice for an arbitrary actual bundle at the observer. -/
theorem accepts_fork_menu_from_bounds
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p) (i : Fin n) (D : Finset Good)
    (hA : value v i (X profile.a) ≤ value v i D)
    (hXB : value v i {profile.x, profile.beta} ≤ value v i D)
    (hAB : value v i {profile.alpha, profile.beta} ≤ value v i D)
    (hp : v i p ≤ value v i D) (hy : v i profile.y ≤ value v i D)
    (hd : v i profile.d ≤ value v i D) (he : v i profile.e ≤ value v i D) :
    AcceptsThree v i D profile.forkTriple {p, profile.y} (X profile.c) := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hzero := value_nonnegative v hv i D
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    have hT : profile.forkTriple = {profile.beta, profile.x, profile.alpha} := by
      rw [profile.forkTriple_eq_insert, profile.bundle_a]
    rw [hT] at hg ⊢
    exact triple_deletion_bound_at_observer v i profile.beta profile.x profile.alpha
      (value v i D) hxb.symm hab.symm profile.pair_a_ne
      (by simpa only [Finset.pair_comm profile.beta profile.x] using hXB)
      (by simpa only [Finset.pair_comm profile.beta profile.alpha] using hAB)
      (by simpa only [profile.bundle_a] using hA) g hg
  · subst S
    exact pair_deletion_bound_at_observer v i p profile.y (value v i D) hzero hp hy g hg
  · subst S
    rw [profile.bundle_c] at hg ⊢
    exact pair_deletion_bound_at_observer v i profile.d profile.e (value v i D) hzero hd he g hg

end EFXExcessFour

#print axioms EFXExcessFour.nondead_original_menu
#print axioms EFXExcessFour.nondead_eta_le_c
