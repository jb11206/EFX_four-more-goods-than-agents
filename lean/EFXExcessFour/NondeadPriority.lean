module

public import EFXExcessFour.NondeadMenu

/-! Actual partial exchanges governing the two active endpoint priorities. -/

@[expose] public section

namespace EFXExcessFour

/-- If eta preceded xi, any admissible replacement pair at xi which
covers every allocated individual must lie strictly below the free good.
Otherwise eta and the marked predecessor protect both possible losses. -/
theorem nondead_late_xi_three_path_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.eta < data.xi)
    (D : Finset Good) (hDcard : D.card ≤ 2) (hDcore : D ⊆ profile.core)
    (hCD : Disjoint (X profile.c) D) (hPD : Disjoint ({p, profile.y} : Finset Good) D)
    (hallocated : ∀ g ∈ profile.allocatedCore, v data.xi g ≤ value v data.xi D) :
    value v data.xi D < v data.xi p := by
  by_contra hbad
  have hpD : v data.xi p ≤ value v data.xi D := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have hPcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hCcard : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    exact Finset.card_le_two
  have hPcard : ({p, profile.y} : Finset Good).card ≤ 2 := Finset.card_le_two
  have hsafeD : DeletionSafe v (fun i => value v i (X i)) D := by
    intro i g hg
    exact deletion_bound_card_le_two v i D _ (value_nonnegative v hnonneg i (X i)) hDcard
      (fun z hz => profile.core_individual_bound v hv hXd hXe hmax i z (hDcore hz)) g hg
  have hsafeP := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hsafeC := old_bundle_safe v X hXe profile.c
  have hwCore : ∀ g ∈ profile.core, v data.w g ≤ value v data.w (X profile.c) := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile data.source_a
      data.path_a data.earlier data.earlier_mem data.earlier_lt profile.d data.favourite_w).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core data.w profile.d hcover
      (X profile.c) (by simp [profile.bundle_c])
  have hxiCore : ∀ g ∈ profile.core, v data.xi g ≤ value v data.xi D := by
    intro g hg
    rw [profile.core_eq_insert_allocatedCore] at hg
    rcases Finset.mem_insert.mp hg with hg | hg
    · subst g
      exact hpD
    · exact hallocated g hg
  have hetaCore : ∀ g ∈ profile.core, v data.eta g ≤ value v data.eta {p, profile.y} := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax data.eta g hg).trans data.gain_eta.le
  have ha := accepts_three_of_core_coverage v hnonneg data.w profile.core (X profile.c)
    (X profile.c) {p, profile.y} D hwCore hCcard hPcard hDcard profile.pair_c_subset_core hPcore hDcore
  have hb := accepts_three_of_core_coverage v hnonneg data.eta profile.core {p, profile.y}
    (X profile.c) {p, profile.y} D hetaCore hCcard hPcard hDcard profile.pair_c_subset_core hPcore hDcore
  have hc := accepts_three_of_core_coverage v hnonneg data.xi profile.core D
    (X profile.c) {p, profile.y} D hxiCore hCcard hPcard hDcard profile.pair_c_subset_core hPcore hDcore
  have hstock : X profile.c ∪ {p, profile.y} ∪ D ⊆ profile.swapBC.core := by
    rw [profile.core_swapBC_eq]
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact profile.pair_c_subset_core hg
      · exact hPcore hg
    · exact hDcore hg
  have hCP : Disjoint (X profile.c) ({p, profile.y} : Finset Good) :=
    (profile.fork_disjoint hXd).2.2.symm
  exact three_path_menu_marked_other_loss_contradiction v hnonneg X hXd hXe hmax p profile.swapBC
    data.w data.eta data.xi data.earlier data.left data.right data.middle data.path_a data.path_c data.path_b
    data.disjoint_ac data.disjoint_ab (fun i hiC hiB => data.disjoint_bc i hiB hiC)
    data.earlier_mem data.earlier_lt horder (X profile.c) {p, profile.y} D hCP hCD hPD hstock
    hsafeC hsafeP hsafeD ha hb hc data.gain_eta

/-- The same priority test may retain A directly and shift only the b,c
paths, allowing xi's proposed pair to use a favourite lying in C. -/
theorem nondead_late_xi_two_path_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.eta < data.xi)
    (D : Finset Good) (hDcard : D.card ≤ 2) (hDcore : D ⊆ profile.core)
    (hAD : Disjoint (X profile.a) D) (hDP : Disjoint D ({p, profile.y} : Finset Good))
    (hallocated : ∀ g ∈ profile.allocatedCore, v data.xi g ≤ value v data.xi D) :
    value v data.xi D < v data.xi p := by
  by_contra hbad
  have hpD : v data.xi p ≤ value v data.xi D := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have hPcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hAcard : (X profile.a).card ≤ 2 := by rw [profile.bundle_a]; exact Finset.card_le_two
  have hPcard : ({p, profile.y} : Finset Good).card ≤ 2 := Finset.card_le_two
  have hsafeD : DeletionSafe v (fun i => value v i (X i)) D := by
    intro i g hg
    exact deletion_bound_card_le_two v i D _ (value_nonnegative v hnonneg i (X i)) hDcard
      (fun z hz => profile.core_individual_bound v hv hXd hXe hmax i z (hDcore hz)) g hg
  have hsafeP := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hsafeA := old_bundle_safe v X hXe profile.a
  have hxiCore : ∀ g ∈ profile.core, v data.xi g ≤ value v data.xi D := by
    intro g hg
    rw [profile.core_eq_insert_allocatedCore] at hg
    rcases Finset.mem_insert.mp hg with hg | hg
    · subst g
      exact hpD
    · exact hallocated g hg
  have hetaCore : ∀ g ∈ profile.core, v data.eta g ≤ value v data.eta {p, profile.y} := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax data.eta g hg).trans data.gain_eta.le
  have ha := accepts_three_of_core_coverage v hnonneg profile.a profile.core (X profile.a)
    (X profile.a) D {p, profile.y} (profile.core_individual_bound v hv hXd hXe hmax profile.a)
    hAcard hDcard hPcard profile.pair_a_subset_core hDcore hPcore
  have hb := accepts_three_of_core_coverage v hnonneg data.xi profile.core D
    (X profile.a) D {p, profile.y} hxiCore hAcard hDcard hPcard profile.pair_a_subset_core hDcore hPcore
  have hc := accepts_three_of_core_coverage v hnonneg data.eta profile.core {p, profile.y}
    (X profile.a) D {p, profile.y} hetaCore hAcard hDcard hPcard profile.pair_a_subset_core hDcore hPcore
  have hstock : X profile.a ∪ D ∪ {p, profile.y} ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact profile.pair_a_subset_core hg
      · exact hDcore hg
    · exact hPcore hg
  have hAP : Disjoint (X profile.a) ({p, profile.y} : Finset Good) :=
    Disjoint.mono_left Finset.subset_union_left (profile.fork_disjoint hXd).1
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    profile.a data.xi data.eta [profile.a] data.middle data.right (SimpleDirectedPath.single profile.a)
    data.path_b data.path_c _ _ data.disjoint_bc (X profile.a) D {p, profile.y} hAD hAP hDP hstock
    hsafeA hsafeD hsafeP ha hb hc data.eta (fun _ => le_rfl)
    (fun hlt => False.elim ((lt_asymm horder) hlt)) (fun _ => data.gain_eta.le)
    (Or.inr (Or.inr (Or.inl ⟨rfl, data.gain_eta⟩)))
  · intro i hiA hiB
    have hia := List.mem_singleton.mp hiA
    subst i
    exact simple_path_avoids_unreachable data.path_b data.not_a_xi hiB
  · intro i hiA hiC
    have hia := List.mem_singleton.mp hiA
    subst i
    exact simple_path_avoids_unreachable data.path_c data.not_a_eta hiC

/-- The original menu and the two families of actual priority tests force
xi to precede eta. Both possible locations of xi's allocated favourite
are exhausted; no favourite-in-A assumption is made. -/
theorem nondead_xi_lt_eta
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data) : data.xi < data.eta := by
  classical
  by_contra hnot
  have hne : data.xi ≠ data.eta := by
    intro heq
    exact data.not_b_eta (heq ▸ data.path_b.reachable)
  have horder : data.eta < data.xi := by omega
  have hnonneg := positive_nonnegative v hv
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hTcore : profile.forkTriple ⊆ profile.core := by
    intro g hg
    rw [← profile.fork_partition]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hAsub : X profile.a ⊆ profile.forkTriple := Finset.subset_union_left
  have hXBsub : ({profile.x, profile.beta} : Finset Good) ⊆ profile.forkTriple := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact Finset.mem_union_left _ hxA
    · subst g
      exact Finset.mem_union_right _ (by simp)
  have hAcard : (X profile.a).card ≤ 2 := by rw [profile.bundle_a]; exact Finset.card_le_two
  have testThree (D : Finset Good) (hcard : D.card ≤ 2) (hsub : D ⊆ profile.forkTriple)
      (hcover : ∀ g ∈ profile.allocatedCore, v data.xi g ≤ value v data.xi D) :
      value v data.xi D < v data.xi p := by
    exact nondead_late_xi_three_path_bound v hv X hXd hXe hmax p profile data horder D hcard
      (hsub.trans hTcore) (Disjoint.mono_right hsub (profile.fork_disjoint hXd).2.1.symm)
      (Disjoint.mono_right hsub (profile.fork_disjoint hXd).1.symm) hcover
  have hpP : v data.xi p ≤ value v data.xi {p, profile.y} :=
    individual_le_pair_left v hnonneg data.xi p profile.y
  have hyP : v data.xi profile.y ≤ value v data.xi {p, profile.y} := by
    simpa only [Finset.pair_comm profile.y p] using
      individual_le_pair_left v hnonneg data.xi profile.y p
  have hXBsum : value v data.xi {profile.x, profile.beta} =
      v data.xi profile.x + v data.xi profile.beta := by simp [value, hxb]
  have hABsum : value v data.xi {profile.alpha, profile.beta} =
      v data.xi profile.alpha + v data.xi profile.beta := by simp [value, hab]
  by_cases hFavX : ∀ g ∈ profile.allocatedCore, v data.xi g ≤ v data.xi profile.x
  · have hAcov := marked_endpoint_bundle_coverage v hnonneg profile.allocatedCore data.xi
      profile.x hFavX (X profile.a) hxA
    have hXBcov := marked_endpoint_bundle_coverage v hnonneg profile.allocatedCore data.xi
      profile.x hFavX {profile.x, profile.beta} (by simp)
    have hA := testThree (X profile.a) hAcard hAsub hAcov
    have hXB := testThree {profile.x, profile.beta} Finset.card_le_two hXBsub hXBcov
    have hABle : value v data.xi {profile.alpha, profile.beta} ≤
        value v data.xi {profile.x, profile.beta} := by
      rw [hXBsum, hABsum]
      linarith [data.favourite_xi_a profile.alpha haA]
    have hxAValue : v data.xi profile.x ≤ value v data.xi (X profile.a) := by
      simpa only [value_singleton] using value_mono v hnonneg data.xi (Finset.singleton_subset_iff.mpr hxA)
    have hdP : v data.xi profile.d ≤ value v data.xi {p, profile.y} :=
      (hFavX profile.d (by simp [ThreePairProfile.allocatedCore])).trans
        (hxAValue.trans (hA.le.trans hpP))
    have heP : v data.xi profile.e ≤ value v data.xi {p, profile.y} :=
      (hFavX profile.e (by simp [ThreePairProfile.allocatedCore])).trans
        (hxAValue.trans (hA.le.trans hpP))
    exact menu.xi_rejects_p (accepts_fork_menu_from_bounds v hnonneg X hXd p profile data.xi
      {p, profile.y} (hA.le.trans hpP) (hXB.le.trans hpP) (hABle.trans (hXB.le.trans hpP))
      hpP hyP hdP heP)
  · have hactive : CoreActive v X p profile data.xi :=
      ⟨profile.x, by simp [ThreePairProfile.allocatedCore], data.gain_xi⟩
    obtain ⟨f, hfCore, hFav, hgainF⟩ := coreActive_exists_favorite v X p profile data.xi hactive
    have hfC : f ∈ X profile.c := by
      obtain ⟨s, hs, hfs⟩ := (profile.mem_allocatedCore_iff f).mp hfCore
      rcases (profile.mem_pairOwners s).mp hs with hs | hs | hs
      · subst s
        apply False.elim
        apply hFavX
        intro g hg
        exact (hFav g hg).trans (data.favourite_xi_a f hfs)
      · subst s
        exact False.elim (profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b (by simp)
          ⟨data.xi, f, data.path_b.reachable, hfs, hgainF⟩)
      · subst s
        exact hfs
    let R : Finset Good := X profile.c ∪ {profile.beta}
    have hRcore : R ⊆ profile.core := by
      intro g hg
      rcases Finset.mem_union.mp hg with hgC | hgb
      · exact profile.pair_c_subset_core hgC
      · have hgb' := Finset.mem_singleton.mp hgb
        subst g
        exact profile.pair_b_subset_core hbB
    have hAR : Disjoint (X profile.a) R := by
      apply Finset.disjoint_union_right.mpr
      refine ⟨hXd profile.ac, ?_⟩
      apply Finset.disjoint_singleton_right.mpr
      intro hbA
      exact Finset.disjoint_left.mp (hXd profile.ab) hbA hbB
    have hRP : Disjoint R ({p, profile.y} : Finset Good) := by
      apply Finset.disjoint_union_left.mpr
      refine ⟨(profile.fork_disjoint hXd).2.2.symm, ?_⟩
      apply Disjoint.mono_left (show ({profile.beta} : Finset Good) ⊆ profile.forkTriple from
        Finset.subset_union_right)
      exact (profile.fork_disjoint hXd).1
    have testTwo (D : Finset Good) (hcard : D.card ≤ 2) (hsub : D ⊆ R) (hfD : f ∈ D) :
        value v data.xi D < v data.xi p := by
      exact nondead_late_xi_two_path_bound v hv X hXd hXe hmax p profile data horder D hcard
        (hsub.trans hRcore) (Disjoint.mono_right hsub hAR) (Disjoint.mono_left hsub hRP)
        (marked_endpoint_bundle_coverage v hnonneg profile.allocatedCore data.xi f hFav D hfD)
    have hCcard : (X profile.c).card ≤ 2 := by rw [profile.bundle_c]; exact Finset.card_le_two
    have hC := testTwo (X profile.c) hCcard Finset.subset_union_left hfC
    have hFBsub : ({f, profile.beta} : Finset Good) ⊆ R := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        exact Finset.mem_union_left _ hfC
      · subst g
        exact Finset.mem_union_right _ (by simp)
    have hFB := testTwo {f, profile.beta} Finset.card_le_two hFBsub (by simp)
    have hfCValue : v data.xi f ≤ value v data.xi (X profile.c) := by
      simpa only [value_singleton] using value_mono v hnonneg data.xi (Finset.singleton_subset_iff.mpr hfC)
    have hAllBelowP : ∀ g ∈ profile.allocatedCore, v data.xi g < v data.xi p := by
      intro g hg
      exact ((hFav g hg).trans hfCValue).trans_lt hC
    have hfb := (goods_ne_of_distinct_bundles X hXd profile.bc hbB hfC).symm
    have hFBsum : value v data.xi {f, profile.beta} = v data.xi f + v data.xi profile.beta := by
      simp [value, hfb]
    have hXBbelow : value v data.xi {profile.x, profile.beta} < v data.xi p := by
      have hxF := hFav profile.x (by simp [ThreePairProfile.allocatedCore])
      rw [hXBsum]
      rw [hFBsum] at hFB
      linarith
    have hABbelow : value v data.xi {profile.alpha, profile.beta} < v data.xi p := by
      have haF := hFav profile.alpha (by simp [ThreePairProfile.allocatedCore])
      rw [hABsum]
      rw [hFBsum] at hFB
      linarith
    have hLargeA : value v data.xi {p, profile.y} < value v data.xi (X profile.a) := by
      by_contra hbad
      have hAle := le_of_not_gt hbad
      exact menu.xi_rejects_p (accepts_fork_menu_from_bounds v hnonneg X hXd p profile data.xi
        {p, profile.y} hAle (hXBbelow.le.trans hpP) (hABbelow.le.trans hpP) hpP hyP
        ((hAllBelowP profile.d (by simp [ThreePairProfile.allocatedCore])).le.trans hpP)
        ((hAllBelowP profile.e (by simp [ThreePairProfile.allocatedCore])).le.trans hpP))
    have hAcov : ∀ g ∈ profile.allocatedCore, v data.xi g ≤ value v data.xi (X profile.a) := by
      intro g hg
      exact (hAllBelowP g hg).le.trans (hpP.trans hLargeA.le)
    have hA := testThree (X profile.a) hAcard hAsub hAcov
    exact (not_lt_of_ge (hpP.trans hLargeA.le)) hA

end EFXExcessFour

#print axioms EFXExcessFour.nondead_late_xi_three_path_bound
#print axioms EFXExcessFour.nondead_late_xi_two_path_bound
#print axioms EFXExcessFour.nondead_xi_lt_eta
