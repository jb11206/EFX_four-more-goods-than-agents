module

public import EFXExcessFour.MarkedElimination
public import EFXExcessFour.ForkCompletion

/-!
# Physical pair exchanges with a protected marked endpoint

The marked row can receive the old target pair while two other actual
paths end in strictly preferred pairs. The proof checks all three rows
and the earlier improving participant in the original agent order.
-/

@[expose] public section

namespace EFXExcessFour

theorem small_core_deletion_safe
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (D : Finset Good) (hcard : D.card ≤ 2) (hsub : D ⊆ profile.core) :
    DeletionSafe v (fun i => value v i (X i)) D := by
  intro i g hg
  exact deletion_bound_card_le_two v i D _ (value_nonnegative v (positive_nonnegative v hv) i (X i))
    hcard (fun z hz => profile.core_individual_bound v hv hXd hXe hmax i z (hsub hz)) g hg

/-- The ordinary two-path residual comparison in the a-region, stated
for either actual good of the other source pair. -/
theorem ordinary_alpha_cross_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ j, ¬ Envy v X j profile.c)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hgain : value v xi (X xi) < value v xi {p, profile.x})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (z : Good) (hz : z ∈ X profile.b) :
    value v i {profile.alpha, z} ≤ value v i (X i) := by
  have hx : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have ha : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hsub : ({profile.alpha, z} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact Finset.mem_union_left _ ha
    · subst g
      exact Finset.mem_union_right _ hz
  have hcard : ({profile.alpha, z} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.alpha ({z} : Finset Good)
  have hxNot : profile.x ∉ ({profile.alpha, z} : Finset Good) := by
    intro hxD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
    rcases hxD with hxa | hxz
    · exact profile.pair_a_ne hxa
    · exact Finset.disjoint_left.mp (hXd profile.ab) hx (hxz.symm ▸ hz)
  exact regional_residual_pair_bound v hv X hXd hXe hmax p profile hcSource xi hxi
    profile.x hx hgain i hi {profile.alpha, z} hsub hcard hxNot

/-- A marked a-to-c row and two preferred disjoint core pairs give a
partial EFX improvement whenever the specified old paths are separate. -/
theorem marked_c_pair_exchange_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ j, ¬ Envy v X j profile.a)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (t i : Fin n)
    (ht : Relation.ReflTransGen (Envy v X) profile.b t)
    (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (htNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hBCsep : (¬ Relation.ReflTransGen (Envy v X) profile.c t) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.b i))
    (B C : Finset Good) (hBcard : B.card ≤ 2) (hCcard : C.card ≤ 2)
    (hBcore : B ⊆ profile.core) (hCcore : C ⊆ profile.core)
    (hCB : Disjoint (X profile.c) B) (hCC : Disjoint (X profile.c) C)
    (hBC : Disjoint B C)
    (hgainT : value v t (X t) < value v t B)
    (hgainI : value v i (X i) < value v i C) : False := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨w, f, left, pa, hf, hfavorite, hactiveW, earlier, hearlier, hpriority⟩ := hmark
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) ht
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hi
  have hwNotC : ¬ Relation.ReflTransGen (Envy v X) profile.c w := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
      ⟨w, f, hpath, hf, hactiveW⟩
  have hab : ∀ j, j ∈ left → j ∈ middle → False :=
    simple_paths_disjoint_of_unreachable pa pb htNotA
  have hac : ∀ j, j ∈ left → j ∈ right → False := by
    intro j hjL hjR
    exact simple_paths_disjoint_of_unreachable pc pa hwNotC j hjR hjL
  have hbc : ∀ j, j ∈ middle → j ∈ right → False := by
    rcases hBCsep with htNotC | hiNotB
    · intro j hjM hjR
      exact simple_paths_disjoint_of_unreachable pc pb htNotC j hjR hjM
    · exact simple_paths_disjoint_of_unreachable pb pc hiNotB
  have hstock : X profile.c ∪ B ∪ C ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact profile.pair_c_subset_core hg
      · exact hBcore hg
    · exact hCcore hg
  have hsafe : ∀ D : Finset Good, D.card ≤ 2 → D ⊆ profile.core →
      DeletionSafe v (fun j => value v j (X j)) D := by
    intro D hcard hsub j g hg
    exact deletion_bound_card_le_two v j D _ (value_nonnegative v hnonneg j (X j))
      hcard (fun z hz => profile.core_individual_bound v hv hXd hXe hmax j z (hsub hz)) g hg
  have hcardOldC : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({profile.e} : Finset Good)
  have hwCover : ∀ g ∈ profile.core, v w g ≤ value v w (X profile.c) := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile
      haSource pa earlier hearlier hpriority f hfavorite).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core w f hcover (X profile.c) hf
  have htCover : ∀ g ∈ profile.core, v t g ≤ value v t B := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax t g hg).trans hgainT.le
  have hiCover : ∀ g ∈ profile.core, v i g ≤ value v i C := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax i g hg).trans hgainI.le
  have ha := accepts_three_of_core_coverage v hnonneg w profile.core (X profile.c)
    (X profile.c) B C hwCover hcardOldC hBcard hCcard profile.pair_c_subset_core hBcore hCcore
  have hb := accepts_three_of_core_coverage v hnonneg t profile.core B
    (X profile.c) B C htCover hcardOldC hBcard hCcard profile.pair_c_subset_core hBcore hCcore
  have hc := accepts_three_of_core_coverage v hnonneg i profile.core C
    (X profile.c) B C hiCover hcardOldC hBcard hCcard profile.pair_c_subset_core hBcore hCcore
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    w t i left middle right pa pb pc hab hac hbc (X profile.c) B C hCB hCC hBC hstock
    (old_bundle_safe v X hXe profile.c) (hsafe B hBcard hBcore) (hsafe C hCcard hCcore)
    ha hb hc earlier (fun hwe => False.elim ((lt_asymm hpriority) hwe))
    (fun _ => hgainT.le) (fun _ => hgainI.le)
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hearlier, ne_of_lt hpriority⟩)))

/-- The third-region residual bound only needs exclusion of that region
from the specified active endpoint; it does not require global deadness. -/
theorem marked_third_region_residual_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ j, ¬ Envy v X j profile.a)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hxiNotC : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (g : Good) (hg : g ∈ X profile.a)
    (hgain : value v xi (X xi) < value v xi {p, g})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (D : Finset Good) (hDsub : D ⊆ X profile.a ∪ X profile.b)
    (hDcard : D.card ≤ 2) (hgNot : g ∉ D) : value v i D ≤ value v i (X i) := by
  by_contra hbad
  have hxiNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨xi, g, hpath, hg, hgain⟩
  have hpNot : p ∉ D := by
    intro hpD
    rcases Finset.mem_union.mp (hDsub hpD) with hpA | hpB
    · exact profile.free profile.a hpA
    · exact profile.free profile.b hpB
  have hQcore : ({p, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · subst z
      simp [ThreePairProfile.core]
    · subst z
      exact profile.pair_a_subset_core hg
  have hDcore : D ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp (hDsub hz) with hz | hz
    · exact profile.pair_a_subset_core hz
    · exact profile.pair_b_subset_core hz
  have hCQ : Disjoint (X profile.c) ({p, g} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hz | hz
    · subst z
      exact profile.free profile.c hzC
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ac) hg hzC
  have hCD : Disjoint (X profile.c) D := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzD
    rcases Finset.mem_union.mp (hDsub hzD) with hzA | hzB
    · exact Finset.disjoint_left.mp (hXd profile.ac) hzA hzC
    · exact Finset.disjoint_left.mp (hXd profile.bc) hzB hzC
  have hQD : Disjoint ({p, g} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hz | hz
    · subst z
      exact hpNot hzD
    · subst z
      exact hgNot hzD
  have hQcard : ({p, g} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le p ({g} : Finset Good)
  exact marked_c_pair_exchange_contradiction v hv X hXd hXe hmax p profile haSource hmark
    xi i hxi hi hxiNotA (Or.inl hxiNotC) {p, g} D hQcard hDcard hQcore hDcore hCQ hCD hQD hgain
    (lt_of_not_ge hbad)

/-- Complete a safe physical menu along three reachable old paths. The
stated ancestry exclusions give their actual vertex disjointness. -/
theorem three_reachable_safe_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n)
    (hra : Relation.ReflTransGen (Envy v X) profile.a ra)
    (hrb : Relation.ReflTransGen (Envy v X) profile.b rb)
    (hrc : Relation.ReflTransGen (Envy v X) profile.c rc)
    (hnotAB : ¬ Relation.ReflTransGen (Envy v X) profile.a rb)
    (hnotCA : ¬ Relation.ReflTransGen (Envy v X) profile.c ra)
    (hnotCB : ¬ Relation.ReflTransGen (Envy v X) profile.c rb)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (ha : AcceptsThree v ra A A B C) (hb : AcceptsThree v rb B A B C)
    (hc : AcceptsThree v rc C A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hra
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hrb
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hrc
  have hab := simple_paths_disjoint_of_unreachable pa pb hnotAB
  have hac : ∀ j, j ∈ left → j ∈ right → False := by
    intro j hjL hjR
    exact simple_paths_disjoint_of_unreachable pc pa hnotCA j hjR hjL
  have hbc : ∀ j, j ∈ middle → j ∈ right → False := by
    intro j hjM hjR
    exact simple_paths_disjoint_of_unreachable pc pb hnotCB j hjR hjM
  obtain ⟨Y, hYd, hYe, hYcomplete, _⟩ := three_path_menu_reassignment v hv X hXd hXe p profile
    ra rb rc left middle right pa pb pc hab hac hbc A B C hAB hAC hBC hpartition.le
    hA hB hC ha hb hc
  exact ⟨Y, hYd, hYcomplete hpartition, hYe⟩

/-- Two reachable paths can retain a direct third source even when that
source has another route to one of their endpoints. -/
theorem two_reachable_safe_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (ra rb : Fin n)
    (hra : Relation.ReflTransGen (Envy v X) profile.a ra)
    (hrb : Relation.ReflTransGen (Envy v X) profile.b rb)
    (hnotAB : ¬ Relation.ReflTransGen (Envy v X) profile.a rb)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (ha : AcceptsThree v ra A A B C) (hb : AcceptsThree v rb B A B C)
    (hc : AcceptsThree v profile.c C A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hra
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hrb
  have hca := simple_path_avoids_distinct_source pa hcSource profile.ac
  have hcb := simple_path_avoids_distinct_source pb hcSource profile.bc
  exact two_path_menu_completion v hv X hXd hXe p profile ra rb left middle pa pb
    (simple_paths_disjoint_of_unreachable pa pb hnotAB) hca hcb A B C hAB hAC hBC hpartition
    hA hB hC ha hb hc

theorem AcceptsThree.swap_outer {Agent Good : Type*} [DecidableEq Good]
    {v : Valuation Agent Good} {i : Agent} {D A B C : Finset Good}
    (h : AcceptsThree v i D A B C) : AcceptsThree v i D C B A := by
  apply accepts_three_reorder v i D A B C C B A h
  intro S hS
  rcases hS with hS | hS | hS
  · exact Or.inr (Or.inr hS)
  · exact Or.inr (Or.inl hS)
  · exact Or.inl hS

theorem AcceptsThree.rotate_right {Agent Good : Type*} [DecidableEq Good]
    {v : Valuation Agent Good} {i : Agent} {D A B C : Finset Good}
    (h : AcceptsThree v i D A B C) : AcceptsThree v i D C A B := by
  apply accepts_three_reorder v i D A B C C A B h
  intro S hS
  rcases hS with hS | hS | hS
  · exact Or.inr (Or.inr hS)
  · exact Or.inl hS
  · exact Or.inr (Or.inl hS)

theorem AcceptsThree.swap_last {Agent Good : Type*} [DecidableEq Good]
    {v : Valuation Agent Good} {i : Agent} {D A B C : Finset Good}
    (h : AcceptsThree v i D A B C) : AcceptsThree v i D A C B := by
  apply accepts_three_reorder v i D A B C A C B h
  intro S hS
  rcases hS with hS | hS | hS
  · exact Or.inl hS
  · exact Or.inr (Or.inr hS)
  · exact Or.inr (Or.inl hS)

theorem AcceptsThree.swap_first {Agent Good : Type*} [DecidableEq Good]
    {v : Valuation Agent Good} {i : Agent} {D A B C : Finset Good}
    (h : AcceptsThree v i D A B C) : AcceptsThree v i D B A C := by
  apply accepts_three_reorder v i D A B C B A C h
  intro S hS
  rcases hS with hS | hS | hS
  · exact Or.inr (Or.inl hS)
  · exact Or.inl hS
  · exact Or.inr (Or.inr hS)

/-- The a-path's earlier participant protects its terminal row, while
the strict b-row protects a possibly losing c-row that follows it. -/
theorem three_path_menu_marked_other_loss_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc earlier : Fin n) (left middle right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pb : SimpleDirectedPath (Envy v X) profile.b rb middle)
    (pc : SimpleDirectedPath (Envy v X) profile.c rc right)
    (hab : ∀ i, i ∈ left → i ∈ middle → False)
    (hac : ∀ i, i ∈ left → i ∈ right → False)
    (hbc : ∀ i, i ∈ middle → i ∈ right → False)
    (hearlier : earlier ∈ left) (hearlierRa : earlier < ra) (hrbRc : rb < rc)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (ha : AcceptsThree v ra A A B C) (hb : AcceptsThree v rb B A B C)
    (hc : AcceptsThree v rc C A B C)
    (hgainB : value v rb (X rb) < value v rb B) : False := by
  obtain ⟨Y, hYd, hYe, _, hYa, hYb, hYc, hfloor, hleft, _, _⟩ :=
    three_path_menu_reassignment v hv X hXd hXe p profile ra rb rc left middle right
      pa pb pc hab hac hbc A B C hAB hAC hBC hsubset hA hB hC ha hb hc
  have hgain : value v rb (X rb) < value v rb (Y rb) := by
    simpa only [hYb] using hgainB
  have heGain : value v earlier (X earlier) < value v earlier (Y earlier) :=
    hleft earlier hearlier (ne_of_lt hearlierRa)
  apply hmax Y hYd hYe
  apply lex_improves_of_protected_losses ⟨rb, hgain⟩
  intro i hloss
  by_cases hia : i = ra
  · subst i
    exact ⟨earlier, hearlierRa, heGain⟩
  · by_cases hib : i = rb
    · subst i
      exact False.elim ((not_lt_of_ge hgain.le) hloss)
    · by_cases hic : i = rc
      · subst i
        exact ⟨rb, hrbRc, hgain⟩
      · exact False.elim ((not_lt_of_ge (hfloor i hia hib hic)) hloss)

end EFXExcessFour

#print axioms EFXExcessFour.marked_c_pair_exchange_contradiction
