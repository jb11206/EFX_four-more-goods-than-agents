module

public import EFXExcessFour.MarkedSupport

/-!
# Excluding a reverse edge at a marked source edge

The marked path has an earlier improving participant. Its endpoint may lose
utility when taking the other source's pair, but the favourite comparison
protects every one-good deletion in that row. The two paths are proved
disjoint from the forbidden active return path.
-/

@[expose] public section

namespace EFXExcessFour

theorem deletion_bound_card_le_two {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (D : Finset Good) (bound : ℝ)
    (hzero : 0 ≤ bound) (hcard : D.card ≤ 2)
    (hitems : ∀ g ∈ D, v i g ≤ bound) (g : Good) (hg : g ∈ D) :
    value v i (D.erase g) ≤ bound := by
  have hsmall : (D.erase g).card ≤ 1 := by
    have hlt := Finset.card_erase_lt_of_mem hg
    omega
  by_cases hempty : (D.erase g).card = 0
  · have hset := Finset.card_eq_zero.mp hempty
    simpa only [hset, value_empty] using hzero
  · have hone : (D.erase g).card = 1 := by omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
    have hzD : z ∈ D := Finset.erase_subset g D (by simp [hz])
    simpa only [hz, value_singleton] using hitems z hzD

theorem accepts_three_of_core_coverage {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (core D A B C : Finset Good)
    (hcover : ∀ g ∈ core, v i g ≤ value v i D)
    (hAcard : A.card ≤ 2) (hBcard : B.card ≤ 2) (hCcard : C.card ≤ 2)
    (hAcore : A ⊆ core) (hBcore : B ⊆ core) (hCcore : C ⊆ core) :
    AcceptsThree v i D A B C := by
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact deletion_bound_card_le_two v i A _ (value_nonnegative v hv i D)
      hAcard (fun z hz => hcover z (hAcore hz)) g hg
  · subst S
    exact deletion_bound_card_le_two v i B _ (value_nonnegative v hv i D)
      hBcard (fun z hz => hcover z (hBcore hz)) g hg
  · subst S
    exact deletion_bound_card_le_two v i C _ (value_nonnegative v hv i D)
      hCcard (fun z hz => hcover z (hCcore hz)) g hg

/-- A marked a-to-b witness excludes an opposing b-to-a active witness.
Both witnesses carry actual simple old paths and actual physical goods. -/
theorem marked_reverse_edge_exclusion {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w t earlier : Fin n) (left right : List (Fin n))
    (leftPath : SimpleDirectedPath (Envy v X) profile.a w left)
    (rightPath : SimpleDirectedPath (Envy v X) profile.b t right)
    (hmark : earlier ∈ left) (hpriority : earlier < w)
    (f : Good) (hf : f ∈ X profile.b)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f)
    (hactiveW : value v w (X w) < value v w {p, f})
    (g : Good) (hg : g ∈ X profile.a)
    (hactiveT : value v t (X t) < value v t {p, g}) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hnot : ¬ Relation.ReflTransGen (Envy v X) profile.b w := by
    intro hpath
    apply source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
    exact ⟨w, f, hpath, hf, hactiveW⟩
  have hdisjoint : ∀ z, z ∈ left → z ∈ right → False := by
    intro z hzL hzR
    exact simple_paths_disjoint_of_unreachable rightPath leftPath hnot z hzR hzL
  have hcL : profile.c ∉ left := by
    intro hmem
    exact profile.ac (source_reachable_eq profile.c hcSource (leftPath.reaches_mem _ hmem))
  have hcR : profile.c ∉ right := by
    intro hmem
    exact profile.bc (source_reachable_eq profile.c hcSource (rightPath.reaches_mem _ hmem))
  obtain ⟨perm, hpw, hpt, hedgeL, hedgeR, hfix⟩ :=
    disjoint_path_permutation leftPath rightPath hdisjoint
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcR
  have haCore : X profile.a ⊆ profile.core := by
    intro z hz
    simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hbCore : X profile.b ⊆ profile.core := by
    intro z hz
    simp only [profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcCore : X profile.c ⊆ profile.core := by
    intro z hz
    simp only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hpgCore : ({p, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hpCore
    · exact haCore hg
  have hAB : Disjoint (X profile.b) {p, g} := by
    apply Finset.disjoint_left.mpr
    intro z hzb hzpg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzpg
    rcases hzpg with hzp | hzg
    · subst z
      exact profile.free profile.b hzb
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ab) hg hzb
  have hBC : Disjoint ({p, g} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro z hzpg hzc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzpg
    rcases hzpg with hzp | hzg
    · subst z
      exact profile.free profile.c hzc
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ac) hg hzc
  have hstock : X profile.b ∪ {p, g} ∪ X profile.c ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact hbCore hz
      · exact hpgCore hz
    · exact hcCore hz
  have hsafePg := profile.core_pair_safe v hv hXd hXe hmax p g hpCore (haCore hg)
  have hcardB : (X profile.b).card ≤ 2 := by
    rw [profile.bundle_b]
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.y ({profile.beta} : Finset Good)
  have hcardC : (X profile.c).card ≤ 2 := by
    rw [profile.bundle_c]
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({profile.e} : Finset Good)
  have hcardPg : ({p, g} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({g} : Finset Good)
  have hwCore : ∀ z ∈ profile.core, v w z ≤ value v w (X profile.b) := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile
      haSource leftPath earlier hmark hpriority f hfavorite).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core w f hcover (X profile.b) hf
  have htCore : ∀ z ∈ profile.core, v t z ≤ value v t {p, g} := by
    intro z hz
    exact (profile.core_individual_bound v hv hXd hXe hmax t z hz).trans hactiveT.le
  have hcCovered := profile.core_individual_bound v hv hXd hXe hmax profile.c
  have haccW := accepts_three_of_core_coverage v hnonneg w profile.core
    (X profile.b) (X profile.b) {p, g} (X profile.c) hwCore
    hcardB hcardPg hcardC hbCore hpgCore hcCore
  have haccT := accepts_three_of_core_coverage v hnonneg t profile.core
    {p, g} (X profile.b) {p, g} (X profile.c) htCore
    hcardB hcardPg hcardC hbCore hpgCore hcCore
  have haccC := accepts_three_of_core_coverage v hnonneg profile.c profile.core
    (X profile.c) (X profile.b) {p, g} (X profile.c) hcCovered
    hcardB hcardPg hcardC hbCore hpgCore hcCore
  have hfloor : ∀ i, i ≠ w → i ≠ t → i ≠ profile.c →
      value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hiw hit _
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hiw).le
    · by_cases hiR : i ∈ right
      · exact (hedgeR i hiR hit).le
      · simp only [hfix i hiL hiR, le_refl]
  obtain ⟨Y, hYd, hYe, _, _, hYt, hYc, hsame⟩ :=
    three_block_menu_reassignment v hnonneg X hXd hXe p profile perm w t profile.c
      hpw hpt hpc (X profile.b) {p, g} (X profile.c)
      hAB (hXd profile.bc) hBC hstock (old_bundle_safe v X hXe profile.b)
      hsafePg (old_bundle_safe v X hXe profile.c) haccW haccT haccC hfloor
  have hweak : ∀ i, i ≠ w → value v i (X i) ≤ value v i (Y i) := by
    intro i hiw
    by_cases hit : i = t
    · subst i
      simpa only [hYt] using hactiveT.le
    · by_cases hic : i = profile.c
      · subst i
        simp only [hYc, le_refl]
      · rw [hsame i hiw hit hic]
        exact hfloor i hiw hit hic
  have het : earlier ≠ t := by
    intro heq
    subst earlier
    exact hdisjoint t hmark rightPath.finish_mem
  have hec : earlier ≠ profile.c := by
    intro heq
    subst earlier
    exact hcL hmark
  have hegain : value v earlier (X earlier) < value v earlier (Y earlier) := by
    rw [hsame earlier (ne_of_lt hpriority) het hec]
    exact hedgeL earlier hmark (ne_of_lt hpriority)
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses earlier
    (fun i hi => hweak i (ne_of_lt (hi.trans hpriority))) hegain)

end EFXExcessFour

#print axioms EFXExcessFour.marked_reverse_edge_exclusion
