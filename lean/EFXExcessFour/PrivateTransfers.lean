module

public import EFXExcessFour.IndexedMenus
public import EFXExcessFour.ForkCompletion

/-!
# Two private singleton transfers from one source

An actual permutation releases two old singleton entries and all three
source pairs. The first entry is enlarged at its source, while the second
entry is transferred alone to the exceptional third source. Its actual
utility covers every tail of the resulting physical menu.
-/

@[expose] public section

namespace EFXExcessFour

private theorem transfer_biUnion_fin_five {A : Type*} [DecidableEq A]
    (f : Fin 5 → Finset A) :
    Finset.univ.biUnion f = f 0 ∪ f 1 ∪ f 2 ∪ f 3 ∪ f 4 := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, or_assoc]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto
  · rintro (h | h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩

private theorem transfer_released_indexed
    {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] [DecidableEq Good] {k : ℕ}
    (X : Allocation Agent Good) (perm : Equiv.Perm Agent) (slot : Fin k → Agent) :
    releasedGoods X perm (Finset.univ.image slot) =
      pool X ∪ Finset.univ.biUnion (fun j => X (perm (slot j))) := by
  ext g
  constructor
  · intro hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact Finset.mem_union_left _ hg
    · obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hgi⟩)
  · intro hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact Finset.mem_union_left _ hg
    · obtain ⟨j, _, hgj⟩ := Finset.mem_biUnion.mp hg
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨slot j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hgj⟩)

private theorem transfer_inventory_identity
    {Good : Type*} [DecidableEq Good] (A B C : Finset Good) (p rho sigma : Good) :
    {p} ∪ ({rho} ∪ A ∪ {sigma} ∪ B ∪ C) =
      (A ∪ B ∪ C ∪ {p}) ∪ {rho, sigma} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

set_option maxHeartbeats 800000 in
/-- The actual five-row same-source transfer. Only rho needs privacy:
sigma occurs in a singleton target and therefore has an empty deletion.
The c-row may lose relative to its old utility; its new singleton is checked
against every actual core or rho tail. -/
theorem same_source_private_transfer_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (entryR entryS zeta z : Fin n) (rho sigma ell : Good)
    (hR : X entryR = {rho}) (hS : X entryS = {sigma}) (hentries : entryR ≠ entryS)
    (P D B : Finset Good)
    (hPcard : P.card ≤ 2) (hDcard : D.card ≤ 2) (hBcard : B.card ≤ 2)
    (hPcore : P ⊆ profile.core) (hDcore : D ⊆ profile.core) (hBcore : B ⊆ profile.core)
    (hell : ell ∈ profile.core)
    (hpartition : {rho, ell} ∪ P ∪ D ∪ B ∪ {sigma} = profile.core ∪ {rho, sigma})
    (hdisjoint : ∀ i j : Fin 5, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, B, {sigma}] i)
        (![({rho, ell} : Finset Good), P, D, B, {sigma}] j))
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hfloorA : value v profile.a (X profile.a) ≤ value v profile.a {rho, ell})
    (hfloorP : value v zeta (X zeta) ≤ value v zeta P)
    (hfloorD : value v z (X z) ≤ value v z D)
    (hfloorB : value v profile.b (X profile.b) ≤ value v profile.b B)
    (hCcore : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c sigma)
    (hCrho : v profile.c rho ≤ v profile.c sigma)
    (perm : Equiv.Perm (Fin n))
    (hpermA : perm profile.a = entryR) (hpermP : perm zeta = profile.a)
    (hpermD : perm z = entryS) (hpermB : perm profile.b = profile.b)
    (hpermC : perm profile.c = profile.c)
    (hretained : ∀ i, i ≠ profile.a → i ≠ zeta → i ≠ z → i ≠ profile.b →
      i ≠ profile.c → value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct entryR rho hR
  obtain ⟨hsa, hsb, hsc⟩ := profile.singleton_owner_distinct entryS sigma hS
  have hab := profile.ab
  have hac := profile.ac
  have hbc := profile.bc
  let slot : Fin 5 → Fin n := ![profile.a, zeta, z, profile.b, profile.c]
  let blocks : Fin 5 → Finset Good := ![{rho, ell}, P, D, B, {sigma}]
  let tails : Finset Good := profile.core ∪ {rho}
  have hslot : Function.Injective slot := by
    intro i j hij
    have hper := congrArg perm hij
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) =
      profile.core ∪ {rho, sigma} := by
    rw [transfer_released_indexed, transfer_biUnion_fin_five]
    change pool X ∪ (X (perm profile.a) ∪ X (perm zeta) ∪ X (perm z) ∪
      X (perm profile.b) ∪ X (perm profile.c)) = profile.core ∪ {rho, sigma}
    rw [hpermA, hpermP, hpermD, hpermB, hpermC, hR, hS, profile.pool_eq,
      profile.core_eq_old_pairs]
    exact transfer_inventory_identity _ _ _ p rho sigma
  have hparts : Finset.univ.biUnion blocks = profile.core ∪ {rho, sigma} := by
    rw [transfer_biUnion_fin_five]
    exact hpartition
  have hsub : ∀ j, blocks j ⊆ profile.core ∪ {rho, sigma} := by
    intro j g hg
    rw [← hparts]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩
  have hreleased : ∀ s, s = profile.a ∨ s = profile.b ∨ s = profile.c →
      ∃ j, perm (slot j) = s := by
    intro s hs
    rcases hs with hsa | hsb | hsc
    · subst s
      exact ⟨1, hpermP⟩
    · subst s
      exact ⟨3, hpermB⟩
    · subst s
      exact ⟨4, hpermC⟩
  have hshape : ∀ j, (∃ g, blocks j = {g}) ∨
      (blocks j).card ≤ 2 ∧ blocks j ⊆ tails := by
    intro j
    fin_cases j
    · right
      constructor
      · change ({rho, ell} : Finset Good).card ≤ 2
        simpa only [Finset.card_singleton] using
          Finset.card_insert_le rho ({ell} : Finset Good)
      · intro g hg
        change g ∈ ({rho, ell} : Finset Good) at hg
        change g ∈ profile.core ∪ {rho}
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with hgr | hgl
        · subst g
          exact Finset.mem_union_right _ (by simp)
        · subst g
          exact Finset.mem_union_left _ hell
    · exact Or.inr ⟨hPcard, fun _ hg => Finset.mem_union_left _ (hPcore hg)⟩
    · exact Or.inr ⟨hDcard, fun _ hg => Finset.mem_union_left _ (hDcore hg)⟩
    · exact Or.inr ⟨hBcard, fun _ hg => Finset.mem_union_left _ (hBcore hg)⟩
    · exact Or.inl ⟨sigma, rfl⟩
  have htailFloor : ∀ i, i ≠ profile.a → ∀ g ∈ tails, v i g ≤ value v i (X i) := by
    intro i hia g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact profile.core_individual_bound v hv hXd hXe hmax i g hg
    · have hgr : g = rho := Finset.mem_singleton.mp hg
      subst g
      exact hprivate i hia
  have hzetaA : zeta ≠ profile.a := by
    intro heq
    have h := congrArg perm heq
    exact hra (hpermA.symm.trans (h.symm.trans hpermP))
  have hzA : z ≠ profile.a := by
    intro heq
    have h := congrArg perm heq
    exact hentries (hpermA.symm.trans (h.symm.trans hpermD))
  have hcoverSlots : ∀ j g, g ∈ tails → v (slot j) g ≤ value v (slot j) (blocks j) := by
    intro j g hg
    fin_cases j
    · change v profile.a g ≤ value v profile.a {rho, ell}
      rcases Finset.mem_union.mp hg with hg | hg
      · exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans hfloorA
      · have hgr : g = rho := Finset.mem_singleton.mp hg
        subst g
        have hrho : ({rho} : Finset Good) ⊆ {rho, ell} := by simp
        simpa only [value_singleton] using value_mono v hnonneg profile.a hrho
    · exact (htailFloor zeta hzetaA g hg).trans hfloorP
    · exact (htailFloor z hzA g hg).trans hfloorD
    · exact (htailFloor profile.b profile.ab.symm g hg).trans hfloorB
    · change v profile.c g ≤ value v profile.c {sigma}
      rw [value_singleton]
      rcases Finset.mem_union.mp hg with hg | hg
      · exact hCcore g hg
      · have hgr : g = rho := Finset.mem_singleton.mp hg
        subst g
        exact hCrho
  have haccept : ∀ j, AcceptsIndexed v (slot j) (blocks j) blocks := by
    intro j
    exact accepts_indexed_of_small_tails v hnonneg blocks tails hshape (slot j) (blocks j)
      (hcoverSlots j)
  have hsafe : ∀ i, (¬ ∃ j, slot j = i) → ∀ t g, g ∈ blocks t →
      value v i ((blocks t).erase g) ≤ value v i (X i) := by
    intro i hi
    have hia : i ≠ profile.a := by
      intro heq
      subst i
      exact hi ⟨0, rfl⟩
    exact accepts_indexed_of_small_tails v hnonneg blocks tails hshape i (X i)
      (htailFloor i hia)
  have hfloor : ∀ i, (¬ ∃ j, slot j = i) → value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hi
    apply hretained i
    · intro heq
      exact hi ⟨0, heq.symm⟩
    · intro heq
      exact hi ⟨1, heq.symm⟩
    · intro heq
      exact hi ⟨2, heq.symm⟩
    · intro heq
      exact hi ⟨3, heq.symm⟩
    · intro heq
      exact hi ⟨4, heq.symm⟩
  obtain ⟨Y, hYd, hYe, hcomplete, _, _⟩ := indexed_menu_reassignment_with_exceptions
    v hnonneg X hXd p profile perm slot hslot (profile.core ∪ {rho, sigma})
    hinventory blocks hsub hdisjoint hreleased hsafe haccept hfloor
  exact ⟨Y, hYd, hcomplete hparts.symm.le, hYe⟩

/-- A full path through the first private entry and a detached second
suffix provide every physical permutation and retained-floor hypothesis
of the same-source transfer. Callers supply the actual path separation. -/
theorem same_source_private_transfer_paths_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (entryR entryS zeta z : Fin n) (rho sigma ell : Good)
    (hR : X entryR = {rho}) (hS : X entryS = {sigma})
    (P D B : Finset Good)
    (hPcard : P.card ≤ 2) (hDcard : D.card ≤ 2) (hBcard : B.card ≤ 2)
    (hPcore : P ⊆ profile.core) (hDcore : D ⊆ profile.core) (hBcore : B ⊆ profile.core)
    (hell : ell ∈ profile.core)
    (hpartition : {rho, ell} ∪ P ∪ D ∪ B ∪ {sigma} = profile.core ∪ {rho, sigma})
    (hdisjoint : ∀ i j : Fin 5, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, B, {sigma}] i)
        (![({rho, ell} : Finset Good), P, D, B, {sigma}] j))
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hfloorA : value v profile.a (X profile.a) ≤ value v profile.a {rho, ell})
    (hfloorP : value v zeta (X zeta) ≤ value v zeta P)
    (hfloorD : value v z (X z) ≤ value v z D)
    (hfloorB : value v profile.b (X profile.b) ≤ value v profile.b B)
    (hCcore : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c sigma)
    (hCrho : v profile.c rho ≤ v profile.c sigma)
    (left right : List (Fin n))
    (pathR : SimpleDirectedPath (Envy v X) entryR zeta left)
    (pathS : SimpleDirectedPath (Envy v X) entryS z right)
    (hentryEdge : Envy v X profile.a entryR)
    (haL : profile.a ∉ left) (haR : profile.a ∉ right)
    (hbL : profile.b ∉ left) (hbR : profile.b ∉ right)
    (hcL : profile.c ∉ left) (hcR : profile.c ∉ right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have fullPath := SimpleDirectedPath.cons hentryEdge pathR haL
  have hfullDisjoint : ∀ i, i ∈ profile.a :: left → i ∈ right → False := by
    intro i hiL hiR
    rcases List.mem_cons.mp hiL with hia | hiL
    · subst i
      exact haR hiR
    · exact hpaths i hiL hiR
  have hentries : entryR ≠ entryS := by
    intro heq
    exact hpaths entryR pathR.start_mem (heq.symm ▸ pathS.start_mem)
  have hbFull : profile.b ∉ profile.a :: left := by
    simp only [List.mem_cons, not_or]
    exact ⟨profile.ab.symm, hbL⟩
  have hcFull : profile.c ∉ profile.a :: left := by
    simp only [List.mem_cons, not_or]
    exact ⟨profile.ac.symm, hcL⟩
  let perm := simultaneousPathPerm (profile.a :: left) right
  have hpermA : perm profile.a = entryR := by
    change simultaneousPathPerm (profile.a :: left) right profile.a = entryR
    rw [simultaneousPathPerm_left _ _ hfullDisjoint profile.a (by simp)]
    obtain ⟨tail, hleft⟩ := pathR.starts_with
    subst left
    exact List.formPerm_apply_head profile.a entryR tail fullPath.nodup
  have hpermP : perm zeta = profile.a := by
    change simultaneousPathPerm (profile.a :: left) right zeta = profile.a
    rw [simultaneousPathPerm_left _ _ hfullDisjoint zeta fullPath.finish_mem]
    exact fullPath.formPerm_finish
  have hpermD : perm z = entryS := by
    change simultaneousPathPerm (profile.a :: left) right z = entryS
    rw [simultaneousPathPerm_right _ _ hfullDisjoint z pathS.finish_mem]
    exact pathS.formPerm_finish
  have hpermB : perm profile.b = profile.b :=
    simultaneousPathPerm_fixed _ _ profile.b hbFull hbR
  have hpermC : perm profile.c = profile.c :=
    simultaneousPathPerm_fixed _ _ profile.c hcFull hcR
  apply same_source_private_transfer_completion v hv X hXd hXe hmax p profile
    entryR entryS zeta z rho sigma ell hR hS hentries P D B hPcard hDcard hBcard
    hPcore hDcore hBcore hell hpartition hdisjoint hprivate hfloorA hfloorP hfloorD
    hfloorB hCcore hCrho perm hpermA hpermP hpermD hpermB hpermC
  intro i _ hizeta hiz _ _
  by_cases hiL : i ∈ profile.a :: left
  · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
    rw [simultaneousPathPerm_left _ _ hfullDisjoint i hiL]
    exact (fullPath.edge_to_successor i hiL hizeta).le
  · by_cases hiR : i ∈ right
    · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
      rw [simultaneousPathPerm_right _ _ hfullDisjoint i hiR]
      exact (pathS.edge_to_successor i hiR hiz).le
    · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
      rw [simultaneousPathPerm_fixed _ _ i hiL hiR]

/-- One full private-entry path and two direct source rows supply the
whole-row four-pair completion. The third row is protected by its actual
pair value, with no requirement that either constituent dominate alone. -/
theorem one_private_path_four_pair_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (entry zeta : Fin n) (rho ell : Good) (P B F : Finset Good)
    (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (hfloorB : value v profile.b (X profile.b) ≤ value v profile.b B)
    (hell : ell ∈ profile.core)
    (hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w})
    (hBshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ B = {u, w})
    (hFshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ F = {u, w})
    (hpartition : {rho, ell} ∪ P ∪ B ∪ F = profile.core ∪ {rho})
    (hnewdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, B, F] i)
        (![({rho, ell} : Finset Good), P, B, F] j))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ value v profile.c F)
    (hrhoC : v profile.c rho ≤ value v profile.c F)
    (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) entry zeta vertices)
    (ha : profile.a ∉ vertices) (hb : profile.b ∉ vertices) (hc : profile.c ∉ vertices) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hedge : Envy v X profile.a entry := by simpa only [Envy, hentry, value_singleton] using hgainA
  have fullPath := SimpleDirectedPath.cons hedge path ha
  let perm := (profile.a :: vertices).formPerm
  have hpermA : perm profile.a = entry := private_entry_path_first_donor path hedge ha
  have hpermP : perm zeta = profile.a := fullPath.formPerm_finish
  have hbFull : profile.b ∉ profile.a :: vertices := by
    simp only [List.mem_cons, not_or]
    exact ⟨profile.ab.symm, hb⟩
  have hcFull : profile.c ∉ profile.a :: vertices := by
    simp only [List.mem_cons, not_or]
    exact ⟨profile.ac.symm, hc⟩
  have hpermB : perm profile.b = profile.b := List.formPerm_apply_of_notMem hbFull
  have hpermC : perm profile.c = profile.c := List.formPerm_apply_of_notMem hcFull
  apply four_pairs_private_completion v hv X hXd hXe hmax p profile entry zeta profile.b
    rho ell P B F hentry hprivate hgainA hgainP hfloorB hell hPshape hBshape hFshape
    hpartition hnewdisjoint hcoreC hrhoC perm hpermA hpermP hpermB hpermC
  intro i _ hizeta _ _
  by_cases hi : i ∈ profile.a :: vertices
  · exact (fullPath.edge_to_successor i hi hizeta).le
  · change value v i (X i) ≤ value v i (X ((profile.a :: vertices).formPerm i))
    rw [List.formPerm_apply_of_notMem hi]

theorem ThreePairProfile.core_swapAB_eq
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.swapAB.core = profile.core := by
  ext g
  simp only [ThreePairProfile.core, ThreePairProfile.swapAB,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem transfer_disjoint_pairs {Good : Type*} [DecidableEq Good]
    (a b c d : Good) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset Good) {c, d} := by
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨hac, had⟩, ⟨hbc, hbd⟩⟩

private theorem transfer_final_pair_partition
    {Good : Type*} [DecidableEq Good] (p x alpha d e h ell rho : Good) :
    ({rho, ell} : Finset Good) ∪ {p, x} ∪ {d, alpha} ∪ {e, h} =
      ({x, alpha} ∪ {h, ell} ∪ {d, e} ∪ {p}) ∪ {rho} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Exact partition and disjointness of the four physical pairs used in
the last asymmetric comparison. The transferred singleton is outside the
seven-good core because it is an actual old singleton. -/
theorem asymmetric_final_pair_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (h ell rho : Good) (hB : X profile.b = {h, ell}) (hhl : h ≠ ell)
    (hrho : rho ∉ profile.core) :
    (({rho, ell} : Finset Good) ∪ {p, profile.x} ∪ {profile.d, profile.alpha} ∪
      {profile.e, h} = profile.core ∪ {rho}) ∧
    (∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), {p, profile.x},
        {profile.d, profile.alpha}, {profile.e, h}] i)
        (![({rho, ell} : Finset Good), {p, profile.x},
        {profile.d, profile.alpha}, {profile.e, h}] j)) := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hhB : h ∈ X profile.b := by simp [hB]
  have hlB : ell ∈ X profile.b := by simp [hB]
  have hnotRho : ∀ g ∈ profile.core, rho ≠ g := by
    intro g hg heq
    exact hrho (heq.symm ▸ hg)
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hxK := profile.pair_a_subset_core hxA
  have haK := profile.pair_a_subset_core haA
  have hdK := profile.pair_c_subset_core hdC
  have heK := profile.pair_c_subset_core heC
  have hhK := profile.pair_b_subset_core hhB
  have hpl : p ≠ ell := fun heq => profile.free profile.b
    (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) heq.symm) hlB)
  have hpd : p ≠ profile.d := fun heq => profile.free profile.c
    (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) heq.symm) hdC)
  have hpa : p ≠ profile.alpha := fun heq => profile.free profile.a
    (Eq.mp (congrArg (fun g : Good => g ∈ X profile.a) heq.symm) haA)
  have hpe : p ≠ profile.e := fun heq => profile.free profile.c
    (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) heq.symm) heC)
  have hph : p ≠ h := fun heq => profile.free profile.b
    (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) heq.symm) hhB)
  have hlx := goods_ne_of_distinct_bundles X hXd profile.ab.symm hlB hxA
  have hld := goods_ne_of_distinct_bundles X hXd profile.bc hlB hdC
  have hla := goods_ne_of_distinct_bundles X hXd profile.ab.symm hlB haA
  have hle := goods_ne_of_distinct_bundles X hXd profile.bc hlB heC
  have hxd := goods_ne_of_distinct_bundles X hXd profile.ac hxA hdC
  have hxe := goods_ne_of_distinct_bundles X hXd profile.ac hxA heC
  have hxh := goods_ne_of_distinct_bundles X hXd profile.ab hxA hhB
  have hdh := goods_ne_of_distinct_bundles X hXd profile.bc.symm hdC hhB
  have hae := goods_ne_of_distinct_bundles X hXd profile.ac haA heC
  have hah := goods_ne_of_distinct_bundles X hXd profile.ab haA hhB
  have h01 := transfer_disjoint_pairs rho ell p profile.x
    (hnotRho p hpK) (hnotRho profile.x hxK) hpl.symm hlx
  have h02 := transfer_disjoint_pairs rho ell profile.d profile.alpha
    (hnotRho profile.d hdK) (hnotRho profile.alpha haK) hld hla
  have h03 := transfer_disjoint_pairs rho ell profile.e h
    (hnotRho profile.e heK) (hnotRho h hhK) hle hhl.symm
  have h12 := transfer_disjoint_pairs p profile.x profile.d profile.alpha hpd hpa hxd profile.pair_a_ne
  have h13 := transfer_disjoint_pairs p profile.x profile.e h hpe hph hxe hxh
  have h23 := transfer_disjoint_pairs profile.d profile.alpha profile.e h profile.pair_c_ne hdh hae hah
  constructor
  · rw [profile.core_eq_old_pairs, profile.bundle_a, hB, profile.bundle_c]
    exact transfer_final_pair_partition p profile.x profile.alpha profile.d profile.e h ell rho
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact h01
      | exact h01.symm
      | exact h02
      | exact h02.symm
      | exact h03
      | exact h03.symm
      | exact h12
      | exact h12.symm
      | exact h13
      | exact h13.symm
      | exact h23
      | exact h23.symm

/-- The final asymmetric source triple is complete EFX whenever the c-row
covers both spoke deletions. The b-row receives the triple itself, so no
old-floor safety at b is imposed. -/
theorem source_spoke_triple_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hSpokes : ∀ i, i ≠ profile.b → ∀ z ∈ X profile.b,
      value v i {profile.e, z} ≤ value v i (X i))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d)
    (hBvalueC : value v profile.c (X profile.b) ≤ v profile.c profile.d)
    (hSpokesC : ∀ z ∈ X profile.b,
      value v profile.c {profile.e, z} ≤ value v profile.c {profile.d, p}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  let S : Finset Good := insert profile.e (X profile.b)
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hye : profile.y ≠ profile.e := by
    intro hye
    exact Finset.disjoint_left.mp (hXd profile.bc) hyB (hye.symm ▸ heC)
  have hbe : profile.beta ≠ profile.e := by
    intro hbe
    exact Finset.disjoint_left.mp (hXd profile.bc) hbB (hbe.symm ▸ heC)
  have hSshape : S = {profile.y, profile.beta, profile.e} := by
    ext g
    simp only [S, profile.bundle_b, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hAB : Disjoint (X profile.a) S := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgS
    rcases Finset.mem_insert.mp hgS with hge | hgB
    · exact Finset.disjoint_left.mp (hXd profile.ac) hgA (hge.symm ▸ heC)
    · exact Finset.disjoint_left.mp (hXd profile.ab) hgA hgB
  have hAC : Disjoint (X profile.a) ({profile.d, p} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgC
    rcases hgC with hgd | hgp
    · exact Finset.disjoint_left.mp (hXd profile.ac) hgA (hgd.symm ▸ hdC)
    · exact profile.free profile.a
        (Eq.mp (congrArg (fun g : Good => g ∈ X profile.a) hgp) hgA)
  have hBC : Disjoint S ({profile.d, p} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgS hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgC
    rcases Finset.mem_insert.mp hgS with hge | hgB
    · subst g
      rcases hgC with hed | hep
      · exact profile.pair_c_ne hed.symm
      · exact profile.free profile.c
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) hep) heC)
    · rcases hgC with hgd | hgp
      · exact Finset.disjoint_left.mp (hXd profile.bc) hgB (hgd.symm ▸ hdC)
      · exact profile.free profile.b
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) hgp) hgB)
  have hpartition : X profile.a ∪ S ∪ {profile.d, p} = profile.core := by
    ext g
    simp only [S, profile.bundle_a, profile.bundle_b, ThreePairProfile.core,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hPairSafe := profile.core_pair_safe v hv hXd hXe hmax profile.d p
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hSbound : ∀ i, i ≠ profile.b → ∀ g ∈ S,
      value v i (S.erase g) ≤ value v i (X i) := by
    intro i hib
    rw [hSshape]
    apply triple_deletion_bound_at_observer v i profile.y profile.beta profile.e _
      profile.pair_b_ne hye hbe
    · simpa only [← profile.bundle_b] using le_of_not_gt (hbSource i)
    · simpa only [Finset.pair_comm profile.y profile.e] using hSpokes i hib profile.y hyB
    · simpa only [Finset.pair_comm profile.beta profile.e] using hSpokes i hib profile.beta hbB
  have haccOld : ∀ i, i ≠ profile.b → AcceptsThree v i (X i)
      (X profile.a) S {profile.d, p} := by
    intro i hib T hT g hg
    rcases hT with hTA | hTS | hTP
    · subst T
      exact hXe i profile.a g hg
    · subst T
      exact hSbound i hib g hg
    · subst T
      exact hPairSafe i g hg
  have haccA := haccOld profile.a profile.ab
  have hfloorB : value v profile.b (X profile.b) ≤ value v profile.b S :=
    value_mono v hnonneg profile.b (Finset.subset_insert _ _)
  have haccB : AcceptsThree v profile.b S (X profile.a) S {profile.d, p} := by
    intro T hT g hg
    rcases hT with hTA | hTS | hTP
    · subst T
      exact (hXe profile.b profile.a g hg).trans hfloorB
    · subst T
      exact value_mono v hnonneg profile.b (Finset.erase_subset g S)
    · subst T
      exact (hPairSafe profile.b g hg).trans hfloorB
  have hdOwn : v profile.c profile.d ≤ value v profile.c {profile.d, p} := by
    have hd : ({profile.d} : Finset Good) ⊆ {profile.d, p} := by simp
    simpa only [value_singleton] using value_mono v hnonneg profile.c hd
  have hBvalue : value v profile.c (X profile.b) ≤ value v profile.c {profile.d, p} :=
    hBvalueC.trans hdOwn
  have haccC : AcceptsThree v profile.c {profile.d, p} (X profile.a) S {profile.d, p} := by
    intro T hT g hg
    rcases hT with hTA | hTS | hTP
    · subst T
      rw [profile.bundle_a] at hg ⊢
      exact pair_deletion_bound_at_observer v profile.c profile.x profile.alpha _
        (value_nonnegative v hnonneg profile.c {profile.d, p})
        ((hcoreC profile.x (by simp [ThreePairProfile.core])).trans hdOwn)
        ((hcoreC profile.alpha (by simp [ThreePairProfile.core])).trans hdOwn) g hg
    · subst T
      rw [hSshape] at hg ⊢
      apply triple_deletion_bound_at_observer v profile.c profile.y profile.beta profile.e _
        profile.pair_b_ne hye hbe ?_ ?_ ?_ g hg
      · simpa only [← profile.bundle_b] using hBvalue
      · simpa only [Finset.pair_comm profile.y profile.e] using hSpokesC profile.y hyB
      · simpa only [Finset.pair_comm profile.beta profile.e] using hSpokesC profile.beta hbB
    · subst T
      exact value_mono v hnonneg profile.c (Finset.erase_subset g {profile.d, p})
  exact source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile
    (X profile.a) S {profile.d, p} hAB hAC hBC hpartition haccA haccB haccC
    (fun i _ hib _ => haccOld i hib)

/-- A single private entry closes the final source-spoke comparison with
the active source named b. Both branches produce complete physical EFX
allocations: a source triple, or four pairs along the entry path. -/
theorem private_source_final_comparison_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (entry xi : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.b → v i rho ≤ value v i (X i))
    (hgainB : value v profile.b (X profile.b) < v profile.b rho)
    (hentryXi : Relation.ReflTransGen (Envy v X) entry xi)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (hSpokes : ∀ i, i ≠ profile.b → ∀ g ∈ X profile.b,
      value v i {profile.e, g} ≤ value v i (X i))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d)
    (hBvalueC : value v profile.c (X profile.b) ≤ v profile.c profile.d)
    (hrhoC : v profile.c rho ≤ v profile.c profile.d)
    (hfloorA : value v profile.a (X profile.a) ≤ value v profile.a {profile.d, profile.alpha}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hnonneg := positive_nonnegative v hv
  have pairExit : ∀ h ell : Good, X profile.b = {h, ell} → h ≠ ell →
      value v profile.c {profile.d, p} < value v profile.c {profile.e, h} →
      ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
    intro h ell hB hhl hhigh
    have hdF : v profile.c profile.d ≤ value v profile.c {profile.e, h} :=
      (individual_le_pair_left v hnonneg profile.c profile.d p).trans hhigh.le
    have hcoreF : ∀ g ∈ profile.swapAB.core, v profile.c g ≤ value v profile.c {profile.e, h} := by
      intro g hg
      have hgCore : g ∈ profile.core := by simpa only [profile.core_swapAB_eq] using hg
      exact (hcoreC g hgCore).trans hdF
    have hrhoF : v profile.c rho ≤ value v profile.c {profile.e, h} := hrhoC.trans hdF
    have hrhoNot := profile.singleton_outside_core hXd entry rho hentry
    obtain ⟨hpart, hdisjoint⟩ := asymmetric_final_pair_geometry X hXd p profile h ell rho hB hhl hrhoNot
    have hpartQ : ({rho, ell} : Finset Good) ∪ {p, profile.x} ∪ {profile.d, profile.alpha} ∪
        {profile.e, h} = profile.swapAB.core ∪ {rho} := by
      simpa only [profile.core_swapAB_eq] using hpart
    have toSwap : ∀ g ∈ profile.core, g ∈ profile.swapAB.core := by
      intro g hg
      simpa only [profile.core_swapAB_eq] using hg
    have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
    have hxCore : profile.x ∈ profile.core := by simp [ThreePairProfile.core]
    have hdCore : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
    have haCore : profile.alpha ∈ profile.core := by simp [ThreePairProfile.core]
    have heCore : profile.e ∈ profile.core := by simp [ThreePairProfile.core]
    have hhCore : h ∈ profile.core := profile.pair_b_subset_core (by simp [hB])
    have hellCore : ell ∈ profile.core := profile.pair_b_subset_core (by simp [hB])
    obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hentryXi
    obtain ⟨hea, heb, _⟩ := profile.singleton_owner_distinct entry rho hentry
    have ha := simple_path_avoids_distinct_source path haSource hea
    have hb := simple_path_avoids_distinct_source path hbSource heb
    have hc := simple_path_avoids_unreachable path hnotCxi
    exact one_private_path_four_pair_completion v hv X hXd hXe hmax p profile.swapAB
      entry xi rho ell {p, profile.x} {profile.d, profile.alpha} {profile.e, h}
      hentry hprivate hgainB hxiGain hfloorA (toSwap ell hellCore)
      ⟨p, profile.x, toSwap p hpCore, toSwap profile.x hxCore, rfl⟩
      ⟨profile.d, profile.alpha, toSwap profile.d hdCore, toSwap profile.alpha haCore, rfl⟩
      ⟨profile.e, h, toSwap profile.e heCore, toSwap h hhCore, rfl⟩
      hpartQ hdisjoint hcoreF hrhoF vertices path hb ha hc
  by_cases hy : value v profile.c {profile.e, profile.y} ≤ value v profile.c {profile.d, p}
  · by_cases hb : value v profile.c {profile.e, profile.beta} ≤ value v profile.c {profile.d, p}
    · apply source_spoke_triple_completion v hv X hXd hXe hmax p profile hbSource
        hSpokes hcoreC hBvalueC
      intro z hz
      have hz' : z = profile.y ∨ z = profile.beta := by
        simpa only [profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] using hz
      rcases hz' with hzy | hzb
      · subst z
        exact hy
      · subst z
        exact hb
    · have hB : X profile.b = {profile.beta, profile.y} := by
        rw [Finset.pair_comm profile.beta profile.y]
        exact profile.bundle_b
      exact pairExit profile.beta profile.y hB profile.pair_b_ne.symm (lt_of_not_ge hb)
  · exact pairExit profile.y profile.beta profile.bundle_b profile.pair_b_ne (lt_of_not_ge hy)

/-- Source-oriented interface for the last spoke leaf. All hypotheses refer
to actual old rows, a private singleton path, and actual menu comparisons. -/
theorem private_source_final_comparison
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (entry zeta : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hentryZeta : Relation.ReflTransGen (Envy v X) entry zeta)
    (hzetaGain : value v zeta (X zeta) < value v zeta {p, profile.y})
    (hnotCzeta : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hSpokes : ∀ i, i ≠ profile.a → ∀ g ∈ X profile.a,
      value v i {profile.e, g} ≤ value v i (X i))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d)
    (hAvalueC : value v profile.c (X profile.a) ≤ v profile.c profile.d)
    (hrhoC : v profile.c rho ≤ v profile.c profile.d)
    (hfloorB : value v profile.b (X profile.b) ≤ value v profile.b {profile.d, profile.beta}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hcoreSwap : ∀ g ∈ profile.swapAB.core, v profile.c g ≤ v profile.c profile.d := by
    intro g hg
    exact hcoreC g (by simpa only [profile.core_swapAB_eq] using hg)
  exact private_source_final_comparison_b v hv X hXd hXe hmax p profile.swapAB
    hbSource haSource entry zeta rho hentry hprivate hgainA hentryZeta hzetaGain hnotCzeta
    hSpokes hcoreSwap hAvalueC hrhoC hfloorB

end EFXExcessFour

#print axioms EFXExcessFour.same_source_private_transfer_completion
#print axioms EFXExcessFour.same_source_private_transfer_paths_completion
#print axioms EFXExcessFour.one_private_path_four_pair_completion
#print axioms EFXExcessFour.private_source_final_comparison
