module

public import EFXExcessFour.OpposingPaths
public import EFXExcessFour.ProfileSymmetry
public import EFXExcessFour.RegionalBounds
public import EFXExcessFour.TwoPathReassignment
public import EFXExcessFour.IndexedMenus

/-!
# Completing the opposing-path private-entry constructions

Every reassignment in this file uses actual physical goods, exact released
inventories and explicit recipient formulas. No missing menu exit is assumed.
-/

@[expose] public section

namespace EFXExcessFour

theorem image_fin_five {A : Type*} [DecidableEq A] (f : Fin 5 → A) :
    Finset.univ.image f = {f 0, f 1, f 2, f 3, f 4} := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> tauto
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

theorem biUnion_fin_five {A : Type*} [DecidableEq A] (f : Fin 5 → Finset A) :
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

/-- Replaced rows indexed by an injective or noninjective label map release
the union of precisely their old permuted bundles. -/
theorem releasedGoods_indexed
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

theorem released_core_with_two_singletons
    {Good : Type*} [DecidableEq Good] (A B C : Finset Good) (p r t : Good) :
    {p} ∪ (A ∪ B ∪ C ∪ {r} ∪ {t}) = (A ∪ B ∪ C ∪ {p}) ∪ {r, t} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem menu_with_two_singleton_transfers
    {Good : Type*} [DecidableEq Good] (T P C : Finset Good) (r t : Good) :
    T ∪ {t} ∪ {r} ∪ P ∪ C = (T ∪ P ∪ C) ∪ {r, t} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Actual acceptance of the three menu blocks checks every nonsingleton
target; arbitrary singleton targets have empty deletions. -/
theorem efx_three_menu_and_singletons
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (Y : Allocation Agent Good)
    (T P C : Finset Good)
    (hshape : ∀ j, Y j = T ∨ Y j = P ∨ Y j = C ∨ ∃ g, Y j = {g})
    (haccept : ∀ i, AcceptsThree v i (Y i) T P C) : EFX v Y := by
  intro i j g hg
  rcases hshape j with h | h | h | ⟨z, hz⟩
  · rw [h] at hg ⊢
    exact haccept i T (Or.inl rfl) g hg
  · rw [h] at hg ⊢
    exact haccept i P (Or.inr (Or.inl rfl)) g hg
  · rw [h] at hg ⊢
    exact haccept i C (Or.inr (Or.inr rfl)) g hg
  · have hgz : g = z := by simpa only [hz, Finset.mem_singleton] using hg
    subst g
    simpa [hz] using value_nonnegative v hv i (Y i)

/-- A high private singleton covers every actual deletion of a menu whose
pair favourite dominates the two other whole blocks. -/
theorem high_singleton_accepts_menu
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (T P : Finset Good) (d e r : Good)
    (hT : value v i T ≤ v i d) (hP : value v i P ≤ v i d)
    (he : v i e ≤ v i d) (hr : v i d ≤ v i r) :
    AcceptsThree v i {r} T P {d, e} := by
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    simpa only [value_singleton] using
      ((value_mono v hv i (Finset.erase_subset g T)).trans hT).trans hr
  · subst S
    simpa only [value_singleton] using
      ((value_mono v hv i (Finset.erase_subset g P)).trans hP).trans hr
  · subst S
    simpa only [value_singleton] using pair_deletion_bound_at_observer v i d e (v i r)
      (hv i r) hr (he.trans hr) g hg

set_option maxHeartbeats 800000 in
/-- The high-entry allocation with two detached suffixes. The actual old
singletons at the two suffix starts are transferred to `c` and `b`, while
`a`, `zeta`, and `xi` receive the three menu blocks. The two exceptional
observers are checked by actual menu acceptance. -/
theorem high_private_entry_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (entryR entryT zeta xi : Fin n) (rho tau : Good)
    (hR : X entryR = {rho}) (hTau : X entryT = {tau}) (hentries : entryR ≠ entryT)
    (T P C : Finset Good) (hTP : Disjoint T P) (hTC : Disjoint T C) (hPC : Disjoint P C)
    (hpartition : T ∪ P ∪ C = profile.core)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) T)
    (hPsafe : DeletionSafe v (fun i => value v i (X i)) P)
    (hCsafe : DeletionSafe v (fun i => value v i (X i)) C)
    (hgainA : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hgainB : value v profile.b (X profile.b) ≤ v profile.b tau)
    (hgainP : value v zeta (X zeta) ≤ value v zeta P)
    (haccXi : AcceptsThree v xi C T P C)
    (haccC : AcceptsThree v profile.c {rho} T P C)
    (perm : Equiv.Perm (Fin n))
    (hpermA : perm profile.a = profile.a) (hpermB : perm profile.b = profile.b)
    (hpermC : perm profile.c = profile.c)
    (hpermR : perm zeta = entryR) (hpermT : perm xi = entryT)
    (hretained : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ zeta → i ≠ xi → value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct entryR rho hR
  obtain ⟨hta, htb, htc⟩ := profile.singleton_owner_distinct entryT tau hTau
  have hab := profile.ab
  have hac := profile.ac
  have hbc := profile.bc
  have hrho : rho ∉ profile.core := profile.singleton_outside_core hXd entryR rho hR
  have htau : tau ∉ profile.core := profile.singleton_outside_core hXd entryT tau hTau
  have hrt : rho ≠ tau := by simpa [hR, hTau] using hXd hentries
  have hTcore : T ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hPcore : P ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
  have hCcore : C ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_right _ hg
  have hTrho : Disjoint T ({rho} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr (fun h => hrho (hTcore h))
  have hTtau : Disjoint T ({tau} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr (fun h => htau (hTcore h))
  have hPrho : Disjoint P ({rho} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr (fun h => hrho (hPcore h))
  have hPtau : Disjoint P ({tau} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr (fun h => htau (hPcore h))
  have hCrho : Disjoint C ({rho} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr (fun h => hrho (hCcore h))
  have hCtau : Disjoint C ({tau} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr (fun h => htau (hCcore h))
  have hTauRho : Disjoint ({tau} : Finset Good) {rho} := by simpa using Ne.symm hrt
  let slot : Fin 5 → Fin n := ![profile.a, profile.b, profile.c, zeta, xi]
  let blocks : Fin 5 → Finset Good := ![T, {tau}, {rho}, P, C]
  have hs0 : slot 0 = profile.a := rfl
  have hs1 : slot 1 = profile.b := rfl
  have hs2 : slot 2 = profile.c := rfl
  have hs3 : slot 3 = zeta := rfl
  have hs4 : slot 4 = xi := rfl
  have hb0 : blocks 0 = T := rfl
  have hb1 : blocks 1 = {tau} := rfl
  have hb2 : blocks 2 = {rho} := rfl
  have hb3 : blocks 3 = P := rfl
  have hb4 : blocks 4 = C := rfl
  have hslot : Function.Injective slot := by
    intro i j hij
    have hper := congrArg perm hij
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {rho, tau} := by
    rw [releasedGoods_indexed, biUnion_fin_five]
    change pool X ∪ (X (perm profile.a) ∪ X (perm profile.b) ∪ X (perm profile.c) ∪
      X (perm zeta) ∪ X (perm xi)) = profile.core ∪ {rho, tau}
    rw [hpermA, hpermB, hpermC, hpermR, hpermT, hR, hTau, profile.pool_eq,
      profile.core_eq_old_pairs]
    exact released_core_with_two_singletons _ _ _ p rho tau
  have hparts : Finset.univ.biUnion blocks = profile.core ∪ {rho, tau} := by
    rw [biUnion_fin_five, hb0, hb1, hb2, hb3, hb4,
      menu_with_two_singleton_transfers, hpartition]
  have hsub : ∀ j, blocks j ⊆ profile.core ∪ {rho, tau} := by
    intro j g hg
    rw [← hparts]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩
  have hnewdisjoint : ∀ i j : Fin 5, i ≠ j → Disjoint (blocks i) (blocks j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | assumption
      | exact hTP.symm
      | exact hTC.symm
      | exact hPC.symm
      | exact hTrho.symm
      | exact hTtau.symm
      | exact hPrho.symm
      | exact hPtau.symm
      | exact hCrho.symm
      | exact hCtau.symm
      | exact hTauRho.symm
  obtain ⟨Y, hYd, hYcomplete, hYslots, hYretained⟩ := indexed_physical_reassignment
    X hXd perm slot hslot (profile.core ∪ {rho, tau}) hinventory blocks hsub hnewdisjoint
  have hcomplete : Complete Y := hYcomplete hparts.symm.le
  have hYa : Y profile.a = T := by simpa only [hs0, hb0] using hYslots 0
  have hYb : Y profile.b = {tau} := by simpa only [hs1, hb1] using hYslots 1
  have hYc : Y profile.c = {rho} := by simpa only [hs2, hb2] using hYslots 2
  have hYz : Y zeta = P := by simpa only [hs3, hb3] using hYslots 3
  have hYx : Y xi = C := by simpa only [hs4, hb4] using hYslots 4
  have hnoSlot : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ zeta → i ≠ xi → ¬ ∃ j, slot j = i := by
    intro i hia hib hic hiz hix ⟨j, hj⟩
    fin_cases j <;> simp_all [slot]
  have hfloor : ∀ i, i ≠ xi → i ≠ profile.c → value v i (X i) ≤ value v i (Y i) := by
    intro i hix hic
    by_cases hia : i = profile.a
    · subst i
      simpa only [hYa] using hgainA
    · by_cases hib : i = profile.b
      · subst i
        simpa only [hYb, value_singleton] using hgainB
      · by_cases hiz : i = zeta
        · subst i
          simpa only [hYz] using hgainP
        · rw [hYretained i (hnoSlot i hia hib hic hiz hix)]
          exact hretained i hia hib hic hiz hix
  have hshape : ∀ j, Y j = T ∨ Y j = P ∨ Y j = C ∨ ∃ g, Y j = {g} := by
    intro j
    by_cases hjs : ∃ k, slot k = j
    · obtain ⟨k, rfl⟩ := hjs
      rw [hYslots]
      fin_cases k
      · exact Or.inl hb0
      · exact Or.inr (Or.inr (Or.inr ⟨tau, hb1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rho, hb2⟩))
      · exact Or.inr (Or.inl hb3)
      · exact Or.inr (Or.inr (Or.inl hb4))
    · have hja : perm j ≠ profile.a := by
        intro heq
        have h : j = profile.a := perm.injective (heq.trans hpermA.symm)
        exact hjs ⟨0, hs0.trans h.symm⟩
      have hjb : perm j ≠ profile.b := by
        intro heq
        have h : j = profile.b := perm.injective (heq.trans hpermB.symm)
        exact hjs ⟨1, hs1.trans h.symm⟩
      have hjc : perm j ≠ profile.c := by
        intro heq
        have h : j = profile.c := perm.injective (heq.trans hpermC.symm)
        exact hjs ⟨2, hs2.trans h.symm⟩
      obtain ⟨z, hz⟩ := profile.singletons (perm j) hja hjb hjc
      exact Or.inr (Or.inr (Or.inr ⟨z, (hYretained j hjs).trans hz⟩))
  have haccept : ∀ i, AcceptsThree v i (Y i) T P C := by
    intro i
    by_cases hix : i = xi
    · subst i
      simpa only [hYx] using haccXi
    · by_cases hic : i = profile.c
      · subst i
        simpa only [hYc] using haccC
      · exact accepts_three_of_old_floor v _ T P C (Y i) hTsafe hPsafe hCsafe i (hfloor i hix hic)
  exact ⟨Y, hYd, hcomplete, efx_three_menu_and_singletons v hv Y T P C hshape haccept⟩

/-- A path starting away from a source cannot contain that source. -/
theorem simple_path_avoids_distinct_source
    {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
    {start finish source : Vertex} {vertices : List Vertex}
    (path : SimpleDirectedPath Edge start finish vertices)
    (hsource : ∀ w, ¬ Edge w source) (hne : start ≠ source) : source ∉ vertices := by
  intro hmem
  exact hne (source_reachable_eq source hsource (path.reaches_mem source hmem))

/-- Two detached old-envy suffixes supply every permutation and retained-floor
hypothesis of the high-entry physical assignment. Neither suffix may reach the
third pair owner, and their exclusive ancestry forces them to be disjoint. -/
theorem high_private_entry_paths_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a) (hb : ∀ w, ¬ Envy v X w profile.b)
    (entryR entryT zeta xi : Fin n) (rho tau : Good)
    (hR : X entryR = {rho}) (hTau : X entryT = {tau})
    (hAR : Relation.ReflTransGen (Envy v X) profile.a entryR)
    (hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (left right : List (Fin n))
    (pathR : SimpleDirectedPath (Envy v X) entryR zeta left)
    (pathT : SimpleDirectedPath (Envy v X) entryT xi right)
    (T P C : Finset Good) (hTP : Disjoint T P) (hTC : Disjoint T C) (hPC : Disjoint P C)
    (hpartition : T ∪ P ∪ C = profile.core)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) T)
    (hPsafe : DeletionSafe v (fun i => value v i (X i)) P)
    (hCsafe : DeletionSafe v (fun i => value v i (X i)) C)
    (hgainA : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hgainB : value v profile.b (X profile.b) ≤ v profile.b tau)
    (hgainP : value v zeta (X zeta) ≤ value v zeta P)
    (haccXi : AcceptsThree v xi C T P C)
    (haccC : AcceptsThree v profile.c {rho} T P C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hdisjoint := simple_paths_disjoint_of_unreachable pathR pathT
    (fun h => hnotAxi (hAR.trans h))
  obtain ⟨hra, hrb, _⟩ := profile.singleton_owner_distinct entryR rho hR
  obtain ⟨hta, htb, _⟩ := profile.singleton_owner_distinct entryT tau hTau
  have haL := simple_path_avoids_distinct_source pathR ha hra
  have hbL := simple_path_avoids_distinct_source pathR hb hrb
  have haR := simple_path_avoids_distinct_source pathT ha hta
  have hbR := simple_path_avoids_distinct_source pathT hb htb
  have hcL := simple_path_avoids_unreachable pathR hnotCz
  have hcR := simple_path_avoids_unreachable pathT hnotCxi
  have hentries : entryR ≠ entryT := by
    intro heq
    exact hdisjoint entryR pathR.start_mem (heq.symm ▸ pathT.start_mem)
  obtain ⟨perm, hpermR, hpermT, hleft, hright, hfixed⟩ :=
    disjoint_path_permutation pathR pathT hdisjoint
  apply high_private_entry_completion v hv X hXd p profile entryR entryT zeta xi rho tau
    hR hTau hentries T P C hTP hTC hPC hpartition hTsafe hPsafe hCsafe
    hgainA hgainB hgainP haccXi haccC perm
    (hfixed _ haL haR) (hfixed _ hbL hbR) (hfixed _ hcL hcR) hpermR hpermT
  intro i _ _ _ hiz hix
  by_cases hiL : i ∈ left
  · exact (hleft i hiL hiz).le
  · by_cases hiR : i ∈ right
    · exact (hright i hiR hix).le
    · rw [hfixed i hiL hiR]

/-- Under failure of complete EFX, every old singleton on an ordinary path
from `a` to the exclusive endpoint `zeta` lies strictly below the dominant
core good at observer `c`. This quantifies over all such singletons; neither
privacy nor minimality of the tested singleton is assumed. -/
theorem universal_private_entry_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a) (hb : ∀ w, ¬ Envy v X w profile.b)
    (zeta xi : Fin n) (hxi : ∃ w, Envy v X w xi)
    (hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (T P : Finset Good)
    (hTP : Disjoint T P) (hTC : Disjoint T (X profile.c))
    (hPC : Disjoint P (X profile.c))
    (hpartition : T ∪ P ∪ X profile.c = profile.core)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) T)
    (hPsafe : DeletionSafe v (fun i => value v i (X i)) P)
    (hCsafe : DeletionSafe v (fun i => value v i (X i)) (X profile.c))
    (hgainA : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hgainP : value v zeta (X zeta) ≤ value v zeta P)
    (haccXi : AcceptsThree v xi (X profile.c) T P (X profile.c))
    (hTc : value v profile.c T ≤ v profile.c profile.d)
    (hPc : value v profile.c P ≤ v profile.c profile.d)
    (hec : v profile.c profile.e ≤ v profile.c profile.d)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good,
      DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (haEntry : Relation.ReflTransGen (Envy v X) profile.a entry)
    (hentryZ : Relation.ReflTransGen (Envy v X) entry zeta) :
    v profile.c rho < v profile.c profile.d := by
  classical
  by_contra hlow
  have hhigh : v profile.c profile.d ≤ v profile.c rho := le_of_not_gt hlow
  obtain ⟨entryT, tau, hTau, hgainB, _, hentryXi, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile.swapAB
      hb ha xi hxi hnotAxi hnotCxi
  obtain ⟨left, pathR⟩ := exists_simple_directed_path (Envy v X) hentryZ
  obtain ⟨right, pathT⟩ := exists_simple_directed_path (Envy v X) hentryXi
  have haccC : AcceptsThree v profile.c {rho} T P (X profile.c) := by
    rw [profile.bundle_c]
    exact high_singleton_accepts_menu v (positive_nonnegative v hv) profile.c T P
      profile.d profile.e rho hTc hPc hec hhigh
  exact hnone (high_private_entry_paths_completion v (positive_nonnegative v hv) X hXd
    p profile ha hb entry entryT zeta xi rho tau hentry hTau haEntry hnotAxi
    hnotCz hnotCxi left right pathR pathT T P (X profile.c) hTP hTC hPC hpartition
    hTsafe hPsafe hCsafe hgainA hgainB.le hgainP haccXi haccC)

/-- Prepending the actual private-entry edge fixes the first physical donor:
the cyclic path permutation sends its source to the singleton entry. -/
theorem private_entry_path_first_donor
    {Vertex : Type*} [DecidableEq Vertex] {Edge : Vertex → Vertex → Prop}
    {source entry finish : Vertex} {vertices : List Vertex}
    (path : SimpleDirectedPath Edge entry finish vertices)
    (hedge : Edge source entry) (hfresh : source ∉ vertices) :
    (source :: vertices).formPerm source = entry := by
  obtain ⟨tail, rfl⟩ := path.starts_with
  exact List.formPerm_apply_head source entry tail
    (SimpleDirectedPath.cons hedge path hfresh).nodup

/-- The low-entry complete allocation along two actual disjoint paths.
The first path starts with the private singleton edge, so its source gets
that singleton enlarged by `ell`; the two endpoints get preferred pairs. -/
theorem low_private_entry_paths_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a)
    (entry zeta t : Fin n) (rho ell d m : Good) (P D : Finset Good)
    (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (hgainD : value v t (X t) < value v t D)
    (hnotBz : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (left right : List (Fin n))
    (pathR : SimpleDirectedPath (Envy v X) entry zeta left)
    (pathB : SimpleDirectedPath (Envy v X) profile.b t right)
    (hell : ell ∈ profile.core) (hd : d ∈ profile.core) (hm : m ∈ profile.core)
    (hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w})
    (hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w})
    (hpartition : {rho, ell} ∪ P ∪ D ∪ {d, m} = profile.core ∪ {rho})
    (hnewdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, {d, m}] i)
        (![({rho, ell} : Finset Good), P, D, {d, m}] j))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c d)
    (hrhoC : v profile.c rho ≤ value v profile.c {d, m}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨hea, _, _⟩ := profile.singleton_owner_distinct entry rho hentry
  have hfresh := simple_path_avoids_distinct_source pathR ha hea
  have hedge : Envy v X profile.a entry := by simpa [Envy, hentry] using hgainA
  have fullPath := SimpleDirectedPath.cons hedge pathR hfresh
  have hdisjoint : ∀ z, z ∈ profile.a :: left → z ∈ right → False := by
    intro z hzL hzR
    exact simple_paths_disjoint_of_unreachable pathB fullPath hnotBz z hzR hzL
  have hcL := simple_path_avoids_unreachable fullPath hnotCz
  have hcR := simple_path_avoids_unreachable pathB hnotCt
  let perm := simultaneousPathPerm (profile.a :: left) right
  have hpermA : perm profile.a = entry := by
    change simultaneousPathPerm (profile.a :: left) right profile.a = entry
    rw [simultaneousPathPerm_left _ _ hdisjoint profile.a (by simp)]
    exact private_entry_path_first_donor pathR hedge hfresh
  have hpermP : perm zeta = profile.a := by
    change simultaneousPathPerm (profile.a :: left) right zeta = profile.a
    rw [simultaneousPathPerm_left _ _ hdisjoint zeta fullPath.finish_mem]
    exact fullPath.formPerm_finish
  have hpermD : perm t = profile.b := by
    change simultaneousPathPerm (profile.a :: left) right t = profile.b
    rw [simultaneousPathPerm_right _ _ hdisjoint t pathB.finish_mem]
    exact pathB.formPerm_finish
  have hpermC : perm profile.c = profile.c :=
    simultaneousPathPerm_fixed _ _ _ hcL hcR
  apply low_private_entry_completion v hv X hXd hXe hmax p profile entry zeta t rho ell d m
    P D hentry hprivate hgainA hgainP hgainD hell hd hm hPshape hDshape hpartition
    hnewdisjoint hcoreC hrhoC perm hpermA hpermP hpermD hpermC
  intro i _ hiz hit _
  by_cases hiL : i ∈ profile.a :: left
  · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
    rw [simultaneousPathPerm_left _ _ hdisjoint i hiL]
    exact (fullPath.edge_to_successor i hiL hiz).le
  · by_cases hiR : i ∈ right
    · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
      rw [simultaneousPathPerm_right _ _ hdisjoint i hiR]
      exact (pathB.edge_to_successor i hiR hit).le
    · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
      rw [simultaneousPathPerm_fixed _ _ i hiL hiR]

theorem ThreePairProfile.core_card
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.core.card = 7 := by
  simpa [ThreePairProfile.core] using List.toFinset_card_of_nodup profile.distinct

/-- Two disjoint physical pairs and one reserved good leave exactly two of
the seven core goods. No valuation or order on those two residual goods is
needed for the private-entry construction. -/
theorem seven_goods_residual_pair
    {Good : Type*} [DecidableEq Good]
    (K P D : Finset Good) (d : Good)
    (hK : K.card = 7) (hP : P.card = 2) (hD : D.card = 2)
    (hPK : P ⊆ K) (hDK : D ⊆ K) (hdK : d ∈ K)
    (hPD : Disjoint P D) (hdP : d ∉ P) (hdD : d ∉ D) :
    ∃ m ell, m ≠ ell ∧ K \ (P ∪ D ∪ {d}) = {m, ell} := by
  have hdUnion : d ∉ P ∪ D := by simp only [Finset.mem_union, not_or]; exact ⟨hdP, hdD⟩
  have hdisjoint : Disjoint (P ∪ D) ({d} : Finset Good) :=
    Finset.disjoint_singleton_right.mpr hdUnion
  have hremoved : (P ∪ D ∪ {d}).card = 5 := by
    rw [Finset.card_union_of_disjoint hdisjoint, Finset.card_union_of_disjoint hPD,
      hP, hD, Finset.card_singleton]
  have hsubset : P ∪ D ∪ {d} ⊆ K :=
    Finset.union_subset (Finset.union_subset hPK hDK) (Finset.singleton_subset_iff.mpr hdK)
  have hcard := Finset.card_sdiff_add_card_eq_card hsubset
  rw [hremoved, hK] at hcard
  exact Finset.card_eq_two.mp (by omega)

set_option maxHeartbeats 400000 in
/-- The residual pair gives the exact physical four-pair partition after
one outside singleton is released. This proves the disjointness obligation
for every pair of recipient slots rather than assuming it. -/
theorem private_pair_partition_from_residual
    {Good : Type*} [DecidableEq Good]
    (K P D : Finset Good) (d m ell rho : Good)
    (hPK : P ⊆ K) (hDK : D ⊆ K) (hdK : d ∈ K)
    (hPD : Disjoint P D) (hdP : d ∉ P) (hdD : d ∉ D)
    (hmell : m ≠ ell) (hresidual : K \ (P ∪ D ∪ {d}) = {m, ell})
    (hrho : rho ∉ K) :
    m ∈ K ∧ ell ∈ K ∧
    {rho, ell} ∪ P ∪ D ∪ {d, m} = K ∪ {rho} ∧
    (∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, {d, m}] i)
        (![({rho, ell} : Finset Good), P, D, {d, m}] j)) := by
  have hmR : m ∈ K \ (P ∪ D ∪ {d}) := by rw [hresidual]; simp
  have hellR : ell ∈ K \ (P ∪ D ∪ {d}) := by rw [hresidual]; simp
  obtain ⟨hmK, hmOut⟩ := Finset.mem_sdiff.mp hmR
  obtain ⟨hellK, hellOut⟩ := Finset.mem_sdiff.mp hellR
  have hmP : m ∉ P := fun h => hmOut (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hmD : m ∉ D := fun h => hmOut (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hellP : ell ∉ P := fun h => hellOut (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hellD : ell ∉ D := fun h => hellOut (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have helld : ell ≠ d := fun h => hellOut (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hrhoP : rho ∉ P := fun h => hrho (hPK h)
  have hrhoD : rho ∉ D := fun h => hrho (hDK h)
  have hrhod : rho ≠ d := fun h => hrho (h.symm ▸ hdK)
  have hrhom : rho ≠ m := fun h => hrho (h.symm ▸ hmK)
  have hpart : {rho, ell} ∪ P ∪ D ∪ {d, m} = K ∪ {rho} := by
    ext g
    constructor
    · intro hg
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      rcases hg with (((hgr | hgl) | hgP) | hgD) | (hgd | hgm)
      · exact Or.inr hgr
      · exact Or.inl (hgl.symm ▸ hellK)
      · exact Or.inl (hPK hgP)
      · exact Or.inl (hDK hgD)
      · exact Or.inl (hgd.symm ▸ hdK)
      · exact Or.inl (hgm.symm ▸ hmK)
    · intro hg
      rcases Finset.mem_union.mp hg with hgK | hgr
      · by_cases hgP : g ∈ P
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgP))
        · by_cases hgD : g ∈ D
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hgD)
          · by_cases hgd : g = d
            · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hgd))
            · have hgOut : g ∉ P ∪ D ∪ {d} := by
                simp only [Finset.mem_union, Finset.mem_singleton, not_or]
                exact ⟨⟨hgP, hgD⟩, hgd⟩
              have hgR := Finset.mem_sdiff.mpr ⟨hgK, hgOut⟩
              rw [hresidual] at hgR
              rcases Finset.mem_insert.mp hgR with hgm | hgl
              · exact Finset.mem_union_right _
                  (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hgm)))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr hgl))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hgr)))))
  have hRP : Disjoint ({rho, ell} : Finset Good) P := by
    apply Finset.disjoint_left.mpr
    intro g hg hP
    rcases Finset.mem_insert.mp hg with h | h
    · exact hrhoP (h ▸ hP)
    · exact hellP ((Finset.mem_singleton.mp h) ▸ hP)
  have hRD : Disjoint ({rho, ell} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro g hg hD
    rcases Finset.mem_insert.mp hg with h | h
    · exact hrhoD (h ▸ hD)
    · exact hellD ((Finset.mem_singleton.mp h) ▸ hD)
  have hRM : Disjoint ({rho, ell} : Finset Good) {d, m} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hrhod, hrhom⟩, ⟨helld, hmell.symm⟩⟩
  have hPM : Disjoint P ({d, m} : Finset Good) := by
    simpa only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] using
      And.intro hdP hmP
  have hDM : Disjoint D ({d, m} : Finset Good) := by
    simpa only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] using
      And.intro hdD hmD
  refine ⟨hmK, hellK, hpart, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | assumption
    | exact hRP.symm
    | exact hRD.symm
    | exact hRM.symm
    | exact hPD.symm
    | exact hPM.symm
    | exact hDM.symm

/-- The opposing-path preferred-pair gadget. The residual goods are selected
from the actual seven-good core, the private entries and paths are obtained
from the old envy graph, and the result is a complete physical EFX allocation.
The proof first excludes high entries by the five-row assignment and then
uses the low four-row assignment. -/
theorem preferred_disjoint_pair_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a) (hb : ∀ w, ¬ Envy v X w profile.b)
    (zeta xi : Fin n) (hzeta : ∃ w, Envy v X w zeta) (hxi : ∃ w, Envy v X w xi)
    (hnotBz : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi)
    (hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (T P : Finset Good) (hPcard : P.card = 2)
    (hTP : Disjoint T P) (hTC : Disjoint T (X profile.c))
    (hPC : Disjoint P (X profile.c))
    (hpartition : T ∪ P ∪ X profile.c = profile.core)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) T)
    (hPsafe : DeletionSafe v (fun i => value v i (X i)) P)
    (hgainA : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (haccXi : AcceptsThree v xi (X profile.c) T P (X profile.c))
    (hTc : value v profile.c T ≤ v profile.c profile.d)
    (hPc : value v profile.c P ≤ v profile.c profile.d)
    (hec : v profile.c profile.e ≤ v profile.c profile.d)
    (t : Fin n) (hBt : Relation.ReflTransGen (Envy v X) profile.b t)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (D : Finset Good) (hDcore : D ⊆ profile.core) (hDcard : D.card = 2)
    (hPD : Disjoint P D) (hdD : profile.d ∉ D)
    (hgainD : value v t (X t) < value v t D) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  obtain ⟨entry, rho, hentry, hgainR, hprivate, hentryZ, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile
      ha hb zeta hzeta hnotBz hnotCz
  have hedge : Envy v X profile.a entry := by simpa [Envy, hentry] using hgainR
  have haEntry : Relation.ReflTransGen (Envy v X) profile.a entry :=
    Relation.ReflTransGen.head hedge Relation.ReflTransGen.refl
  have hlow := universal_private_entry_bound v hv X hXd hXe hmax p profile ha hb
    zeta xi hxi hnotAxi hnotCz hnotCxi T P hTP hTC hPC hpartition hTsafe hPsafe
    (old_bundle_safe v X hXe profile.c) hgainA hgainP.le haccXi hTc hPc hec hnone
    entry rho hentry haEntry hentryZ
  have hPcore : P ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
  have hdcore : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have hdP : profile.d ∉ P := by
    intro hd
    exact Finset.disjoint_left.mp hPC hd (by simp [profile.bundle_c])
  obtain ⟨m, ell, hmell, hresidual⟩ := seven_goods_residual_pair profile.core P D
    profile.d profile.core_card hPcard hDcard hPcore hDcore hdcore hPD hdP hdD
  have hrho := profile.singleton_outside_core hXd entry rho hentry
  obtain ⟨hmcore, hellcore, hpart, hdisjoint⟩ := private_pair_partition_from_residual
    profile.core P D profile.d m ell rho hPcore hDcore hdcore hPD hdP hdD hmell hresidual hrho
  have hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w} := by
    obtain ⟨u, w, _, hpair⟩ := Finset.card_eq_two.mp hPcard
    exact ⟨u, w, hPcore (by simp [hpair]), hPcore (by simp [hpair]), hpair⟩
  have hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w} := by
    obtain ⟨u, w, _, hpair⟩ := Finset.card_eq_two.mp hDcard
    exact ⟨u, w, hDcore (by simp [hpair]), hDcore (by simp [hpair]), hpair⟩
  have hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d :=
    dominant_menu_item_bounds_inventory v hnonneg profile.c T P profile.core
      profile.d profile.e (by simpa only [profile.bundle_c] using hpartition) hTc hPc hec
  have hrhoC : v profile.c rho ≤ value v profile.c {profile.d, m} := by
    have hdSub : ({profile.d} : Finset Good) ⊆ {profile.d, m} := by simp
    have hbound : v profile.c profile.d ≤ value v profile.c {profile.d, m} := by
      simpa only [value_singleton] using value_mono v hnonneg profile.c hdSub
    exact hlow.le.trans hbound
  obtain ⟨left, pathR⟩ := exists_simple_directed_path (Envy v X) hentryZ
  obtain ⟨right, pathB⟩ := exists_simple_directed_path (Envy v X) hBt
  exact hnone (low_private_entry_paths_completion v hv X hXd hXe hmax p profile ha
    entry zeta t rho ell profile.d m P D hentry hprivate hgainR hgainP hgainD
    hnotBz hnotCz hnotCt left right pathR pathB hellcore hdcore hmcore hPshape hDshape
    hpart hdisjoint hcoreC hrhoC)

/-- The regional residual-pair bound before the third pair owner is known
to be a source. Its pair can lie on either shifted path and is then moved
intact to its predecessor. Only the two endpoint donors are replaced. -/
theorem regional_residual_pair_bound_without_third_source
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (g : Good) (hg : g ∈ X profile.a)
    (hactive : value v xi (X xi) < value v xi {p, g})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (D : Finset Good) (hDsub : D ⊆ X profile.a ∪ X profile.b)
    (hDcard : D.card ≤ 2) (hgNot : g ∉ D) :
    value v i D ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hprefer : value v i (X i) < value v i D := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hxiNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.a
      profile.x profile.alpha profile.pair_a_ne profile.bundle_a
      ⟨xi, g, hreturn, hg, hactive⟩
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hi
  obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) hxi
  have hpaths := simple_paths_disjoint_of_unreachable pa pb hxiNotA
  have hpNot : p ∉ D := by
    intro hpD
    rcases Finset.mem_union.mp (hDsub hpD) with hpa | hpb
    · exact profile.free profile.a hpa
    · exact profile.free profile.b hpb
  have hDQ : Disjoint D ({p, g} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzD hzQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzg
    · subst z
      exact hpNot hzD
    · subst z
      exact hgNot hzD
  have hstock : D ∪ {p, g} ⊆ X profile.a ∪ X profile.b ∪ {p} := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzD | hzQ
    · exact Finset.mem_union_left _ (hDsub hzD)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
      rcases hzQ with hzp | hzg
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hzp)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hzg.symm ▸ hg))
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hgCore : g ∈ profile.core := profile.pair_a_subset_core hg
  have hDcore : D ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp (hDsub hz) with hzA | hzB
    · exact profile.pair_a_subset_core hzA
    · exact profile.pair_b_subset_core hzB
  have hsafeD : DeletionSafe v (fun j => value v j (X j)) D := by
    intro j z hz
    exact deletion_bound_card_le_two v j D _ (value_nonnegative v hnonneg j (X j))
      hDcard (fun w hw => profile.core_individual_bound v hv hXd hXe hmax j w (hDcore hw)) z hz
  exact two_path_safe_improvement v X hXd hXe hmax p profile.free profile.a profile.b
    i xi left right pa pb hpaths D {p, g} hDQ hstock hsafeD
    (profile.core_pair_safe v hv hXd hXe hmax p g hpCore hgCore) hprefer hactive.le

/-- A finite physical reassignment into pairs and singletons is complete EFX
when its three old pair donors are released and each observer covers the
actual pair tails. Singleton contents need no such tail bound. -/
theorem indexed_pairs_completion
    {n k : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (slot : Fin k → Fin n) (hslot : Function.Injective slot)
    (inventory tails : Finset Good)
    (hinventory : releasedGoods X perm (Finset.univ.image slot) = inventory)
    (blocks : Fin k → Finset Good) (hcover : Finset.univ.biUnion blocks = inventory)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (hreleaseA : ∃ j, perm (slot j) = profile.a)
    (hreleaseB : ∃ j, perm (slot j) = profile.b)
    (hreleaseC : ∃ j, perm (slot j) = profile.c)
    (hshape : ∀ j, (∃ z, blocks j = {z}) ∨
      ∃ u w, u ∈ tails ∧ w ∈ tails ∧ blocks j = {u, w})
    (hslotBound : ∀ j g, g ∈ tails → v (slot j) g ≤ value v (slot j) (blocks j))
    (hotherBound : ∀ i, (¬ ∃ j, slot j = i) →
      ∀ g ∈ tails, v i g ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hsub : ∀ j, blocks j ⊆ inventory := by
    intro j g hg
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩
  obtain ⟨Y, hYd, hYcomplete, hYslot, hYother⟩ :=
    indexed_physical_reassignment X hXd perm slot hslot inventory hinventory blocks hsub hdisjoint
  have hYshape : ∀ i, (∃ z, Y i = {z}) ∨
      ∃ u w, u ∈ tails ∧ w ∈ tails ∧ Y i = {u, w} := by
    intro i
    by_cases hi : ∃ j, slot j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hYslot]
      exact hshape j
    · have hneq (s : Fin n) (hs : ∃ j, perm (slot j) = s) : perm i ≠ s := by
        intro heq
        obtain ⟨j, hj⟩ := hs
        exact hi ⟨j, perm.injective (hj.trans heq.symm)⟩
      obtain ⟨z, hz⟩ := profile.singletons (perm i)
        (hneq profile.a hreleaseA) (hneq profile.b hreleaseB) (hneq profile.c hreleaseC)
      exact Or.inl ⟨z, (hYother i hi).trans hz⟩
  have hYbound : ∀ i g, g ∈ tails → v i g ≤ value v i (Y i) := by
    intro i g hg
    by_cases hi : ∃ j, slot j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hYslot]
      exact hslotBound j g hg
    · rw [hYother i hi]
      exact hotherBound i hi g hg
  exact ⟨Y, hYd, hYcomplete hcover.symm.le,
    efx_pairs_from_tail_bounds v hv Y tails hYshape hYbound⟩

theorem individual_le_pair_left
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent) (g h : Good) :
    v i g ≤ value v i {g, h} := by
  have hsub : ({g} : Finset Good) ⊆ {g, h} := by simp
  simpa only [value_singleton] using value_mono v hv i hsub

theorem released_core_with_singleton
    {Good : Type*} [DecidableEq Good] (A B C : Finset Good) (p r : Good) :
    {p} ∪ ({r} ∪ A ∪ B ∪ C) = (A ∪ B ∪ C ∪ {p}) ∪ {r} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_singleton]
  tauto

set_option maxHeartbeats 500000 in
/-- The four-pair private-entry allocation with an arbitrary final pair at
`c`. Its value, rather than a singled-out constituent, covers the actual core
tails. This includes the final pair allocation in the opposing-path proof. -/
theorem four_pairs_private_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (entry zeta t : Fin n) (rho ell : Good) (P D F : Finset Good)
    (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (hgainD : value v t (X t) ≤ value v t D)
    (hell : ell ∈ profile.core)
    (hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w})
    (hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w})
    (hFshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ F = {u, w})
    (hpartition : {rho, ell} ∪ P ∪ D ∪ F = profile.core ∪ {rho})
    (hnewdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, F] i)
        (![({rho, ell} : Finset Good), P, D, F] j))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ value v profile.c F)
    (hrhoC : v profile.c rho ≤ value v profile.c F)
    (perm : Equiv.Perm (Fin n))
    (hpermA : perm profile.a = entry) (hpermP : perm zeta = profile.a)
    (hpermD : perm t = profile.b) (hpermC : perm profile.c = profile.c)
    (hretained : ∀ i, i ≠ profile.a → i ≠ zeta → i ≠ t → i ≠ profile.c →
      value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hab := profile.ab
  have hac := profile.ac
  have hbc := profile.bc
  let slot : Fin 4 → Fin n := ![profile.a, zeta, t, profile.c]
  let blocks : Fin 4 → Finset Good := ![{rho, ell}, P, D, F]
  have hslot : Function.Injective slot := by
    intro i j hij
    have hper := congrArg perm hij
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hza : zeta ≠ profile.a := by
    intro heq
    exact hea (hpermA.symm.trans ((congrArg perm heq.symm).trans hpermP))
  have hta : t ≠ profile.a := by
    intro heq
    exact heb (hpermA.symm.trans ((congrArg perm heq.symm).trans hpermD))
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {rho} := by
    rw [releasedGoods_indexed, biUnion_fin_four]
    change pool X ∪ (X (perm profile.a) ∪ X (perm zeta) ∪ X (perm t) ∪
      X (perm profile.c)) = profile.core ∪ {rho}
    rw [hpermA, hpermP, hpermD, hpermC, hentry, profile.pool_eq,
      profile.core_eq_old_pairs]
    exact released_core_with_singleton _ _ _ p rho
  have hcover : Finset.univ.biUnion blocks = profile.core ∪ {rho} := by
    rw [biUnion_fin_four]
    exact hpartition
  have hshape : ∀ j, (∃ z, blocks j = {z}) ∨
      ∃ u w, u ∈ profile.core ∪ {rho} ∧ w ∈ profile.core ∪ {rho} ∧ blocks j = {u, w} := by
    intro j
    fin_cases j
    · exact Or.inr ⟨rho, ell, by simp, Finset.mem_union_left _ hell, rfl⟩
    · obtain ⟨u, w, hu, hw, hP⟩ := hPshape
      exact Or.inr ⟨u, w, Finset.mem_union_left _ hu, Finset.mem_union_left _ hw, hP⟩
    · obtain ⟨u, w, hu, hw, hD⟩ := hDshape
      exact Or.inr ⟨u, w, Finset.mem_union_left _ hu, Finset.mem_union_left _ hw, hD⟩
    · obtain ⟨u, w, hu, hw, hF⟩ := hFshape
      exact Or.inr ⟨u, w, Finset.mem_union_left _ hu, Finset.mem_union_left _ hw, hF⟩
  have hslotBound : ∀ j g, g ∈ profile.core ∪ {rho} →
      v (slot j) g ≤ value v (slot j) (blocks j) := by
    intro j g hg
    fin_cases j
    · change v profile.a g ≤ value v profile.a {rho, ell}
      have hrhoBound := individual_le_pair_left v hnonneg profile.a rho ell
      rcases Finset.mem_union.mp hg with hg | hg
      · exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans
          (hgainA.le.trans hrhoBound)
      · simpa only [Finset.mem_singleton.mp hg] using hrhoBound
    · change v zeta g ≤ value v zeta P
      rcases Finset.mem_union.mp hg with hg | hg
      · exact (profile.core_individual_bound v hv hXd hXe hmax zeta g hg).trans hgainP.le
      · simpa only [Finset.mem_singleton.mp hg] using (hprivate zeta hza).trans hgainP.le
    · change v t g ≤ value v t D
      rcases Finset.mem_union.mp hg with hg | hg
      · exact (profile.core_individual_bound v hv hXd hXe hmax t g hg).trans hgainD
      · simpa only [Finset.mem_singleton.mp hg] using (hprivate t hta).trans hgainD
    · change v profile.c g ≤ value v profile.c F
      rcases Finset.mem_union.mp hg with hg | hg
      · exact hcoreC g hg
      · simpa only [Finset.mem_singleton.mp hg] using hrhoC
  apply indexed_pairs_completion v hnonneg X hXd p profile perm slot hslot
    (profile.core ∪ {rho}) (profile.core ∪ {rho}) hinventory blocks hcover hnewdisjoint
    ⟨1, hpermP⟩ ⟨2, hpermD⟩ ⟨3, hpermC⟩ hshape hslotBound
  intro i hi g hg
  have hia : i ≠ profile.a := fun h => hi ⟨0, h.symm⟩
  have hiz : i ≠ zeta := fun h => hi ⟨1, h.symm⟩
  have hit : i ≠ t := fun h => hi ⟨2, h.symm⟩
  have hic : i ≠ profile.c := fun h => hi ⟨3, h.symm⟩
  have hfloor := hretained i hia hiz hit hic
  rcases Finset.mem_union.mp hg with hg | hg
  · exact (profile.core_individual_bound v hv hXd hXe hmax i g hg).trans hfloor
  · simpa only [Finset.mem_singleton.mp hg] using (hprivate i hia).trans hfloor

/-- Weak-endpoint variant of the low private-entry assignment: the second
endpoint may keep its old utility, including a zero-edge path at `b`. -/
theorem low_private_entry_completion_weak
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (entry zeta t : Fin n) (rho ell d m : Good) (P D : Finset Good)
    (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (hweakD : value v t (X t) ≤ value v t D)
    (hell : ell ∈ profile.core) (hd : d ∈ profile.core) (hm : m ∈ profile.core)
    (hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w})
    (hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w})
    (hpartition : {rho, ell} ∪ P ∪ D ∪ {d, m} = profile.core ∪ {rho})
    (hnewdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, {d, m}] i)
        (![({rho, ell} : Finset Good), P, D, {d, m}] j))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c d)
    (hrhoC : v profile.c rho ≤ value v profile.c {d, m})
    (perm : Equiv.Perm (Fin n))
    (hpermA : perm profile.a = entry) (hpermP : perm zeta = profile.a)
    (hpermD : perm t = profile.b) (hpermC : perm profile.c = profile.c)
    (hretained : ∀ i, i ≠ profile.a → i ≠ zeta → i ≠ t → i ≠ profile.c →
      value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  apply four_pairs_private_completion v hv X hXd hXe hmax p profile entry zeta t
    rho ell P D {d, m} hentry hprivate hgainA hgainP hweakD hell hPshape hDshape
    ⟨d, m, hd, hm, rfl⟩ hpartition hnewdisjoint _ hrhoC
    perm hpermA hpermP hpermD hpermC hretained
  intro g hg
  exact (hcoreC g hg).trans (individual_le_pair_left v (positive_nonnegative v hv) profile.c d m)

/-- The low-entry path construction permits the second endpoint to retain
its old utility; all physical inventory and singleton transfers remain exact. -/
theorem low_private_entry_paths_completion_weak
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a)
    (entry zeta t : Fin n) (rho ell d m : Good) (P D : Finset Good)
    (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (hweakD : value v t (X t) ≤ value v t D)
    (hnotBz : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (left right : List (Fin n))
    (pathR : SimpleDirectedPath (Envy v X) entry zeta left)
    (pathB : SimpleDirectedPath (Envy v X) profile.b t right)
    (hell : ell ∈ profile.core) (hd : d ∈ profile.core) (hm : m ∈ profile.core)
    (hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w})
    (hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w})
    (hpartition : {rho, ell} ∪ P ∪ D ∪ {d, m} = profile.core ∪ {rho})
    (hnewdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, {d, m}] i)
        (![({rho, ell} : Finset Good), P, D, {d, m}] j))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c d)
    (hrhoC : v profile.c rho ≤ value v profile.c {d, m}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨hea, _, _⟩ := profile.singleton_owner_distinct entry rho hentry
  have hfresh := simple_path_avoids_distinct_source pathR ha hea
  have hedge : Envy v X profile.a entry := by simpa [Envy, hentry] using hgainA
  have fullPath := SimpleDirectedPath.cons hedge pathR hfresh
  have hdisjoint : ∀ z, z ∈ profile.a :: left → z ∈ right → False := by
    intro z hzL hzR
    exact simple_paths_disjoint_of_unreachable pathB fullPath hnotBz z hzR hzL
  have hcL := simple_path_avoids_unreachable fullPath hnotCz
  have hcR := simple_path_avoids_unreachable pathB hnotCt
  let perm := simultaneousPathPerm (profile.a :: left) right
  have hpermA : perm profile.a = entry := by
    change simultaneousPathPerm (profile.a :: left) right profile.a = entry
    rw [simultaneousPathPerm_left _ _ hdisjoint profile.a (by simp)]
    exact private_entry_path_first_donor pathR hedge hfresh
  have hpermP : perm zeta = profile.a := by
    change simultaneousPathPerm (profile.a :: left) right zeta = profile.a
    rw [simultaneousPathPerm_left _ _ hdisjoint zeta fullPath.finish_mem]
    exact fullPath.formPerm_finish
  have hpermD : perm t = profile.b := by
    change simultaneousPathPerm (profile.a :: left) right t = profile.b
    rw [simultaneousPathPerm_right _ _ hdisjoint t pathB.finish_mem]
    exact pathB.formPerm_finish
  have hpermC : perm profile.c = profile.c :=
    simultaneousPathPerm_fixed _ _ _ hcL hcR
  apply low_private_entry_completion_weak v hv X hXd hXe hmax p profile entry zeta t rho ell d m
    P D hentry hprivate hgainA hgainP hweakD hell hd hm hPshape hDshape hpartition
    hnewdisjoint hcoreC hrhoC perm hpermA hpermP hpermD hpermC
  intro i _ hiz hit _
  by_cases hiL : i ∈ profile.a :: left
  · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
    rw [simultaneousPathPerm_left _ _ hdisjoint i hiL]
    exact (fullPath.edge_to_successor i hiL hiz).le
  · by_cases hiR : i ∈ right
    · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
      rw [simultaneousPathPerm_right _ _ hdisjoint i hiR]
      exact (pathB.edge_to_successor i hiR hit).le
    · change value v i (X i) ≤ value v i (X (simultaneousPathPerm (profile.a :: left) right i))
      rw [simultaneousPathPerm_fixed _ _ i hiL hiR]

namespace ThreePairProfile

def forkTriple {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) : Finset Good :=
  X profile.a ∪ {profile.beta}

theorem fork_partition {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.forkTriple ∪ {p, profile.y} ∪ X profile.c = profile.core := by
  ext g
  simp only [forkTriple, core, profile.bundle_a, profile.bundle_c, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem fork_disjoint {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (hXd : DisjointBundles X) :
    Disjoint profile.forkTriple {p, profile.y} ∧
    Disjoint profile.forkTriple (X profile.c) ∧
    Disjoint ({p, profile.y} : Finset Good) (X profile.c) := by
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hpb : p ≠ profile.beta := fun h => profile.free profile.b
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.b) h.symm) hbB)
  have hAP : Disjoint (X profile.a) ({p, profile.y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgP
    rcases Finset.mem_insert.mp hgP with hgp | hgy
    · exact profile.free profile.a (hgp ▸ hgA)
    · exact Finset.disjoint_left.mp (hXd profile.ab)
        ((Finset.mem_singleton.mp hgy) ▸ hgA) hyB
  have hbP : Disjoint ({profile.beta} : Finset Good) {p, profile.y} := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpb.symm, profile.pair_b_ne.symm⟩
  have hbC : Disjoint ({profile.beta} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_singleton_left.mpr
    intro hb
    exact Finset.disjoint_left.mp (hXd profile.bc) hbB hb
  have hPC : Disjoint ({p, profile.y} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgP hgC
    rcases Finset.mem_insert.mp hgP with hgp | hgy
    · exact profile.free profile.c (hgp ▸ hgC)
    · exact Finset.disjoint_left.mp (hXd profile.bc) hyB ((Finset.mem_singleton.mp hgy) ▸ hgC)
  exact ⟨Finset.disjoint_union_left.mpr ⟨hAP, hbP⟩,
    Finset.disjoint_union_left.mpr ⟨hXd profile.ac, hbC⟩, hPC⟩

theorem fork_pair_card {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    ({p, profile.y} : Finset Good).card = 2 := by
  have hpy : p ≠ profile.y := by
    intro heq
    exact profile.free profile.b (by simp [heq, profile.bundle_b])
  simp [hpy]

end ThreePairProfile

/-- The actual hypotheses of the opposing-path fork: two exclusive old
singleton endpoints, their two preferred pool pairs, a safe triple, and the
regional witness required if the complementary crossed pair is preferred. -/
structure ForkConfiguration
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  xi : Fin n
  zeta : Fin n
  source_a : ∀ w, ¬ Envy v X w profile.a
  source_b : ∀ w, ¬ Envy v X w profile.b
  xi_singleton : ∃ r, X xi = {r}
  zeta_singleton : ∃ r, X zeta = {r}
  reach_b_xi : Relation.ReflTransGen (Envy v X) profile.b xi
  reach_a_zeta : Relation.ReflTransGen (Envy v X) profile.a zeta
  not_a_xi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi
  not_c_xi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi
  not_b_zeta : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta
  not_c_zeta : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta
  gain_q : value v xi (X xi) < value v xi {p, profile.x}
  gain_p : value v zeta (X zeta) < value v zeta {p, profile.y}
  safe_triple : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple
  cross_observer :
    (∃ i, value v i (X i) < value v i {profile.alpha, profile.y}) →
    ∃ t, Relation.ReflTransGen (Envy v X) profile.b t ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.a t ∧
      value v t (X t) < value v t {profile.alpha, profile.y}

/-- The actual six menu exits and opposite-favourite splits force acceptance
of the old third pair and a common dominant good at all three critical rows. -/
theorem fork_common_dominance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hxiFav : v cfg.xi profile.e < v cfg.xi profile.d) :
    AcceptsThree v cfg.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c) ∧
    (∀ i, i = cfg.xi ∨ i = profile.b ∨ i = profile.c →
      value v i profile.forkTriple < v i profile.d ∧
      value v i {p, profile.y} < v i profile.d ∧ v i profile.e < v i profile.d) := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨left, pathA⟩ := exists_simple_directed_path (Envy v X) cfg.reach_a_zeta
  obtain ⟨right, pathB⟩ := exists_simple_directed_path (Envy v X) cfg.reach_b_xi
  have hdisjoint := simple_paths_disjoint_of_unreachable pathA pathB cfg.not_a_xi
  have hcL := simple_path_avoids_unreachable pathA cfg.not_c_zeta
  have hcR := simple_path_avoids_unreachable pathB cfg.not_c_xi
  have haR := simple_path_avoids_unreachable pathB cfg.not_a_xi
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hPsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hgainA : value v profile.a (X profile.a) ≤ value v profile.a profile.forkTriple :=
    value_mono v hnonneg profile.a (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)
  have hunique := opposing_menu_unique_acceptance v hnonneg X hXd hXe p profile hnone
    cfg.xi cfg.zeta left right pathA pathB hdisjoint hcL hcR profile.forkTriple
    {p, profile.y} hTP hTC hPC profile.fork_partition cfg.safe_triple hPsafe hgainA cfg.gain_p.le
  have hpy : p ≠ profile.y := Finset.card_pair_eq_two_iff.mp profile.fork_pair_card
  refine ⟨(hunique cfg.xi (Or.inl rfl)).2.2, ?_⟩
  apply opposing_menu_common_favourite v hv hgeneric X hXd hXe hmax p profile hnone
    cfg.xi right pathB haR hcR profile.forkTriple p profile.y profile.d profile.e hpy
    profile.pair_c_ne profile.bundle_c hTP _ _ _ cfg.safe_triple hgainA _ hxiFav
  · simpa only [profile.bundle_c] using hTC
  · simpa only [profile.bundle_c] using hPC
  · simpa only [profile.bundle_c] using profile.fork_partition
  · intro i hi
    exact ⟨(hunique i hi).1, (hunique i hi).2.1⟩

/-- Two disjoint paths from `a,c` and one direct source row at `b` give a
physical partial EFX improvement. The third pair owner may be envied. -/
theorem two_paths_and_direct_source_improvement
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ w, ¬ Envy v X w profile.b)
    (ra rc : Fin n)
    (hApath : Relation.ReflTransGen (Envy v X) profile.a ra)
    (hCpath : Relation.ReflTransGen (Envy v X) profile.c rc)
    (hnotCA : ¬ Relation.ReflTransGen (Envy v X) profile.c ra)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hAsafe : DeletionSafe v (fun i => value v i (X i)) A)
    (hBsafe : DeletionSafe v (fun i => value v i (X i)) B)
    (hCsafe : DeletionSafe v (fun i => value v i (X i)) C)
    (hgainA : value v ra (X ra) < value v ra A)
    (hgainB : value v profile.b (X profile.b) ≤ value v profile.b B)
    (hgainC : value v rc (X rc) ≤ value v rc C) : False := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hApath
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hCpath
  have hbL := simple_path_avoids_distinct_source pa hb profile.ab
  have hbR := simple_path_avoids_distinct_source pc hb profile.bc.symm
  have hACpaths : ∀ i, i ∈ left → i ∈ right → False := by
    intro i hiL hiR
    exact simple_paths_disjoint_of_unreachable pc pa hnotCA i hiR hiL
  apply three_path_menu_priority_contradiction v hv X hXd hXe hmax p profile
    ra profile.b rc left [profile.b] right pa (SimpleDirectedPath.single profile.b) pc
    _ hACpaths _ A B C hAB hAC hBC hsubset hAsafe hBsafe hCsafe
    (accepts_three_of_old_floor v _ A B C A hAsafe hBsafe hCsafe ra hgainA.le)
    (accepts_three_of_old_floor v _ A B C B hAsafe hBsafe hCsafe profile.b hgainB)
    (accepts_three_of_old_floor v _ A B C C hAsafe hBsafe hCsafe rc hgainC)
    ra (fun _ => hgainA.le) (fun _ => hgainB) (fun _ => hgainC)
    (Or.inl ⟨rfl, hgainA⟩)
  · intro i hiL hiB
    exact hbL ((List.mem_singleton.mp hiB) ▸ hiL)
  · intro i hiB hiR
    exact hbR ((List.mem_singleton.mp hiB) ▸ hiR)

theorem fork_b_pair_gain
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (p : Good) (profile : ThreePairProfile X p)
    (hdominant : value v profile.b {p, profile.y} < v profile.b profile.d) :
    value v profile.b (X profile.b) < value v profile.b {profile.d, profile.beta} := by
  have hy : v profile.b profile.y ≤ value v profile.b {p, profile.y} := by
    simpa only [Finset.pair_comm p profile.y] using
      individual_le_pair_left v hv profile.b profile.y p
  have hdb : profile.d ≠ profile.beta := by
    intro heq
    have hnames := profile.distinct
    simp [heq] at hnames
  simpa [profile.bundle_b, value, profile.pair_b_ne, hdb] using
    add_lt_add_right (hy.trans_lt hdominant) (v profile.b profile.beta)

/-- An observer reached from `c` cannot prefer a spoke using the other
third-pair good and an `a`-good. The two old paths and the improving direct
`b` pair construct an actual partial EFX improvement. -/
theorem fork_a_spoke_not_c_reached
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hdominantB : value v profile.b {p, profile.y} < v profile.b profile.d)
    (g : Good) (hgA : g ∈ X profile.a) (t : Fin n)
    (hCt : Relation.ReflTransGen (Envy v X) profile.c t)
    (hgain : value v t (X t) < value v t {profile.e, g}) : False := by
  have hnonneg := positive_nonnegative v hv
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hyK : profile.y ∈ profile.core := by simp [ThreePairProfile.core]
  have hdK : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have hbK : profile.beta ∈ profile.core := by simp [ThreePairProfile.core]
  have heK : profile.e ∈ profile.core := by simp [ThreePairProfile.core]
  have hgK : g ∈ profile.core := profile.pair_a_subset_core hgA
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_or, and_true] at hnames
  have hAB : Disjoint ({p, profile.y} : Finset Good) {profile.d, profile.beta} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hAC : Disjoint ({p, profile.y} : Finset Good) {profile.e, g} := by
    simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hgA
    rcases hgA with hg | hg
    all_goals subst g
    all_goals simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals aesop
  have hBC : Disjoint ({profile.d, profile.beta} : Finset Good) {profile.e, g} := by
    simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hgA
    rcases hgA with hg | hg
    all_goals subst g
    all_goals simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals aesop
  have hsubset : ({p, profile.y} : Finset Good) ∪ {profile.d, profile.beta} ∪
      {profile.e, g} ⊆ profile.core := by
    simp only [Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨⟨⟨hpK, hyK⟩, ⟨hdK, hbK⟩⟩, ⟨heK, hgK⟩⟩
  exact two_paths_and_direct_source_improvement v hnonneg X hXd hXe hmax p profile
    cfg.source_b cfg.zeta t cfg.reach_a_zeta hCt cfg.not_c_zeta
    {p, profile.y} {profile.d, profile.beta} {profile.e, g} hAB hAC hBC hsubset
    (profile.core_pair_safe v hv hXd hXe hmax p profile.y hpK hyK)
    (profile.core_pair_safe v hv hXd hXe hmax profile.d profile.beta hdK hbK)
    (profile.core_pair_safe v hv hXd hXe hmax profile.e g heK hgK)
    cfg.gain_p (fork_b_pair_gain v hnonneg X p profile hdominantB).le hgain.le

theorem fork_a_spoke_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p) (g : Good) (hgA : g ∈ X profile.a) :
    ({profile.e, g} : Finset Good).card = 2 ∧
    ({profile.e, g} : Finset Good) ⊆ profile.core ∧
    Disjoint ({p, profile.y} : Finset Good) {profile.e, g} ∧
    profile.d ∉ ({profile.e, g} : Finset Good) := by
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hge := goods_ne_of_distinct_bundles X hXd profile.ac hgA heC
  have hgd := goods_ne_of_distinct_bundles X hXd profile.ac hgA hdC
  have hgy := goods_ne_of_distinct_bundles X hXd profile.ab hgA hyB
  have hye := goods_ne_of_distinct_bundles X hXd profile.bc hyB heC
  have hpe : p ≠ profile.e := fun h => profile.free profile.c
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.c) h.symm) heC)
  have hpg : p ≠ g := fun h => profile.free profile.a
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.a) h.symm) hgA)
  refine ⟨by simp [hge.symm], ?_, ?_, ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨profile.pair_c_subset_core heC, profile.pair_a_subset_core hgA⟩
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨hpe, hpg⟩, ⟨hye, hgy.symm⟩⟩
  · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      And.intro profile.pair_c_ne hgd.symm

/-- The general physical pair gadget specialized to the fork's actual
pool pair and triple. All private-entry hypotheses are derived here. -/
theorem fork_preferred_pair_exit
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hacc : AcceptsThree v cfg.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c))
    (hTc : value v profile.c profile.forkTriple < v profile.c profile.d)
    (hPc : value v profile.c {p, profile.y} < v profile.c profile.d)
    (hec : v profile.c profile.e < v profile.c profile.d)
    (t : Fin n) (hBt : Relation.ReflTransGen (Envy v X) profile.b t)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (D : Finset Good) (hDcore : D ⊆ profile.core) (hDcard : D.card = 2)
    (hPD : Disjoint ({p, profile.y} : Finset Good) D) (hdD : profile.d ∉ D)
    (hgain : value v t (X t) < value v t D) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨rz, hrz⟩ := cfg.zeta_singleton
  obtain ⟨rx, hrx⟩ := cfg.xi_singleton
  have hzeta := singleton_has_envier v hv X hXd hXe hmax p profile.free cfg.zeta rz hrz
  have hxi := singleton_has_envier v hv X hXd hXe hmax p profile.free cfg.xi rx hrx
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hPsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hgainA : value v profile.a (X profile.a) ≤ value v profile.a profile.forkTriple :=
    value_mono v (positive_nonnegative v hv) profile.a
      (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)
  exact preferred_disjoint_pair_completion v hv X hXd hXe hmax p profile cfg.source_a
    cfg.source_b cfg.zeta cfg.xi hzeta hxi cfg.not_b_zeta cfg.not_c_zeta cfg.not_a_xi
    cfg.not_c_xi profile.forkTriple {p, profile.y} profile.fork_pair_card hTP hTC hPC
    profile.fork_partition cfg.safe_triple hPsafe hgainA cfg.gain_p hacc hTc.le hPc.le hec.le
    t hBt hnotCt D hDcore hDcard hPD hdD hgain

/-- Every preferred `a`-spoke lies in the exclusive `a` region: `c` ancestry
would give a partial Pareto improvement, and `b` ancestry activates the
complete private-entry pair gadget. -/
theorem fork_a_spoke_exclusive
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hacc : AcceptsThree v cfg.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c))
    (hTc : value v profile.c profile.forkTriple < v profile.c profile.d)
    (hPc : value v profile.c {p, profile.y} < v profile.c profile.d)
    (hec : v profile.c profile.e < v profile.c profile.d)
    (hPb : value v profile.b {p, profile.y} < v profile.b profile.d)
    (g : Good) (hgA : g ∈ X profile.a) (t : Fin n)
    (hgain : value v t (X t) < value v t {profile.e, g}) :
    Relation.ReflTransGen (Envy v X) profile.a t ∧
    ¬ Relation.ReflTransGen (Envy v X) profile.b t ∧
    ¬ Relation.ReflTransGen (Envy v X) profile.c t := by
  have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c t :=
    fun h => fork_a_spoke_not_c_reached v hv X hXd hXe hmax p profile cfg hPb g hgA t h hgain
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b t := by
    intro hBt
    obtain ⟨hcard, hcore, hPD, hdD⟩ := fork_a_spoke_geometry X hXd p profile g hgA
    exact hnone (fork_preferred_pair_exit v hv X hXd hXe hmax p profile cfg hacc
      hTc hPc hec t hBt hnotC {profile.e, g} hcore hcard hPD hdD hgain)
  have hA : Relation.ReflTransGen (Envy v X) profile.a t := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile t with hA | hB | hC
    · exact hA
    · exact (hnotB hB).elim
    · exact (hnotC hC).elim
  exact ⟨hA, hnotB, hnotC⟩

theorem accepts_two_pairs_and_own
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (own : Finset Good) (r s t u : Good)
    (hr : v i r ≤ value v i own) (hs : v i s ≤ value v i own)
    (ht : v i t ≤ value v i own) (hu : v i u ≤ value v i own) :
    AcceptsThree v i own {r, s} {t, u} own := by
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact pair_deletion_bound_at_observer v i r s (value v i own)
      (value_nonnegative v hv i own) hr hs g hg
  · subst S
    exact pair_deletion_bound_at_observer v i t u (value v i own)
      (value_nonnegative v hv i own) ht hu g hg
  · subst S
    exact value_mono v hv i (Finset.erase_subset g own)

set_option maxHeartbeats 400000 in
theorem ThreePairProfile.a_spoke_triple_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint ({p, profile.y} : Finset Good) {profile.d, profile.beta} ∧
    Disjoint ({p, profile.y} : Finset Good) (X profile.a ∪ {profile.e}) ∧
    Disjoint ({profile.d, profile.beta} : Finset Good) (X profile.a ∪ {profile.e}) ∧
    ({p, profile.y} : Finset Good) ∪ {profile.d, profile.beta} ∪
      (X profile.a ∪ {profile.e}) = profile.core ∧
    Disjoint (X profile.a ∪ {profile.e}) (X profile.b) ∧
    Disjoint (X profile.a ∪ {profile.e}) ({profile.d, p} : Finset Good) ∧
    Disjoint (X profile.b) ({profile.d, p} : Finset Good) ∧
    (X profile.a ∪ {profile.e}) ∪ X profile.b ∪ {profile.d, p} = profile.core := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [profile.bundle_a, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [profile.bundle_a, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · ext g
    clear hnames
    simp only [profile.bundle_a, ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp only [profile.bundle_a, profile.bundle_b, Finset.disjoint_union_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [profile.bundle_a, Finset.disjoint_union_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [profile.bundle_b, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · ext g
    clear hnames
    simp only [profile.bundle_a, profile.bundle_b, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- Some `a`-spoke is preferred. If neither were preferred, the safe triple
`A+e` would complete the allocation in either comparison with the dominant
core individual at `c`. Both alternatives are constructed physically. -/
theorem fork_exists_preferred_a_spoke
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hTc : value v profile.c profile.forkTriple < v profile.c profile.d)
    (hPc : value v profile.c {p, profile.y} < v profile.c profile.d)
    (hec : v profile.c profile.e < v profile.c profile.d)
    (hPb : value v profile.b {p, profile.y} < v profile.b profile.d) :
    ∃ g, g ∈ X profile.a ∧ ∃ t, value v t (X t) < value v t {profile.e, g} := by
  classical
  by_contra hnoneSpoke
  have hnonneg := positive_nonnegative v hv
  let S : Finset Good := X profile.a ∪ {profile.e}
  have hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d :=
    dominant_menu_item_bounds_inventory v hnonneg profile.c profile.forkTriple
      {p, profile.y} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using profile.fork_partition) hTc.le hPc.le hec.le
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have halphaA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hxe := goods_ne_of_distinct_bundles X hXd profile.ac hxA heC
  have hae := goods_ne_of_distinct_bundles X hXd profile.ac halphaA heC
  have hS : S = {profile.x, profile.alpha, profile.e} := by
    ext g
    simp only [S, profile.bundle_a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hsafeS : DeletionSafe v (fun i => value v i (X i)) S := by
    rw [hS]
    apply triple_safe v _ profile.x profile.alpha profile.e profile.pair_a_ne hxe hae
    · intro i
      simpa only [profile.bundle_a] using le_of_not_gt (cfg.source_a i)
    · intro i
      apply le_of_not_gt
      intro h
      exact hnoneSpoke ⟨profile.x, hxA, i, by simpa only [Finset.pair_comm] using h⟩
    · intro i
      apply le_of_not_gt
      intro h
      exact hnoneSpoke ⟨profile.alpha, halphaA, i, by simpa only [Finset.pair_comm] using h⟩
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hyK : profile.y ∈ profile.core := by simp [ThreePairProfile.core]
  have hdK : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have hbK : profile.beta ∈ profile.core := by simp [ThreePairProfile.core]
  have hsafeP := profile.core_pair_safe v hv hXd hXe hmax p profile.y hpK hyK
  have hsafeDB := profile.core_pair_safe v hv hXd hXe hmax profile.d profile.beta hdK hbK
  have hsafeDP := profile.core_pair_safe v hv hXd hXe hmax profile.d p hdK hpK
  have hgainB := fork_b_pair_gain v hnonneg X p profile hPb
  obtain ⟨hPDB, hPS, hDBS, hpartHigh, hSB, hSDP, hBDP, hpartLow⟩ :=
    profile.a_spoke_triple_geometry
  by_cases hhigh : v profile.c profile.d ≤ value v profile.c S
  · obtain ⟨left, pathA⟩ := exists_simple_directed_path (Envy v X) cfg.reach_a_zeta
    have hbL := simple_path_avoids_distinct_source pathA cfg.source_b profile.ab
    have hcL := simple_path_avoids_unreachable pathA cfg.not_c_zeta
    have hcB : profile.c ∉ [profile.b] := by simpa using profile.bc.symm
    have haccC : AcceptsThree v profile.c S {p, profile.y} {profile.d, profile.beta} S :=
      accepts_two_pairs_and_own v hnonneg profile.c S p profile.y profile.d profile.beta
        ((hcoreC p hpK).trans hhigh) ((hcoreC profile.y hyK).trans hhigh)
        hhigh ((hcoreC profile.beta hbK).trans hhigh)
    apply hnone
    apply two_path_menu_completion v hnonneg X hXd hXe p profile cfg.zeta profile.b
      left [profile.b] pathA (SimpleDirectedPath.single profile.b) _ hcL hcB
      {p, profile.y} {profile.d, profile.beta} S hPDB hPS hDBS hpartHigh
      hsafeP hsafeDB hsafeS
      (accepts_three_of_old_floor v _ _ _ _ _ hsafeP hsafeDB hsafeS cfg.zeta cfg.gain_p.le)
      (accepts_three_of_old_floor v _ _ _ _ _ hsafeP hsafeDB hsafeS profile.b hgainB.le) haccC
    intro i hiL hiB
    exact hbL ((List.mem_singleton.mp hiB) ▸ hiL)
  · have hlow : value v profile.c S ≤ v profile.c profile.d := (lt_of_not_ge hhigh).le
    have hgainA : value v profile.a (X profile.a) ≤ value v profile.a S :=
      value_mono v hnonneg profile.a (Finset.subset_union_left : X profile.a ⊆ S)
    have hsafeB := old_bundle_safe v X hXe profile.b
    have haccC0 : AcceptsThree v profile.c {profile.d, p} S {profile.d, p} (X profile.b) := by
      rw [profile.bundle_b]
      exact dominant_item_accepts_pair_split v hnonneg profile.c S profile.d p
        profile.y profile.beta hlow (hcoreC profile.y hyK) (hcoreC profile.beta hbK)
    have haccC : AcceptsThree v profile.c {profile.d, p} S (X profile.b) {profile.d, p} :=
      accepts_three_reorder v profile.c {profile.d, p} S {profile.d, p} (X profile.b)
        S (X profile.b) {profile.d, p} haccC0 (by
          intro A hA
          rcases hA with hA | hA | hA
          · exact Or.inl hA
          · exact Or.inr (Or.inr hA)
          · exact Or.inr (Or.inl hA))
    apply hnone
    apply two_path_menu_completion v hnonneg X hXd hXe p profile profile.a profile.b
      [profile.a] [profile.b] (SimpleDirectedPath.single profile.a)
      (SimpleDirectedPath.single profile.b) _ _ _ S (X profile.b) {profile.d, p}
      hSB hSDP hBDP hpartLow hsafeS hsafeB hsafeDP
      (accepts_three_of_old_floor v _ _ _ _ _ hsafeS hsafeB hsafeDP profile.a hgainA)
      (accepts_three_of_old_floor v _ _ _ _ _ hsafeS hsafeB hsafeDP profile.b le_rfl) haccC
    · intro i hiA hiB
      exact profile.ab ((List.mem_singleton.mp hiA).symm.trans (List.mem_singleton.mp hiB))
    · simpa using profile.ac.symm
    · simpa using profile.bc.symm

end EFXExcessFour

#print axioms EFXExcessFour.high_private_entry_completion
#print axioms EFXExcessFour.high_private_entry_paths_completion
#print axioms EFXExcessFour.universal_private_entry_bound
#print axioms EFXExcessFour.low_private_entry_paths_completion
#print axioms EFXExcessFour.preferred_disjoint_pair_completion
#print axioms EFXExcessFour.regional_residual_pair_bound_without_third_source
#print axioms EFXExcessFour.indexed_pairs_completion
#print axioms EFXExcessFour.four_pairs_private_completion
#print axioms EFXExcessFour.low_private_entry_completion_weak

#print axioms EFXExcessFour.low_private_entry_paths_completion_weak
#print axioms EFXExcessFour.fork_common_dominance
#print axioms EFXExcessFour.fork_a_spoke_not_c_reached
#print axioms EFXExcessFour.fork_a_spoke_exclusive
#print axioms EFXExcessFour.fork_exists_preferred_a_spoke
