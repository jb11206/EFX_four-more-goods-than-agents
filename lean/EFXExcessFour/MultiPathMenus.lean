module

public import EFXExcessFour.MarkedEdges

/-!
# Three physical old-path shifts

Three disjoint paths simultaneously release their starting bundles. This
module constructs their common permutation and instantiates the physical
three-block reassignment. The paths and all value comparisons refer to the
original allocation. Zero-length paths are permitted.
-/

@[expose] public section

namespace EFXExcessFour

/-- Simultaneously rotate three disjoint paths, with an explicit successor
edge at every nonterminal vertex and identity elsewhere. -/
theorem disjoint_three_path_permutation
    {Vertex : Type*} [DecidableEq Vertex] {Edge : Vertex → Vertex → Prop}
    {a b c x y z : Vertex} {left middle right : List Vertex}
    (pa : SimpleDirectedPath Edge a x left)
    (pb : SimpleDirectedPath Edge b y middle)
    (pc : SimpleDirectedPath Edge c z right)
    (hab : ∀ i, i ∈ left → i ∈ middle → False)
    (hac : ∀ i, i ∈ left → i ∈ right → False)
    (hbc : ∀ i, i ∈ middle → i ∈ right → False) :
    ∃ perm : Equiv.Perm Vertex,
      perm x = a ∧ perm y = b ∧ perm z = c ∧
      (∀ i, i ∈ left → i ≠ x → Edge i (perm i)) ∧
      (∀ i, i ∈ middle → i ≠ y → Edge i (perm i)) ∧
      (∀ i, i ∈ right → i ≠ z → Edge i (perm i)) ∧
      (∀ i, i ∉ left → i ∉ middle → i ∉ right → perm i = i) := by
  let perm : Equiv.Perm Vertex := left.formPerm * middle.formPerm * right.formPerm
  have hleft : ∀ i, i ∈ left → perm i = left.formPerm i := by
    intro i hi
    have hnM : i ∉ middle := fun hm => hab i hi hm
    have hnR : i ∉ right := fun hr => hac i hi hr
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hnR,
      List.formPerm_apply_of_notMem hnM]
  have hmiddle : ∀ i, i ∈ middle → perm i = middle.formPerm i := by
    intro i hi
    have hnR : i ∉ right := fun hr => hbc i hi hr
    have hnext : middle.formPerm i ∈ middle := List.formPerm_apply_mem_of_mem hi
    have hnL : middle.formPerm i ∉ left := fun hl => hab _ hl hnext
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hnR,
      List.formPerm_apply_of_notMem hnL]
  have hright : ∀ i, i ∈ right → perm i = right.formPerm i := by
    intro i hi
    have hnext : right.formPerm i ∈ right := List.formPerm_apply_mem_of_mem hi
    have hnL : right.formPerm i ∉ left := fun hl => hac _ hl hnext
    have hnM : right.formPerm i ∉ middle := fun hm => hbc _ hm hnext
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hnM,
      List.formPerm_apply_of_notMem hnL]
  refine ⟨perm, (hleft x pa.finish_mem).trans pa.formPerm_finish,
    (hmiddle y pb.finish_mem).trans pb.formPerm_finish,
    (hright z pc.finish_mem).trans pc.formPerm_finish, ?_, ?_, ?_, ?_⟩
  · intro i hi hix
    rw [hleft i hi]
    exact pa.edge_to_successor i hi hix
  · intro i hi hiy
    rw [hmiddle i hi]
    exact pb.edge_to_successor i hi hiy
  · intro i hi hiz
    rw [hright i hi]
    exact pc.edge_to_successor i hi hiz
  · intro i hnL hnM hnR
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hnR,
      List.formPerm_apply_of_notMem hnM, List.formPerm_apply_of_notMem hnL]

/-- A physical partial EFX menu at three disjoint old-path endpoints.
All other path vertices strictly gain. The result also records a weak old
utility floor for every nonendpoint, and completeness if the menu uses the
whole core. Endpoint acceptance is required against the actual menu only.
-/
theorem three_path_menu_reassignment
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n) (left middle right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pb : SimpleDirectedPath (Envy v X) profile.b rb middle)
    (pc : SimpleDirectedPath (Envy v X) profile.c rc right)
    (hab : ∀ i, i ∈ left → i ∈ middle → False)
    (hac : ∀ i, i ∈ left → i ∈ right → False)
    (hbc : ∀ i, i ∈ middle → i ∈ right → False)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (A ∪ B ∪ C = profile.core → Complete Y) ∧
      Y ra = A ∧ Y rb = B ∧ Y rc = C ∧
      (∀ i, i ≠ ra → i ≠ rb → i ≠ rc → value v i (X i) ≤ value v i (Y i)) ∧
      (∀ i, i ∈ left → i ≠ ra → value v i (X i) < value v i (Y i)) ∧
      (∀ i, i ∈ middle → i ≠ rb → value v i (X i) < value v i (Y i)) ∧
      (∀ i, i ∈ right → i ≠ rc → value v i (X i) < value v i (Y i)) := by
  obtain ⟨perm, hpa, hpb, hpc, hedgeL, hedgeM, hedgeR, hfix⟩ :=
    disjoint_three_path_permutation pa pb pc hab hac hbc
  have hfloor : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hia hib hic
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hia).le
    · by_cases hiM : i ∈ middle
      · exact (hedgeM i hiM hib).le
      · by_cases hiR : i ∈ right
        · exact (hedgeR i hiR hic).le
        · simp only [hfix i hiL hiM hiR, le_refl]
  obtain ⟨Y, hYd, hYe, hYcomplete, hYa, hYb, hYc, hYsame⟩ :=
    three_block_menu_reassignment v hv X hXd hXe p profile perm ra rb rc hpa hpb hpc
      A B C hAB hAC hBC hsubset hA hB hC haccA haccB haccC hfloor
  refine ⟨Y, hYd, hYe, hYcomplete, hYa, hYb, hYc, ?_, ?_, ?_, ?_⟩
  · intro i hia hib hic
    rw [hYsame i hia hib hic]
    exact hfloor i hia hib hic
  · intro i hi hia
    have hib : i ≠ rb := by
      intro heq
      subst i
      exact hab rb hi pb.finish_mem
    have hic : i ≠ rc := by
      intro heq
      subst i
      exact hac rc hi pc.finish_mem
    rw [hYsame i hia hib hic]
    exact hedgeL i hi hia
  · intro i hi hib
    have hia : i ≠ ra := by
      intro heq
      subst i
      exact hab ra pa.finish_mem hi
    have hic : i ≠ rc := by
      intro heq
      subst i
      exact hbc rc hi pc.finish_mem
    rw [hYsame i hia hib hic]
    exact hedgeM i hi hib
  · intro i hi hic
    have hia : i ≠ ra := by
      intro heq
      subst i
      exact hac ra pa.finish_mem hi
    have hib : i ≠ rb := by
      intro heq
      subst i
      exact hbc rb pb.finish_mem hi
    rw [hYsame i hia hib hic]
    exact hedgeR i hi hic

/-- The three-endpoint constructor yields the lexicographic contradiction
as soon as a specified earlier row gains and all earlier endpoints retain
their old floors. Internal path gains and all other floors are derived by
the constructor itself. -/
theorem three_path_menu_priority_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n) (left middle right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a ra left)
    (pb : SimpleDirectedPath (Envy v X) profile.b rb middle)
    (pc : SimpleDirectedPath (Envy v X) profile.c rc right)
    (hab : ∀ i, i ∈ left → i ∈ middle → False)
    (hac : ∀ i, i ∈ left → i ∈ right → False)
    (hbc : ∀ i, i ∈ middle → i ∈ right → False)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (gain : Fin n)
    (hpriorA : ra < gain → value v ra (X ra) ≤ value v ra A)
    (hpriorB : rb < gain → value v rb (X rb) ≤ value v rb B)
    (hpriorC : rc < gain → value v rc (X rc) ≤ value v rc C)
    (hgain : (gain = ra ∧ value v ra (X ra) < value v ra A) ∨
      (gain = rb ∧ value v rb (X rb) < value v rb B) ∨
      (gain = rc ∧ value v rc (X rc) < value v rc C) ∨
      (gain ∈ left ∧ gain ≠ ra) ∨ (gain ∈ middle ∧ gain ≠ rb) ∨
      (gain ∈ right ∧ gain ≠ rc)) : False := by
  obtain ⟨Y, hYd, hYe, _, hYa, hYb, hYc, hfloor, hleft, hmiddle, hright⟩ :=
    three_path_menu_reassignment v hv X hXd hXe p profile ra rb rc left middle right
      pa pb pc hab hac hbc A B C hAB hAC hBC hsubset hA hB hC haccA haccB haccC
  have hearly : ∀ i, i < gain → value v i (X i) ≤ value v i (Y i) := by
    intro i hi
    by_cases hia : i = ra
    · subst i
      simpa only [hYa] using hpriorA hi
    · by_cases hib : i = rb
      · subst i
        simpa only [hYb] using hpriorB hi
      · by_cases hic : i = rc
        · subst i
          simpa only [hYc] using hpriorC hi
        · exact hfloor i hia hib hic
  have hstrict : value v gain (X gain) < value v gain (Y gain) := by
    rcases hgain with ⟨hga, hgaValue⟩ | ⟨hgb, hgbValue⟩ | ⟨hgc, hgcValue⟩ |
      ⟨hgl, hglNe⟩ | ⟨hgm, hgmNe⟩ | ⟨hgr, hgrNe⟩
    · subst gain
      simpa only [hYa] using hgaValue
    · subst gain
      simpa only [hYb] using hgbValue
    · subst gain
      simpa only [hYc] using hgcValue
    · exact hleft gain hgl hglNe
    · exact hmiddle gain hgm hgmNe
    · exact hright gain hgr hgrNe
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses gain hearly hstrict)

end EFXExcessFour

#print axioms EFXExcessFour.disjoint_three_path_permutation
#print axioms EFXExcessFour.three_path_menu_reassignment
#print axioms EFXExcessFour.three_path_menu_priority_contradiction
