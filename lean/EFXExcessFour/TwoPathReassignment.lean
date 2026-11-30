module

public import EFXExcessFour.OpposingPaths

/-!
# Two safe path shifts with arbitrary retained old bundles

Only the two starting bundles and one free good supply new endpoint blocks.
Every other old bundle is transferred intact by the path permutation. In
particular this construction does not assume that a third large owner is
a source, and it does not assume that retained targets are singletons.
-/

@[expose] public section

namespace EFXExcessFour

theorem two_path_safe_reassignment
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (hp : Free X p)
    (a b ra rb : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) a ra left)
    (pb : SimpleDirectedPath (Envy v X) b rb right)
    (hdisjoint : ∀ i, i ∈ left → i ∈ right → False)
    (A B : Finset Good) (hAB : Disjoint A B)
    (hsubset : A ∪ B ⊆ X a ∪ X b ∪ {p})
    (hsafeA : DeletionSafe v (fun i => value v i (X i)) A)
    (hsafeB : DeletionSafe v (fun i => value v i (X i)) B)
    (hweakA : value v ra (X ra) ≤ value v ra A)
    (hweakB : value v rb (X rb) ≤ value v rb B) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (∀ i, value v i (X i) ≤ value v i (Y i)) ∧
      Y ra = A ∧ Y rb = B ∧
      (∀ i, i ∈ left → i ≠ ra → value v i (X i) < value v i (Y i)) ∧
      (∀ i, i ∈ right → i ≠ rb → value v i (X i) < value v i (Y i)) := by
  classical
  obtain ⟨perm, hpa, hpb, hedgeL, hedgeR, hfix⟩ :=
    disjoint_path_permutation pa pb hdisjoint
  have hrab : ra ≠ rb := by
    intro heq
    exact hdisjoint rb (heq ▸ pa.finish_mem) pb.finish_mem
  let rows : Finset (Fin n) := {ra, rb}
  let blocks : Allocation (Fin n) Good := fun i => if i = ra then A else B
  let Y := reassign X perm rows blocks
  have hYa : Y ra = A := by simp [Y, rows, blocks]
  have hYb : Y rb = B := by simp [Y, rows, blocks, hrab.symm]
  have hYother : ∀ i, i ≠ ra → i ≠ rb → Y i = X (perm i) := by
    intro i hia hib
    simp [Y, rows, hia, hib]
  have hstock : X a ∪ X b ∪ {p} ⊆ releasedGoods X perm rows := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgOld | hgP
    · rcases Finset.mem_union.mp hgOld with hga | hgb
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨ra, by simp [rows], by simpa only [hpa] using hga⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨rb, by simp [rows], by simpa only [hpb] using hgb⟩)
    · have hgp := Finset.mem_singleton.mp hgP
      subst g
      exact Finset.mem_union_left _ ((mem_pool X p).mpr hp)
  have hnew : ∀ i, i ∈ rows → blocks i ⊆ releasedGoods X perm rows := by
    intro i _ g hg
    apply hstock
    apply hsubset
    by_cases hia : i = ra
    · exact Finset.mem_union_left _ (by simpa [blocks, hia] using hg)
    · exact Finset.mem_union_right _ (by simpa [blocks, hia] using hg)
  have hpairwise : ∀ i, i ∈ rows → ∀ j, j ∈ rows → i ≠ j →
      Disjoint (blocks i) (blocks j) := by
    intro i hi j hj hij
    have hiCases : i = ra ∨ i = rb := by simpa [rows] using hi
    have hjCases : j = ra ∨ j = rb := by simpa [rows] using hj
    rcases hiCases with hia | hib
    · subst i
      rcases hjCases with hja | hjb
      · exact (hij hja.symm).elim
      · subst j
        simpa [blocks, hrab.symm] using hAB
    · subst i
      rcases hjCases with hja | hjb
      · subst j
        simpa [blocks, hrab.symm] using hAB.symm
      · exact (hij hjb.symm).elim
  have hYd : DisjointBundles Y := reassign_disjoint X hXd perm rows blocks hnew hpairwise
  have hfloor : ∀ i, value v i (X i) ≤ value v i (Y i) := by
    intro i
    by_cases hia : i = ra
    · subst i
      simpa only [hYa] using hweakA
    · by_cases hib : i = rb
      · subst i
        simpa only [hYb] using hweakB
      · rw [hYother i hia hib]
        by_cases hiL : i ∈ left
        · exact (hedgeL i hiL hia).le
        · by_cases hiR : i ∈ right
          · exact (hedgeR i hiR hib).le
          · rw [hfix i hiL hiR]
  have hYe : EFX v Y := by
    intro i j g hg
    apply le_trans _ (hfloor i)
    by_cases hja : j = ra
    · subst j
      rw [hYa] at hg ⊢
      exact hsafeA i g hg
    · by_cases hjb : j = rb
      · subst j
        rw [hYb] at hg ⊢
        exact hsafeB i g hg
      · rw [hYother j hja hjb] at hg ⊢
        exact hXe i (perm j) g hg
  refine ⟨Y, hYd, hYe, hfloor, hYa, hYb, ?_, ?_⟩
  · intro i hiL hia
    have hib : i ≠ rb := by
      intro heq
      exact hdisjoint rb (heq ▸ hiL) pb.finish_mem
    rw [hYother i hia hib]
    exact hedgeL i hiL hia
  · intro i hiR hib
    have hia : i ≠ ra := by
      intro heq
      exact hdisjoint ra pa.finish_mem (heq ▸ hiR)
    rw [hYother i hia hib]
    exact hedgeR i hiR hib

/-- The two physical endpoint blocks and intact old transfers give a strict
Pareto improvement, and hence contradict the original priority maximum. -/
theorem two_path_safe_improvement
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (hp : Free X p)
    (a b ra rb : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) a ra left)
    (pb : SimpleDirectedPath (Envy v X) b rb right)
    (hdisjoint : ∀ i, i ∈ left → i ∈ right → False)
    (A B : Finset Good) (hAB : Disjoint A B)
    (hsubset : A ∪ B ⊆ X a ∪ X b ∪ {p})
    (hsafeA : DeletionSafe v (fun i => value v i (X i)) A)
    (hsafeB : DeletionSafe v (fun i => value v i (X i)) B)
    (hgainA : value v ra (X ra) < value v ra A)
    (hweakB : value v rb (X rb) ≤ value v rb B) : False := by
  obtain ⟨Y, hYd, hYe, hfloor, hYa, _, _, _⟩ :=
    two_path_safe_reassignment v X hXd hXe p hp a b ra rb left right pa pb hdisjoint
      A B hAB hsubset hsafeA hsafeB hgainA.le hweakB
  apply hmax Y hYd hYe
  apply lex_improves_of_gain_before_losses ra (fun i _ => hfloor i)
  simpa only [hYa] using hgainA

end EFXExcessFour

#print axioms EFXExcessFour.two_path_safe_reassignment
#print axioms EFXExcessFour.two_path_safe_improvement
