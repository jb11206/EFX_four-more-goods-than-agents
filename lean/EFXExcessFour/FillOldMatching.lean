module

public import EFXExcessFour.OldMatchingExtraction

/-! Turn injective old-good maps and their three holes into actual allocations. -/

@[expose] public section

namespace EFXExcessFour

theorem old_matching_of_injection
    {Agent Good : Type*} [Fintype Good] [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (goods : Finset Good) (floor : Agent → ℝ) (holes : Finset Agent)
    (mu : {g : Good // g ∈ goods} → Agent) (hinj : Function.Injective mu)
    (hfloor : ∀ g, floor (mu g) ≤ v (mu g) g.val)
    (hholes : ∀ i, (¬ ∃ g, mu g = i) ↔ i ∈ holes) :
    ∃ M : Allocation Agent Good, OldSingletonMatching v goods floor holes M := by
  classical
  let M : Allocation Agent Good := fun i =>
    (Finset.univ.filter (fun g : {g : Good // g ∈ goods} => mu g = i)).image Subtype.val
  have hrow (g : {g : Good // g ∈ goods}) : M (mu g) = {g.val} := by
    ext z
    simp only [M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h, hmu, hval⟩
      have heq := hinj hmu
      exact hval.symm.trans (congrArg Subtype.val heq)
    · intro heq
      exact ⟨g, rfl, heq.symm⟩
  have hmem (i : Agent) (g : Good) : g ∈ M i → ∃ z : {g : Good // g ∈ goods}, mu z = i ∧ z.val = g := by
    intro hg
    obtain ⟨z, hz, hzg⟩ := Finset.mem_image.mp hg
    exact ⟨z, (Finset.mem_filter.mp hz).2, hzg⟩
  refine ⟨M, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro g hgi hgj
    obtain ⟨a, hai, hag⟩ := hmem i g hgi
    obtain ⟨b, hbj, hbg⟩ := hmem j g hgj
    have hab : a = b := Subtype.ext (hag.trans hbg.symm)
    exact hij (hai.symm.trans ((congrArg mu hab).trans hbj))
  · intro i hi
    apply Finset.ext
    intro g
    constructor
    · intro hg
      obtain ⟨z, hzi, _⟩ := hmem i g hg
      exact (((hholes i).mpr hi) ⟨z, hzi⟩).elim
    · intro hg
      exact (Finset.notMem_empty _ hg).elim
  · intro i hi
    have hex : ∃ g, mu g = i := by
      by_contra hnone
      exact hi ((hholes i).mp hnone)
    obtain ⟨g, rfl⟩ := hex
    exact ⟨g.val, g.property, hrow g⟩
  · intro i hi
    have hex : ∃ g, mu g = i := by
      by_contra hnone
      exact hi ((hholes i).mp hnone)
    obtain ⟨g, rfl⟩ := hex
    simpa only [hrow g, value_singleton] using hfloor g
  · intro g hg
    exact ⟨mu ⟨g, hg⟩, hrow ⟨g, hg⟩⟩

theorem fill_three_old_matching_holes
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (goods : Finset Good) (floor : Agent → ℝ)
    (s t e : Agent) (hst : s ≠ t) (hse : s ≠ e) (hte : t ≠ e)
    (M : Allocation Agent Good) (hM : OldSingletonMatching v goods floor {s, t, e} M)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAG : Disjoint A goods) (hBG : Disjoint B goods) (hCG : Disjoint C goods)
    (hfloorA : floor s ≤ value v s A) (hfloorB : floor t ≤ value v t B)
    (hfloorC : floor e ≤ value v e C) :
    ∃ Z : Allocation Agent Good, DisjointBundles Z ∧
      Z s = A ∧ Z t = B ∧ Z e = C ∧ (∀ i, floor i ≤ value v i (Z i)) ∧
      (∀ i, i ≠ s → i ≠ t → i ≠ e → ∃ g ∈ goods, Z i = {g}) ∧
      (∀ g ∈ goods, ∃ i, Z i = {g}) ∧
      (∀ i, Z i ⊆ A ∪ B ∪ C ∪ goods) := by
  have hOldSafe (D : Finset Good) (hDG : Disjoint D goods) (i : Agent) : Disjoint D (M i) := by
    apply Finset.disjoint_left.mpr
    intro g hgD hgM
    exact Finset.disjoint_left.mp hDG hgD (hM.membership i g hgM)
  let Y₁ := Function.update M s A
  let Y₂ := Function.update Y₁ t B
  let Z := Function.update Y₂ e C
  have hY₁ : DisjointBundles Y₁ := disjoint_update M hM.disjoint s A (fun i _ => hOldSafe A hAG i)
  have hY₂ : DisjointBundles Y₂ := by
    apply disjoint_update Y₁ hY₁ t B
    intro i _
    by_cases his : i = s
    · subst i
      simpa [Y₁] using hAB.symm
    · simpa only [Y₁, Function.update_of_ne his] using hOldSafe B hBG i
  have hZd : DisjointBundles Z := by
    apply disjoint_update Y₂ hY₂ e C
    intro i _
    by_cases hit : i = t
    · subst i
      simpa [Y₂] using hBC.symm
    · rw [show Y₂ i = Y₁ i by simp only [Y₂, Function.update_of_ne hit]]
      by_cases his : i = s
      · subst i
        simpa [Y₁] using hAC.symm
      · simpa only [Y₁, Function.update_of_ne his] using hOldSafe C hCG i
  have hs : Z s = A := by simp [Z, Y₂, Y₁, hst, hse]
  have ht : Z t = B := by simp [Z, Y₂, hte]
  have he : Z e = C := by simp [Z]
  have hsame (i : Agent) (his : i ≠ s) (hit : i ≠ t) (hie : i ≠ e) : Z i = M i := by
    simp only [Z, Y₂, Y₁, Function.update_of_ne hie, Function.update_of_ne hit, Function.update_of_ne his]
  have hsingles : ∀ i, i ≠ s → i ≠ t → i ≠ e → ∃ g ∈ goods, Z i = {g} := by
    intro i his hit hie
    obtain ⟨g, hg, hMi⟩ := hM.singletons i (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨his, hit, hie⟩)
    exact ⟨g, hg, (hsame i his hit hie).trans hMi⟩
  refine ⟨Z, hZd, hs, ht, he, ?_, hsingles, ?_, ?_⟩
  · intro i
    by_cases his : i = s
    · subst i
      simpa only [hs] using hfloorA
    by_cases hit : i = t
    · subst i
      simpa only [ht] using hfloorB
    by_cases hie : i = e
    · subst i
      simpa only [he] using hfloorC
    rw [hsame i his hit hie]
    exact hM.floor_le i (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨his, hit, hie⟩)
  · intro g hg
    obtain ⟨i, hMi⟩ := hM.covered g hg
    have hi : i ∉ ({s, t, e} : Finset Agent) := by
      intro hhole
      have hempty := hM.vacant i hhole
      have hgi : g ∈ M i := by rw [hMi]; simp
      rw [hempty] at hgi
      exact Finset.notMem_empty _ hgi
    have hne : i ≠ s ∧ i ≠ t ∧ i ≠ e := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hi
    exact ⟨i, (hsame i hne.1 hne.2.1 hne.2.2).trans hMi⟩
  · intro i g hg
    by_cases his : i = s
    · subst i
      rw [hs] at hg
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hg))
    by_cases hit : i = t
    · subst i
      rw [ht] at hg
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg))
    by_cases hie : i = e
    · subst i
      rw [he] at hg
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
    rw [hsame i his hit hie] at hg
    exact Finset.mem_union_right _ (hM.membership i g hg)

end EFXExcessFour

#print axioms EFXExcessFour.old_matching_of_injection
#print axioms EFXExcessFour.fill_three_old_matching_holes
