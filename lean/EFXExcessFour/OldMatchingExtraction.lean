module

public import EFXExcessFour.OverlappingCapture

/-! Old-only matchings with exact vacant rows and physical good inventories. -/

@[expose] public section

namespace EFXExcessFour

theorem injection_vacancy_card
    {Goods Agent : Type*} [Fintype Goods] [Fintype Agent] [DecidableEq Agent]
    (mu : Goods → Agent) (hinj : Function.Injective mu) (holes : Finset Agent)
    (hholes : ∀ i, (¬ ∃ g, mu g = i) ↔ i ∈ holes) :
    Fintype.card Agent = Fintype.card Goods + holes.card := by
  classical
  have hpartition : (Finset.univ.image mu) ∪ holes = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hi : i ∈ holes
    · simp [hi]
    · have hex : ∃ g, mu g = i := by
        by_contra hnone
        exact hi ((hholes i).mp hnone)
      simp [hex]
  have hdisjoint : Disjoint (Finset.univ.image mu) holes := by
    apply Finset.disjoint_left.mpr
    intro i hi hhole
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
    exact ((hholes (mu g)).mpr hhole) ⟨g, rfl⟩
  have hcard := congrArg Finset.card hpartition
  rw [Finset.card_union_of_disjoint hdisjoint,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ] at hcard
  exact hcard.symm

structure OldSingletonMatching {Agent Good : Type*}
    (v : Valuation Agent Good) (goods : Finset Good) (floor : Agent → ℝ)
    (holes : Finset Agent) (M : Allocation Agent Good) : Prop where
  disjoint : DisjointBundles M
  vacant : ∀ i ∈ holes, M i = ∅
  singletons : ∀ i, i ∉ holes → ∃ g ∈ goods, M i = {g}
  floor_le : ∀ i, i ∉ holes → floor i ≤ value v i (M i)
  covered : ∀ g ∈ goods, ∃ i, M i = {g}

theorem OldSingletonMatching.membership
    {Agent Good : Type*} [DecidableEq Agent]
    {v : Valuation Agent Good} {goods : Finset Good} {floor : Agent → ℝ}
    {holes : Finset Agent} {M : Allocation Agent Good}
    (hM : OldSingletonMatching v goods floor holes M)
    (i : Agent) (g : Good) (hg : g ∈ M i) : g ∈ goods := by
  by_cases hi : i ∈ holes
  · rw [hM.vacant i hi] at hg
    exact (Finset.notMem_empty _ hg).elim
  · obtain ⟨z, hz, hMi⟩ := hM.singletons i hi
    have heq : g = z := by simpa only [hMi, Finset.mem_singleton] using hg
    exact heq.symm ▸ hz

theorem OldSingletonMatching.injection
    {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] [DecidableEq Good]
    {v : Valuation Agent Good} {goods : Finset Good} {floor : Agent → ℝ}
    {holes : Finset Agent} {M : Allocation Agent Good}
    (hM : OldSingletonMatching v goods floor holes M) :
    ∃ mu : {g : Good // g ∈ goods} → Agent,
      Function.Injective mu ∧
      (∀ g, floor (mu g) ≤ v (mu g) g.val) ∧
      (∀ i, (¬ ∃ g, mu g = i) ↔ i ∈ holes) ∧
      Fintype.card Agent = Fintype.card {g : Good // g ∈ goods} + holes.card := by
  classical
  choose recipient hrecipient using (fun g : {g : Good // g ∈ goods} => hM.covered g.val g.property)
  have hinj : Function.Injective recipient := by
    intro g h heq
    apply Subtype.ext
    exact Finset.singleton_inj.mp ((hrecipient g).symm.trans
      ((congrArg M heq).trans (hrecipient h)))
  have havoid (g : {g : Good // g ∈ goods}) : recipient g ∉ holes := by
    intro hhole
    have hempty := hM.vacant (recipient g) hhole
    rw [hrecipient g] at hempty
    have hg : g.val ∈ ({g.val} : Finset Good) := Finset.mem_singleton_self _
    rw [hempty] at hg
    exact Finset.notMem_empty _ hg
  have hholes (i : Agent) : (¬ ∃ g, recipient g = i) ↔ i ∈ holes := by
    constructor
    · intro hnone
      by_contra hi
      obtain ⟨g, hg, hMi⟩ := hM.singletons i hi
      let gg : {g : Good // g ∈ goods} := ⟨g, hg⟩
      apply hnone
      refine ⟨gg, ?_⟩
      by_contra hne
      have hd := hM.disjoint hne
      rw [hrecipient gg, hMi] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    · rintro hi ⟨g, rfl⟩
      exact havoid g hi
  have hpartition : (Finset.univ.image recipient) ∪ holes = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hi : i ∈ holes
    · simp [hi]
    · have hex : ∃ g, recipient g = i := by
        by_contra hnone
        exact hi ((hholes i).mp hnone)
      simp [hex]
  have hdisjoint : Disjoint (Finset.univ.image recipient) holes := by
    apply Finset.disjoint_left.mpr
    intro i hi hhole
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
    exact havoid g hhole
  have hcard := congrArg Finset.card hpartition
  rw [Finset.card_union_of_disjoint hdisjoint,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ] at hcard
  refine ⟨recipient, hinj, ?_, hholes, hcard.symm⟩
  intro g
  simpa only [hrecipient g, value_singleton] using hM.floor_le (recipient g) (havoid g)

/-- Remove the old pair holder and the new terminal after shifting only
the current singleton path. The resulting old-only matching has exactly
these two holes and omits exactly the exposed old good z. -/
theorem extract_old_matching_from_capture
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (holder source guard : Agent) (hshape : OnePairShape core old X holder)
    (z : Good) (hsource : X source = {z})
    (vertices : List Agent) (path : SimpleDirectedPath (Envy v X) source guard vertices)
    (hholder : holder ∉ vertices) :
    holder ≠ guard ∧ ∃ O : Allocation Agent Good,
      OldSingletonMatching v (old.erase z) floor {holder, guard} O := by
  classical
  let perm : Equiv.Perm Agent := vertices.formPerm
  have hpGuard : perm guard = source := path.formPerm_finish
  have hpHolder : perm holder = holder := List.formPerm_apply_of_notMem hholder
  have hholderGuard : holder ≠ guard := fun heq => hholder (heq.symm ▸ path.finish_mem)
  let O : Allocation Agent Good := fun i =>
    if i = holder ∨ i = guard then ∅ else X (perm i)
  have hsub (i : Agent) : O i ⊆ X (perm i) := by
    by_cases hi : i = holder ∨ i = guard
    · simp only [O, ite_eq_left hi]
      exact Finset.empty_subset _
    · simp only [O, ite_eq_right hi]
      exact Finset.Subset.refl _
  have hdisj : DisjointBundles O := by
    intro i j hij
    exact (hX.disjoint (fun heq => hij (perm.injective heq))).mono (hsub i) (hsub j)
  refine ⟨hholderGuard, O, ⟨hdisj, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    have hi' : i = holder ∨ i = guard := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
    simp only [O, ite_eq_left hi']
  · intro i hi
    have hi' : ¬ (i = holder ∨ i = guard) := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
    have hip : perm i ≠ holder := fun heq => hi' (Or.inl (perm.injective (heq.trans hpHolder.symm)))
    have his : perm i ≠ source := fun heq => hi' (Or.inr (perm.injective (heq.trans hpGuard.symm)))
    obtain ⟨g, hg, hXg⟩ := hshape.2.2 (perm i) hip
    have hgz : g ≠ z := by
      intro heq
      have hd := hX.disjoint his
      rw [hXg, hsource, heq] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    exact ⟨g, Finset.mem_erase.mpr ⟨hgz, hg⟩, by simp only [O, ite_eq_right hi', hXg]⟩
  · intro i hi
    have hi' : ¬ (i = holder ∨ i = guard) := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
    rw [show O i = X (perm i) by simp only [O, ite_eq_right hi']]
    by_cases hiPath : i ∈ vertices
    · exact (hX.floor_le i).trans (path.edge_to_successor i hiPath (fun heq => hi' (Or.inr heq))).le
    · rw [show perm i = i from List.formPerm_apply_of_notMem hiPath]
      exact hX.floor_le i
  · intro g hg
    obtain ⟨hgz, hgOld⟩ := Finset.mem_erase.mp hg
    obtain ⟨i, hXi⟩ := hX.old_covered g hgOld
    have hih : i ≠ holder := by
      intro heq
      have hc := hshape.1
      rw [← heq, hXi] at hc
      simp at hc
    have his : i ≠ source := by
      intro heq
      have heqGoods := Finset.singleton_inj.mp (hXi.symm.trans ((congrArg X heq).trans hsource))
      exact hgz heqGoods
    have hpre : ¬ (perm.symm i = holder ∨ perm.symm i = guard) := by
      rintro (heq | heq)
      · apply hih
        calc
          i = perm (perm.symm i) := (perm.apply_symm_apply i).symm
          _ = perm holder := congrArg perm heq
          _ = holder := hpHolder
      · apply his
        calc
          i = perm (perm.symm i) := (perm.apply_symm_apply i).symm
          _ = perm guard := congrArg perm heq
          _ = source := hpGuard
    refine ⟨perm.symm i, ?_⟩
    simp only [O, ite_eq_right hpre, perm.apply_symm_apply, hXi]

end EFXExcessFour

#print axioms EFXExcessFour.OldSingletonMatching.injection
#print axioms EFXExcessFour.extract_old_matching_from_capture
