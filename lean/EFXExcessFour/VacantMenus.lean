module

public import EFXExcessFour.InitialCut

/-!
# Physical menus with one source vacancy

The three old source pairs are removed by an explicit permutation. Two
disjoint core blocks are installed and the third row is left genuinely
empty. Every other row keeps a permuted old singleton. The allocation need
not yet be EFX: it is the input to an actual alternating augmentation.
-/

@[expose] public section

namespace EFXExcessFour

theorem ThreePairProfile.two_good_subset_safe_coreMaximum
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (P : Finset Good) (hPcore : P ⊆ profile.core) (hPcard : P.card = 2) :
    DeletionSafe v (profile.coreMaximum v) P := by
  obtain ⟨g, h, _hne, hP⟩ := Finset.card_eq_two.mp hPcard
  subst P
  exact profile.pair_safe_at_coreMaximum v hv g h (hPcore (by simp)) (hPcore (by simp))

theorem ThreePairProfile.old_targets_safe_coreMaximum
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Nonnegative v) (i : Fin n) :
    DeletionSafe v (profile.coreMaximum v) (X i) := by
  by_cases hia : i = profile.a
  · subst i
    rw [profile.bundle_a]
    exact profile.pair_safe_at_coreMaximum v hv profile.x profile.alpha
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  by_cases hib : i = profile.b
  · subst i
    rw [profile.bundle_b]
    exact profile.pair_safe_at_coreMaximum v hv profile.y profile.beta
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  by_cases hic : i = profile.c
  · subst i
    rw [profile.bundle_c]
    exact profile.pair_safe_at_coreMaximum v hv profile.d profile.e
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  obtain ⟨g, hg⟩ := profile.singletons i hia hib hic
  rw [hg]
  exact singleton_safe v _ (profile.coreMaximum_nonnegative v hv) g

/-- Exact physical construction of two core blocks and an empty middle
source row. Every unused core good is proved free in the new allocation. -/
theorem physical_vacancy_menu
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (ra rb rc : Fin n)
    (hra : perm ra = profile.a) (hrb : perm rb = profile.b) (hrc : perm rc = profile.c)
    (A C : Finset Good) (hAC : Disjoint A C)
    (hAcore : A ⊆ profile.core) (hCcore : C ⊆ profile.core)
    (hAsafe : DeletionSafe v (profile.coreMaximum v) A)
    (hCsafe : DeletionSafe v (profile.coreMaximum v) C) :
    ∃ M : Allocation (Fin n) Good,
      DisjointBundles M ∧ M ra = A ∧ M rb = ∅ ∧ M rc = C ∧
      (∀ i, i ≠ ra → i ≠ rb → i ≠ rc → M i = X (perm i)) ∧
      (∀ i, DeletionSafe v (profile.coreMaximum v) (M i)) ∧
      (∀ g, g ∈ profile.core → g ∉ A → g ∉ C → Free M g) ∧
      (∀ t, t ≠ profile.a → t ≠ profile.b → t ≠ profile.c → M (perm.symm t) = X t) := by
  classical
  have hab : ra ≠ rb := fun heq =>
    profile.ab (hra.symm.trans ((congrArg perm heq).trans hrb))
  have hac : ra ≠ rc := fun heq =>
    profile.ac (hra.symm.trans ((congrArg perm heq).trans hrc))
  have hbc : rb ≠ rc := fun heq =>
    profile.bc (hrb.symm.trans ((congrArg perm heq).trans hrc))
  let rows : Finset (Fin n) := {ra, rb, rc}
  let blocks : Allocation (Fin n) Good := fun i => if i = ra then A else if i = rb then ∅ else C
  let M := reassign X perm rows blocks
  have hrow : ∀ i, i ∈ rows ↔ i = ra ∨ i = rb ∨ i = rc := by
    intro i
    simp only [rows, Finset.mem_insert, Finset.mem_singleton]
  have hba : blocks ra = A := by simp [blocks]
  have hbb : blocks rb = ∅ := by simp [blocks, hab.symm]
  have hbc' : blocks rc = C := by simp [blocks, hac.symm, hbc.symm]
  have hrelease : releasedGoods X perm rows = profile.core := by
    ext g
    change g ∈ pool X ∪ rows.biUnion (fun i => X (perm i)) ↔ g ∈ profile.core
    rw [profile.pool_eq, profile.core_eq_old_pairs]
    constructor
    · intro hg
      rcases Finset.mem_union.mp hg with hg | hg
      · exact Finset.mem_union_right _ hg
      · obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
        rcases (hrow i).mp hi with rfl | rfl | rfl
        · rw [hra] at hgi
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hgi))
        · rw [hrb] at hgi
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hgi))
        · rw [hrc] at hgi
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hgi)
    · intro hg
      rcases Finset.mem_union.mp hg with hg | hg
      · apply Finset.mem_union_right
        rcases Finset.mem_union.mp hg with hg | hgC
        · rcases Finset.mem_union.mp hg with hgA | hgB
          · exact Finset.mem_biUnion.mpr ⟨ra, (hrow ra).mpr (Or.inl rfl), by rwa [hra]⟩
          · exact Finset.mem_biUnion.mpr ⟨rb, (hrow rb).mpr (Or.inr (Or.inl rfl)), by rwa [hrb]⟩
        · exact Finset.mem_biUnion.mpr ⟨rc, (hrow rc).mpr (Or.inr (Or.inr rfl)), by rwa [hrc]⟩
      · exact Finset.mem_union_left _ hg
  have hnew : ∀ i, i ∈ rows → blocks i ⊆ releasedGoods X perm rows := by
    intro i hi
    rw [hrelease]
    rcases (hrow i).mp hi with rfl | rfl | rfl
    · simpa only [hba] using hAcore
    · simp only [hbb, Finset.empty_subset]
    · simpa only [hbc'] using hCcore
  have hpairs : ∀ i, i ∈ rows → ∀ j, j ∈ rows → i ≠ j →
      Disjoint (blocks i) (blocks j) := by
    intro i hi j hj hij
    rcases (hrow i).mp hi with rfl | rfl | rfl <;>
      rcases (hrow j).mp hj with rfl | rfl | rfl
    · exact (hij rfl).elim
    · simp only [hba, hbb, Finset.disjoint_empty_right]
    · simpa only [hba, hbc'] using hAC
    · simp only [hbb, hba, Finset.disjoint_empty_left]
    · exact (hij rfl).elim
    · simp only [hbb, hbc', Finset.disjoint_empty_left]
    · simpa only [hbc', hba] using hAC.symm
    · simp only [hbc', hbb, Finset.disjoint_empty_right]
    · exact (hij rfl).elim
  have hMd : DisjointBundles M := reassign_disjoint X hXd perm rows blocks hnew hpairs
  have hMa : M ra = A := by simp [M, rows, hba]
  have hMb : M rb = ∅ := by simp [M, rows, hbb]
  have hMc : M rc = C := by simp [M, rows, hbc']
  have hother : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc → M i = X (perm i) := by
    intro i hia hib hic
    simp [M, rows, hia, hib, hic]
  have hsingle : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc → ∃ g, X (perm i) = {g} := by
    intro i hia hib hic
    apply profile.singletons
    · exact fun heq => hia (perm.injective (heq.trans hra.symm))
    · exact fun heq => hib (perm.injective (heq.trans hrb.symm))
    · exact fun heq => hic (perm.injective (heq.trans hrc.symm))
  refine ⟨M, hMd, hMa, hMb, hMc, hother, ?_, ?_, ?_⟩
  · intro i
    by_cases hia : i = ra
    · subst i
      exact hMa.symm ▸ hAsafe
    by_cases hib : i = rb
    · subst i
      rw [hMb]
      intro j g hg
      exact (Finset.notMem_empty g hg).elim
    by_cases hic : i = rc
    · subst i
      exact hMc.symm ▸ hCsafe
    rw [hother i hia hib hic]
    exact profile.old_targets_safe_coreMaximum v hv (perm i)
  · intro g hg hga hgc i hgi
    by_cases hia : i = ra
    · subst i
      exact hga (hMa ▸ hgi)
    by_cases hib : i = rb
    · subst i
      rw [hMb] at hgi
      exact Finset.notMem_empty g hgi
    by_cases hic : i = rc
    · subst i
      exact hgc (hMc ▸ hgi)
    obtain ⟨z, hz⟩ := hsingle i hia hib hic
    have hgz : g = z := by simpa only [hother i hia hib hic, hz, Finset.mem_singleton] using hgi
    exact profile.singleton_outside_core hXd (perm i) z hz (hgz ▸ hg)
  · intro t hta htb htc
    have hia : perm.symm t ≠ ra := by
      intro heq
      have hval := congrArg perm heq
      exact hta (by simpa only [Equiv.apply_symm_apply, hra] using hval)
    have hib : perm.symm t ≠ rb := by
      intro heq
      have hval := congrArg perm heq
      exact htb (by simpa only [Equiv.apply_symm_apply, hrb] using hval)
    have hic : perm.symm t ≠ rc := by
      intro heq
      have hval := congrArg perm heq
      exact htc (by simpa only [Equiv.apply_symm_apply, hrc] using hval)
    rw [hother _ hia hib hic, Equiv.apply_symm_apply]

end EFXExcessFour

#print axioms EFXExcessFour.physical_vacancy_menu
