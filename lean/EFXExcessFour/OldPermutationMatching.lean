module

public import EFXExcessFour.OldMatchingExtraction
public import EFXExcessFour.SingletonRows

/-! Exact old-good inventories obtained by cutting physical permutations. -/

@[expose] public section

namespace EFXExcessFour

def oldPermutationMatching {Agent Good : Type*} [DecidableEq Agent]
    (old : Agent → Good) (perm : Equiv.Perm Agent) (holes : Finset Agent) : Allocation Agent Good :=
  fun i => if i ∈ holes then ∅ else {old (perm i)}

theorem oldPermutationMatching_valid
    {Agent Good : Type*} [Fintype Agent] [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (old : Agent → Good) (hinj : Function.Injective old)
    (perm : Equiv.Perm Agent) (holes : Finset Agent) (floor : Agent → ℝ)
    (hfloor : ∀ i, i ∉ holes → floor i ≤ v i (old (perm i))) :
    OldSingletonMatching v
      ((Finset.univ.image old) \ (holes.image (fun i => old (perm i)))) floor holes
      (oldPermutationMatching old perm holes) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ holes
    · simp only [oldPermutationMatching, ite_eq_left hi]
      exact Finset.disjoint_empty_left _
    · by_cases hj : j ∈ holes
      · simp only [oldPermutationMatching, ite_eq_left hj]
        exact Finset.disjoint_empty_right _
      · simp only [oldPermutationMatching, ite_eq_right hi, ite_eq_right hj]
        exact Finset.disjoint_singleton.mpr (fun heq => hij (perm.injective (hinj heq)))
  · intro i hi
    simp only [oldPermutationMatching, ite_eq_left hi]
  · intro i hi
    refine ⟨old (perm i), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨perm i, Finset.mem_univ _, rfl⟩
    · rintro hg
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hg
      exact hi ((perm.injective (hinj hji)) ▸ hj)
    · simp only [oldPermutationMatching, ite_eq_right hi]
  · intro i hi
    simpa only [oldPermutationMatching, ite_eq_right hi, value_singleton] using hfloor i hi
  · intro g hg
    obtain ⟨hgOld, hgMissing⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨i, _, hgi⟩ := Finset.mem_image.mp hgOld
    have hi : perm.symm i ∉ holes := by
      intro hhole
      apply hgMissing
      exact Finset.mem_image.mpr ⟨perm.symm i, hhole, by simpa only [perm.apply_symm_apply] using hgi⟩
    refine ⟨perm.symm i, ?_⟩
    simp only [oldPermutationMatching, ite_eq_right hi, perm.apply_symm_apply, hgi]

theorem OldSingletonMatching.remove_good
    {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    {v : Valuation Agent Good} {goods : Finset Good} {floor : Agent → ℝ}
    {holes : Finset Agent} {M : Allocation Agent Good}
    (hM : OldSingletonMatching v goods floor holes M) (z : Good) (hz : z ∈ goods) :
    ∃ (owner : Agent) (O : Allocation Agent Good), owner ∉ holes ∧ M owner = {z} ∧
      OldSingletonMatching v (goods.erase z) floor (insert owner holes) O := by
  obtain ⟨owner, howner⟩ := hM.covered z hz
  have hownerNot : owner ∉ holes := by
    intro hhole
    have hempty := hM.vacant owner hhole
    have hzOwn : z ∈ M owner := by rw [howner]; simp
    rw [hempty] at hzOwn
    exact Finset.notMem_empty _ hzOwn
  let O : Allocation Agent Good := Function.update M owner ∅
  have hsame (i : Agent) (hi : i ≠ owner) : O i = M i := by
    simp only [O, Function.update_of_ne hi]
  have hOd : DisjointBundles O := by
    apply disjoint_update M hM.disjoint owner ∅
    intro i _
    exact Finset.disjoint_empty_left _
  refine ⟨owner, O, hownerNot, howner, ⟨hOd, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with heq | hi
    · subst i
      simp [O]
    · by_cases heq : i = owner
      · subst i
        simp [O]
      · rw [hsame i heq]
        exact hM.vacant i hi
  · intro i hi
    have hio : i ≠ owner := fun heq => hi (Finset.mem_insert.mpr (Or.inl heq))
    have hiH : i ∉ holes := fun hm => hi (Finset.mem_insert_of_mem hm)
    obtain ⟨g, hg, hMi⟩ := hM.singletons i hiH
    have hgz : g ≠ z := by
      intro heq
      have hd := hM.disjoint hio
      rw [hMi, howner, heq] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    exact ⟨g, Finset.mem_erase.mpr ⟨hgz, hg⟩, (hsame i hio).trans hMi⟩
  · intro i hi
    have hio : i ≠ owner := fun heq => hi (Finset.mem_insert.mpr (Or.inl heq))
    rw [hsame i hio]
    exact hM.floor_le i (fun hm => hi (Finset.mem_insert_of_mem hm))
  · intro g hg
    obtain ⟨hgz, hgGoods⟩ := Finset.mem_erase.mp hg
    obtain ⟨i, hMi⟩ := hM.covered g hgGoods
    have hio : i ≠ owner := by
      intro heq
      exact hgz (Finset.singleton_inj.mp (hMi.symm.trans ((congrArg M heq).trans howner)))
    exact ⟨i, (hsame i hio).trans hMi⟩

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def singletonPermutation (profile : ThreePairProfile X p) (perm : Equiv.Perm (Fin n))
    (ha : perm profile.a = profile.a) (hb : perm profile.b = profile.b)
    (hc : perm profile.c = profile.c) : Equiv.Perm profile.SingletonRow where
  toFun i := ⟨perm i.val,
    fun heq => i.property.1 (perm.injective (heq.trans ha.symm)),
    fun heq => i.property.2.1 (perm.injective (heq.trans hb.symm)),
    fun heq => i.property.2.2 (perm.injective (heq.trans hc.symm))⟩
  invFun i := ⟨perm.symm i.val,
    fun heq => i.property.1 ((perm.apply_symm_apply i.val).symm.trans ((congrArg perm heq).trans ha)),
    fun heq => i.property.2.1 ((perm.apply_symm_apply i.val).symm.trans ((congrArg perm heq).trans hb)),
    fun heq => i.property.2.2 ((perm.apply_symm_apply i.val).symm.trans ((congrArg perm heq).trans hc))⟩
  left_inv i := Subtype.ext (perm.symm_apply_apply i.val)
  right_inv i := Subtype.ext (perm.apply_symm_apply i.val)

end ThreePairProfile
end EFXExcessFour

#print axioms EFXExcessFour.oldPermutationMatching_valid
#print axioms EFXExcessFour.OldSingletonMatching.remove_good
