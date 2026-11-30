module

public import EFXExcessFour.OutsideMatchingInventory
public import EFXExcessFour.SourceAssembly

/-! Restore all inside old singleton rows around the actual outside matching. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

noncomputable def outsideExtension (data : SharedEntryData v X p profile)
    (M : Allocation data.OutsideRow Good) : Allocation profile.SingletonRow Good := by
  classical
  exact fun i => if hi : data.InCut i.val then X i.val else M ⟨i, hi⟩

theorem outsideExtension_inside (data : SharedEntryData v X p profile)
    (M : Allocation data.OutsideRow Good) (i : profile.SingletonRow) (hi : data.InCut i.val) :
    data.outsideExtension M i = X i.val := by
  classical
  simp only [outsideExtension, dite_eq_left hi]

theorem outsideExtension_outside (data : SharedEntryData v X p profile)
    (M : Allocation data.OutsideRow Good) (i : data.OutsideRow) :
    data.outsideExtension M i.val = M i := by
  classical
  simp only [outsideExtension, dite_eq_right i.property]

theorem outside_extension_inventory (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (K I : Finset Good) (hK : K ⊆ profile.core) (hI : I ⊆ profile.core)
    (hDK : Disjoint ({p, profile.d} : Finset Good) K) (hIK : Disjoint I K)
    (hpartition : ({p, profile.d} : Finset Good) ∪ I ∪ K = profile.core)
    (M : Allocation data.OutsideRow Good)
    (hM : OnePairMatching data.outsideValuation K data.outsideOld data.outsideFloor M)
    (o : data.OutsideRow) (hshape : OnePairShape K data.outsideOld M o)
    (g : Good) (hsplit : M o ∪ {g} = K) (hgNot : g ∉ M o) :
    profile.NonsourceInventory (data.outsideExtension M)
      (insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g})) ∧
      (∀ i, data.singletonFloor i ≤ value (profile.singletonValuation v) i (data.outsideExtension M i)) ∧
      (∀ i, (((data.outsideExtension M i).card ≤ 2 ∧ data.outsideExtension M i ⊆ profile.core) ∨
        ∃ old, data.outsideExtension M i = {old})) := by
  classical
  let Z := data.outsideExtension M
  have hZinside (i : profile.SingletonRow) (hi : data.InCut i.val) : Z i = X i.val :=
    data.outsideExtension_inside M i hi
  have hZoutside (i : data.OutsideRow) : Z i.val = M i :=
    data.outsideExtension_outside M i
  have hhOutside := data.h_mem_outsideOldGoods hv hXd hXe hmax
  have hhNotCore := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hCoreOld := (profile.oldSingletonGoods_disjoint_core hXd).symm
  have hgK : g ∈ K := by rw [← hsplit]; simp
  have hDcore : ({p, profile.d} : Finset Good) ⊆ profile.core := by
    intro f hf
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    tauto
  have hNewCore : (({p, profile.d} : Finset Good) ∪ I ∪ {g}) ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hDcore hI) (Finset.singleton_subset_iff.mpr (hK hgK))
  have hstock : ∀ i, Z i ⊆ M o ∪ (profile.oldSingletonGoods.erase data.h) := by
    intro i f hf
    by_cases hi : data.InCut i.val
    · rw [hZinside i hi] at hf
      have heq : f = profile.oldSingleton i := by
        simpa only [profile.oldSingleton_bundle i, Finset.mem_singleton] using hf
      have hfh : f ≠ data.h := by
        intro h
        exact data.outsideOldGoods_not_inside_label hXd i hi data.h hhOutside (h.symm.trans heq)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hfh,
        (profile.mem_oldSingletonGoods f).mpr ⟨i, heq.symm⟩⟩)
    · let row : data.OutsideRow := ⟨i, hi⟩
      rw [show Z i = M row from hZoutside row] at hf
      by_cases hro : row = o
      · exact Finset.mem_union_left _ (hro ▸ hf)
      · obtain ⟨old, hold, hMrow⟩ := hshape.2.2 row hro
        have heq : f = old := by simpa only [hMrow, Finset.mem_singleton] using hf
        subst f
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hold).1, data.outsideOld_subset_old hold⟩)
  have hcross (i : profile.SingletonRow) (hi : data.InCut i.val) (j : data.OutsideRow) :
      Disjoint (X i.val) (M j) := by
    apply Finset.disjoint_left.mpr
    intro f hfX hfM
    have heq : f = profile.oldSingleton i := by
      simpa only [profile.oldSingleton_bundle i, Finset.mem_singleton] using hfX
    by_cases hjo : j = o
    · have hfCore := hK (hshape.2.1 (hjo ▸ hfM))
      exact profile.oldSingleton_outside_core hXd i (heq ▸ hfCore)
    · obtain ⟨old, hold, hMj⟩ := hshape.2.2 j hjo
      have heqOld : f = old := by simpa only [hMj, Finset.mem_singleton] using hfM
      exact data.outsideOldGoods_not_inside_label hXd i hi old (Finset.mem_of_mem_erase hold)
        (heqOld.symm.trans heq)
  have hZd : DisjointBundles Z := by
    intro i j hij
    by_cases hi : data.InCut i.val
    · rw [hZinside i hi]
      by_cases hj : data.InCut j.val
      · rw [hZinside j hj]
        exact hXd (fun heq => hij (Subtype.ext heq))
      · rw [show Z j = M ⟨j, hj⟩ from hZoutside ⟨j, hj⟩]
        exact hcross i hi ⟨j, hj⟩
    · rw [show Z i = M ⟨i, hi⟩ from hZoutside ⟨i, hi⟩]
      by_cases hj : data.InCut j.val
      · rw [hZinside j hj]
        exact (hcross j hj ⟨i, hi⟩).symm
      · rw [show Z j = M ⟨j, hj⟩ from hZoutside ⟨j, hj⟩]
        exact hM.disjoint (fun heq => hij (congrArg Subtype.val heq))
  have hreleasedP : Disjoint (insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g})) (M o) := by
    apply Finset.disjoint_left.mpr
    intro f hf hfP
    rcases Finset.mem_insert.mp hf with hfh | hf
    · subst f
      exact hhNotCore (hK (hshape.2.1 hfP))
    · rcases Finset.mem_union.mp hf with hf | hf
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact Finset.disjoint_left.mp hDK hf (hshape.2.1 hfP)
        · exact Finset.disjoint_left.mp hIK hf (hshape.2.1 hfP)
      · have heq := Finset.mem_singleton.mp hf
        exact hgNot (heq ▸ hfP)
  have hreleasedOld : Disjoint (insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g}))
      (profile.oldSingletonGoods.erase data.h) := by
    apply Finset.disjoint_left.mpr
    intro f hf hfOld
    rcases Finset.mem_insert.mp hf with hfh | hf
    · exact (Finset.mem_erase.mp hfOld).1 hfh
    · exact Finset.disjoint_left.mp hCoreOld (hNewCore hf) (Finset.mem_of_mem_erase hfOld)
  have hinv : profile.NonsourceInventory Z
      (insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g})) := by
    refine ⟨hZd, fun i => (Finset.disjoint_union_right.mpr ⟨hreleasedP, hreleasedOld⟩).mono_right (hstock i), ?_⟩
    intro f
    rcases profile.core_or_oldSingletonGoods f with hfCore | hfOld
    · rw [← hpartition, ← hsplit] at hfCore
      rcases Finset.mem_union.mp hfCore with hf | hf
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hf))
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact Or.inr ⟨o.val, by rw [hZoutside o]; exact hf⟩
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ hf))
    · by_cases hfh : f = data.h
      · exact Or.inl (Finset.mem_insert.mpr (Or.inl hfh))
      · obtain ⟨owner, howner⟩ := (profile.mem_oldSingletonGoods f).mp hfOld
        by_cases hownerCut : data.InCut owner.val
        · refine Or.inr ⟨owner, ?_⟩
          rw [hZinside owner hownerCut, profile.oldSingleton_bundle owner, howner]
          simp
        · have hfOutside : f ∈ data.outsideOld := Finset.mem_erase.mpr
            ⟨hfh, (data.mem_outsideOldGoods f).mpr ⟨⟨owner, hownerCut⟩, howner⟩⟩
          obtain ⟨i, hi⟩ := hM.old_covered f hfOutside
          exact Or.inr ⟨i.val, by rw [hZoutside i, hi]; simp⟩
  refine ⟨hinv, ?_, ?_⟩
  · intro i
    change data.singletonFloor i ≤ value (profile.singletonValuation v) i (Z i)
    by_cases hi : data.InCut i.val
    · rw [hZinside i hi]
      exact le_rfl
    · rw [show Z i = M ⟨i, hi⟩ from hZoutside ⟨i, hi⟩]
      exact hM.floor_le ⟨i, hi⟩
  · intro i
    change ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old}
    by_cases hi : data.InCut i.val
    · exact Or.inr ⟨profile.oldSingleton i,
        (hZinside i hi).trans (profile.oldSingleton_bundle i)⟩
    · let row : data.OutsideRow := ⟨i, hi⟩
      rw [show Z i = M row from hZoutside row]
      by_cases hro : row = o
      · exact Or.inl (by rw [hro]; exact ⟨hshape.1.le, hshape.2.1.trans hK⟩)
      · obtain ⟨old, _, hMrow⟩ := hshape.2.2 row hro
        exact Or.inr ⟨old, hMrow⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_extension_inventory
