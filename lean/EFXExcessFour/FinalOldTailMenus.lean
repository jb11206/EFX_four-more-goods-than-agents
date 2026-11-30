module

public import EFXExcessFour.FinalCaptureInventory

/-! Complete physical allocations when one exposed old singleton is a pair tail. -/

@[expose] public section

namespace EFXExcessFour

theorem small_tail_allocation_efx
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (tails : Finset Good)
    (hshape : ∀ j, ((Y j).card ≤ 2 ∧ Y j ⊆ tails) ∨ ∃ g, Y j = {g})
    (hcover : ∀ i g, g ∈ tails → v i g ≤ value v i (Y i)) : EFX v Y := by
  intro i j g hg
  rcases hshape j with ⟨hc, hsub⟩ | ⟨z, hz⟩
  · exact deletion_bound_card_le_two v i (Y j) (value v i (Y i))
      (value_nonnegative v hv i _) hc (fun f hf => hcover i f (hsub hf)) g hg
  · rw [hz] at hg ⊢
    have hgz := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i (Y i)

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

theorem assembleSources_small_shape (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C tails : Finset Good)
    (hZ : ∀ j, ((Z j).card ≤ 2 ∧ Z j ⊆ tails) ∨ ∃ g, Z j = {g})
    (hA : (A.card ≤ 2 ∧ A ⊆ tails) ∨ ∃ g, A = {g})
    (hB : (B.card ≤ 2 ∧ B ⊆ tails) ∨ ∃ g, B = {g})
    (hC : (C.card ≤ 2 ∧ C ⊆ tails) ∨ ∃ g, C = {g}) :
    ∀ i, ((profile.assembleSources Z A B C i).card ≤ 2 ∧
      profile.assembleSources Z A B C i ⊆ tails) ∨ ∃ g, profile.assembleSources Z A B C i = {g} := by
  intro i
  by_cases hia : i = profile.a
  · subst i
    simpa only [profile.assembleSources_a] using hA
  by_cases hib : i = profile.b
  · subst i
    simpa only [profile.assembleSources_b] using hB
  by_cases hic : i = profile.c
  · subst i
    simpa only [profile.assembleSources_c] using hC
  let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
  have hi : profile.assembleSources Z A B C i = Z row := profile.assembleSources_row Z A B C row
  rw [hi]
  exact hZ row

theorem NonsourceInventory.augment_singleton (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (released : Finset Good)
    (hinv : profile.NonsourceInventory Z released)
    (j : profile.SingletonRow) (z g : Good) (hj : Z j = {z}) (hg : g ∈ released) :
    profile.NonsourceInventory (Function.update Z j {z, g}) (released.erase g) := by
  have hzReleased : z ∉ released := by
    intro hz
    exact Finset.disjoint_left.mp (hinv.released_disjoint j) hz (by simp [hj])
  have hgFree : ∀ i, g ∉ Z i := fun i hgi =>
    Finset.disjoint_left.mp (hinv.released_disjoint i) hg hgi
  have hnew : ∀ i, i ≠ j → Disjoint ({z, g} : Finset Good) (Z i) := by
    intro i hij
    apply Finset.disjoint_left.mpr
    intro f hf hfi
    rcases Finset.mem_insert.mp hf with hfz | hfg
    · subst f
      exact Finset.disjoint_left.mp (hinv.disjoint hij) hfi (by simp [hj])
    · have hfg' := Finset.mem_singleton.mp hfg
      subst f
      exact hgFree i hfi
  refine ⟨disjoint_update Z hinv.disjoint j {z, g} hnew, ?_, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst i
      rw [show Function.update Z j {z, g} j = {z, g} by simp]
      apply Finset.disjoint_left.mpr
      intro f hf hnewf
      obtain ⟨hfg, hfr⟩ := Finset.mem_erase.mp hf
      rcases Finset.mem_insert.mp hnewf with hfz | hfg'
      · exact hzReleased (hfz ▸ hfr)
      · exact hfg (Finset.mem_singleton.mp hfg')
    · simpa only [Function.update_of_ne hij] using
        (hinv.released_disjoint i).mono_left (Finset.erase_subset g released)
  · intro f
    by_cases hfg : f = g
    · subst f
      exact Or.inr ⟨j, by simp⟩
    · rcases hinv.covers f with hfR | ⟨i, hfi⟩
      · exact Or.inl (Finset.mem_erase.mpr ⟨hfg, hfR⟩)
      · by_cases hij : i = j
        · subst i
          have hfz : f = z := by simpa only [hj, Finset.mem_singleton] using hfi
          exact Or.inr ⟨j, by simp [hfz]⟩
        · exact Or.inr ⟨i, by simpa only [Function.update_of_ne hij] using hfi⟩

end ThreePairProfile

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem source_menu_old_tail_efx (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (Z : Allocation profile.SingletonRow Good) (z : Good)
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (hshape : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core ∪ {z}) ∨ ∃ g, Z i = {g})
    (hzRows : ∀ i : profile.SingletonRow, v i.val z ≤ value v i.val (Z i))
    (d : Fin 3) (D : Finset Good)
    (hDshape : (D.card ≤ 2 ∧ D ⊆ profile.core ∪ {z}) ∨ ∃ g, D = {g})
    (hDcore : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) D)
    (hDz : v (data.sourceRow d) z ≤ value v (data.sourceRow d) D)
    (hzOthers : ∀ k : Fin 3, k ≠ d → v (data.sourceRow k) z ≤ data.sourceFloor (data.sourceRow k)) :
    EFX v (data.placeSourceMenu Z d D {data.r} {data.h}) := by
  let Y := data.placeSourceMenu Z d D {data.r} {data.h}
  have hcore := data.placeSourceMenu_core hv hXd hXe hmax hnone Z hfloor
    d D {data.r} {data.h} (by simp) (by simp) hDcore
  have hzSources : ∀ k : Fin 3, v (data.sourceRow k) z ≤ value v (data.sourceRow k) (Y (data.sourceRow k)) := by
    intro k
    change v (data.sourceRow k) z ≤ value v (data.sourceRow k)
      (data.placeSourceMenu Z d D {data.r} {data.h} (data.sourceRow k))
    rw [data.placeSourceMenu_source]
    by_cases hkd : k = d
    · subst k
      simpa only [data.sourceMenu_at_distinguished] using hDz
    · exact (hzOthers k hkd).trans (data.sourceMenu_other_floor hv hXd hXe hmax hnone
        d k D {data.r} {data.h} (by simp) (by simp) hkd)
  have hzAll : ∀ i, v i z ≤ value v i (Y i) := by
    intro i
    by_cases hia : i = profile.a
    · subst i
      exact hzSources 0
    by_cases hib : i = profile.b
    · subst i
      exact hzSources 1
    by_cases hic : i = profile.c
    · subst i
      exact hzSources 2
    let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
    have hiY : Y i = Z row := data.placeSourceMenu_row Z d D {data.r} {data.h} row
    rw [hiY]
    exact hzRows row
  have hsourceShape : ∀ k : Fin 3,
      ((data.sourceMenu d D {data.r} {data.h} k).card ≤ 2 ∧
        data.sourceMenu d D {data.r} {data.h} k ⊆ profile.core ∪ {z}) ∨
      ∃ g, data.sourceMenu d D {data.r} {data.h} k = {g} := by
    intro k
    rcases data.sourceMenu_member d k D {data.r} {data.h} with hD | hr | hh
    · exact hD.symm ▸ hDshape
    · exact Or.inr ⟨data.r, hr⟩
    · exact Or.inr ⟨data.h, hh⟩
  apply small_tail_allocation_efx v (positive_nonnegative v hv) Y (profile.core ∪ {z})
  · exact profile.assembleSources_small_shape Z _ _ _ _ hshape
      (hsourceShape 0) (hsourceShape 1) (hsourceShape 2)
  · intro i g hg
    rcases Finset.mem_union.mp hg with hgK | hgz
    · exact hcore i g hgK
    · have hgz' := Finset.mem_singleton.mp hgz
      subst g
      exact hzAll i

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.ThreePairProfile.NonsourceInventory.augment_singleton
#print axioms EFXExcessFour.SharedEntryData.source_menu_old_tail_efx
