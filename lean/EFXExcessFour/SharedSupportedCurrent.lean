module

public import EFXExcessFour.OutsideExtension
public import EFXExcessFour.SharedSupportedTests
public import EFXExcessFour.SafeEnlargement

/-! The actual one-free-good allocation of the supported matching kernel. -/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 600000 in
theorem shared_supported_current_allocation
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (I C : Finset Good) (hIcore : I ⊆ profile.core) (hIcard : I.card ≤ 2)
    (hyI : profile.y ∈ I)
    (hCchoice : C = {p, profile.d} ∨ C = {data.r})
    (hCvalue : value v profile.c C = max (value v profile.c {p, profile.d}) (v profile.c data.r))
    (hattain : profile.coreMaximum v profile.c ≤
      max (value v profile.c {p, profile.d}) (v profile.c data.r))
    (hDI : Disjoint ({p, profile.d} : Finset Good) I)
    (g : Good) (hgCore : g ∈ profile.core) (hgI : g ∉ I)
    (hgD : g ∉ ({p, profile.d} : Finset Good))
    (Z : Allocation profile.SingletonRow Good)
    (hinv : profile.NonsourceInventory Z (({data.h} : Finset Good) ∪ I ∪ C ∪ {g}))
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (hshape : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old}) :
    ∃ Y : Allocation (Fin n) Good,
      DisjointBundles Y ∧ EFX v Y ∧ Free Y g ∧
      (∀ f, f = g ∨ ∃ i, f ∈ Y i) ∧
      Y profile.a = {data.h} ∧ Y profile.b = I ∧ Y profile.c = C ∧
      (∀ i : profile.SingletonRow, Y i.val = Z i) ∧
      (∀ i f, f ∈ profile.core → v i f ≤ value v i (Y i)) := by
  have hnonneg := positive_nonnegative v hv
  have hhCore := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hrCore := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hrh := data.goods_distinct hXd
  have hDcore : ({p, profile.d} : Finset Good) ⊆ profile.core := by
    intro f hf
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    tauto
  have hAB : Disjoint ({data.h} : Finset Good) I :=
    Finset.disjoint_singleton_left.mpr (fun h => hhCore (hIcore h))
  have hAC : Disjoint ({data.h} : Finset Good) C := by
    rcases hCchoice with hC | hC
    · rw [hC]
      exact Finset.disjoint_singleton_left.mpr (fun h => hhCore (hDcore h))
    · rw [hC]
      simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using hrh.symm
  have hBC : Disjoint I C := by
    rcases hCchoice with hC | hC
    · rw [hC]
      exact hDI.symm
    · rw [hC]
      exact Finset.disjoint_singleton_right.mpr (fun h => hrCore (hIcore h))
  let Y := profile.assembleSources Z {data.h} I C
  have hYd : DisjointBundles Y := profile.assembleSources_disjoint Z hinv.disjoint
    {data.h} I C hAB hAC hBC
    (fun i => (hinv.released_disjoint i).mono_left
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
    (fun i => (hinv.released_disjoint i).mono_left
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
    (fun i => (hinv.released_disjoint i).mono_left
      (Finset.subset_union_right.trans Finset.subset_union_left))
  have hcore : ∀ i f, f ∈ profile.core → v i f ≤ value v i (Y i) := by
    apply profile.assembleSources_core_coverage v hv hXd hXe hmax Z {data.h} I C hfloor
    · intro f hf
      simpa only [value_singleton] using
        (profile.core_individual_bound v hv hXd hXe hmax profile.a f hf).trans data.gain_h_a.le
    · intro f hf
      have hyOwn : v profile.b profile.y ≤ value v profile.b I := by
        simpa only [value_singleton] using value_mono v hnonneg profile.b
          (Finset.singleton_subset_iff.mpr hyI)
      exact (data.favourite_b f hf).trans hyOwn
    · intro f hf
      rw [hCvalue]
      exact (profile.individual_le_coreMaximum v profile.c f hf).trans hattain
  have hsource : ∀ i, AcceptsThree v i (Y i) {data.h} I C := by
    intro i D hD f hf
    rcases hD with hDfirst | hDmiddle | hDlast
    · rw [hDfirst] at hf ⊢
      have heq := Finset.mem_singleton.mp hf
      subst f
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i (Y i)
    · rw [hDmiddle] at hf ⊢
      exact deletion_bound_card_le_two v i I _ (value_nonnegative v hnonneg i (Y i))
        hIcard (fun z hz => hcore i z (hIcore hz)) f hf
    · rw [hDlast] at hf ⊢
      rcases hCchoice with hC | hC
      · rw [hC] at hf ⊢
        exact deletion_bound_card_le_two v i {p, profile.d} _ (value_nonnegative v hnonneg i (Y i))
          Finset.card_le_two (fun z hz => hcore i z (hDcore hz)) f hf
      · rw [hC] at hf ⊢
        have heq := Finset.mem_singleton.mp hf
        subst f
        simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i (Y i)
  have hYe : EFX v Y := profile.assembleSources_efx v hnonneg Z {data.h} I C hshape hcore hsource
  have hgh : g ≠ data.h := fun heq => hhCore (heq ▸ hgCore)
  have hgr : g ≠ data.r := fun heq => hrCore (heq ▸ hgCore)
  have hgC : g ∉ C := by
    rcases hCchoice with hC | hC
    · simpa only [hC] using hgD
    · simpa only [hC, Finset.mem_singleton] using hgr
  have hgY : Free Y g := by
    intro i hgi
    by_cases hia : i = profile.a
    · subst i
      exact hgh (by simpa only [Y, profile.assembleSources_a, Finset.mem_singleton] using hgi)
    by_cases hib : i = profile.b
    · subst i
      exact hgI (by simpa only [Y, profile.assembleSources_b] using hgi)
    by_cases hic : i = profile.c
    · subst i
      exact hgC (by simpa only [Y, profile.assembleSources_c] using hgi)
    let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
    have hiY : Y i = Z row := profile.assembleSources_row Z {data.h} I C row
    have hgiZ : g ∈ Z row := by
      rw [hiY] at hgi
      exact hgi
    exact Finset.disjoint_left.mp (hinv.released_disjoint row) (by simp) hgiZ
  have hcover : ∀ f, f = g ∨ ∃ i, f ∈ Y i := by
    intro f
    rcases hinv.covers f with hf | ⟨i, hi⟩
    · rcases Finset.mem_union.mp hf with hf | hf
      · rcases Finset.mem_union.mp hf with hf | hf
        · rcases Finset.mem_union.mp hf with hf | hf
          · exact Or.inr ⟨profile.a, by simpa only [Y, profile.assembleSources_a] using hf⟩
          · exact Or.inr ⟨profile.b, by simpa only [Y, profile.assembleSources_b] using hf⟩
        · exact Or.inr ⟨profile.c, by simpa only [Y, profile.assembleSources_c] using hf⟩
      · exact Or.inl (Finset.mem_singleton.mp hf)
    · exact Or.inr ⟨i.val, by simpa only [Y, profile.assembleSources_row Z {data.h} I C i] using hi⟩
  exact ⟨Y, hYd, hYe, hgY, hcover, profile.assembleSources_a Z {data.h} I C,
    profile.assembleSources_b Z {data.h} I C, profile.assembleSources_c Z {data.h} I C,
    profile.assembleSources_row Z {data.h} I C, hcore⟩

end EFXExcessFour

#print axioms EFXExcessFour.shared_supported_current_allocation
