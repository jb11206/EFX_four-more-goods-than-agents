module

public import EFXExcessFour.OutsideThreeHoles
public import EFXExcessFour.FillOldMatching
public import EFXExcessFour.SourceAssembly

/-! Capture and three-hole exchange produce the actual high-branch nonsource assignment. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem outside_captured_nonsource_matching (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (K I : Finset Good) (hK : K ⊆ profile.core) (hI : I ⊆ profile.core)
    (hKcard : K.card = 3) (hIcard : I.card ≤ 2)
    (hDI : Disjoint ({p, profile.d} : Finset Good) I)
    (hDK : Disjoint ({p, profile.d} : Finset Good) K) (hIK : Disjoint I K)
    (hpartition : ({p, profile.d} : Finset Good) ∪ I ∪ K = profile.core)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (hgainI : value v t (X t) < value v t I)
    (M : Allocation data.OutsideRow Good)
    (hM : OnePairMatching data.outsideValuation K data.outsideOld data.outsideFloor M)
    (hopt : OnePairSumMaximal data.outsideValuation K data.outsideOld data.outsideFloor M)
    (o k : data.OutsideRow) (hshape : OnePairShape K data.outsideOld M o)
    (W : Finset Good) (hWcard : W.card = 2) (hWK : W ⊆ K)
    (hgainW : value data.outsideValuation k (M k) < value data.outsideValuation k W) :
    ∃ (exposed : data.OutsideRow) (z g : Good) (tRow e : profile.SingletonRow)
      (P : Finset Good) (Z : Allocation profile.SingletonRow Good),
      z ∈ data.outsideOld ∧ M exposed = {z} ∧
      (∀ i, v i.val.val z ≤ value data.outsideValuation i (M i)) ∧
      tRow.val = t ∧ (e = o.val ∧ P = M o ∨ e = k.val ∧ P = W) ∧
      P.card = 2 ∧ P ⊆ K ∧ P ∪ {g} = K ∧ g ∉ P ∧
      profile.NonsourceInventory Z {data.r, data.h, z, g} ∧
      (∀ i, data.singletonFloor i ≤ value (profile.singletonValuation v) i (Z i)) ∧
      (∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old}) ∧
      Z data.fixedRow = {p, profile.d} ∧ Z tRow = I ∧ Z e = P := by
  classical
  obtain ⟨exposed, z, vertices, _hExposed, hz, hMz, hZcovered, path, hAvoid⟩ :=
    optimal_one_pair_overlapping_capture data.outsideValuation K data.outsideOld data.outsideFloor
      (data.outsideOld_core_disjoint hXd K hK) M hM hopt o k hshape W hWcard hWK hgainW
  obtain ⟨hok, O, hO⟩ := extract_old_matching_from_capture data.outsideValuation K data.outsideOld
    data.outsideFloor M hM o exposed k hshape z hMz vertices path hAvoid
  obtain ⟨tRow, e, mu, htRow, hmu, hmuFloor, heChoice, hholes, hst, hse, hte⟩ :=
    data.outside_three_hole_exchange hv hXd hXe hmax hnone z hz o k hok O hO t ht
  obtain ⟨Old, hOld⟩ := old_matching_of_injection (profile.singletonValuation v)
    (data.threeReleasedOld z) data.singletonFloor ({data.fixedRow, tRow, e} : Finset profile.SingletonRow)
    mu hmu hmuFloor (by intro i; simpa only [Finset.mem_insert, Finset.mem_singleton] using hholes i)
  have hDcore : ({p, profile.d} : Finset Good) ⊆ profile.core := by
    intro f hf
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
    tauto
  have hOldSub : data.threeReleasedOld z ⊆ profile.oldSingletonGoods := Finset.sdiff_subset
  have hrOld : data.r ∈ profile.oldSingletonGoods :=
    (profile.mem_oldSingletonGoods data.r).mpr
      ⟨data.entryRRow, profile.oldSingleton_eq data.entryRRow data.r data.r_singleton⟩
  have hhOld : data.h ∈ profile.oldSingletonGoods :=
    (profile.mem_oldSingletonGoods data.h).mpr
      ⟨data.entryHRow, profile.oldSingleton_eq data.entryHRow data.h data.h_singleton⟩
  have hzOld := data.outsideOld_subset_old hz
  have hbuild (P : Finset Good) (hPcard : P.card = 2) (hPK : P ⊆ K)
      (hPfloor : data.singletonFloor e ≤ value (profile.singletonValuation v) e P) :
      ∃ (g : Good) (Z : Allocation profile.SingletonRow Good),
        P ∪ {g} = K ∧ g ∉ P ∧ profile.NonsourceInventory Z {data.r, data.h, z, g} ∧
        (∀ i, data.singletonFloor i ≤ value (profile.singletonValuation v) i (Z i)) ∧
        (∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old}) ∧
        Z data.fixedRow = {p, profile.d} ∧ Z tRow = I ∧ Z e = P := by
    have hdiff : (K \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hPK, hKcard, hPcard]
    obtain ⟨g, hdiff⟩ := Finset.card_eq_one.mp hdiff
    have hgDiff : g ∈ K \ P := by simp [hdiff]
    obtain ⟨hgK, hgNot⟩ := Finset.mem_sdiff.mp hgDiff
    have hsplit : P ∪ {g} = K := by rw [← hdiff]; exact Finset.union_sdiff_of_subset hPK
    have hPcore := hPK.trans hK
    have hCoreOld := (profile.oldSingletonGoods_disjoint_core hXd).symm
    obtain ⟨Z, hZd, hZs, hZt, hZe, hfloor, hsingle, hcoverOld, hstock⟩ :=
      fill_three_old_matching_holes (profile.singletonValuation v) (data.threeReleasedOld z)
        data.singletonFloor data.fixedRow tRow e hst hse hte Old hOld
        {p, profile.d} I P hDI (hDK.mono_right hPK) (hIK.mono_right hPK)
        (hCoreOld.mono hDcore hOldSub) (hCoreOld.mono hI hOldSub) (hCoreOld.mono hPcore hOldSub)
        data.gain_s.le (by
          change value v tRow.val (X tRow.val) ≤ value v tRow.val I
          rw [htRow]
          exact hgainI.le) hPfloor
    have hNewCore : ({p, profile.d} : Finset Good) ∪ I ∪ P ⊆ profile.core :=
      Finset.union_subset (Finset.union_subset hDcore hI) hPcore
    have hgNew : g ∉ ({p, profile.d} : Finset Good) ∪ I ∪ P := by
      intro hg
      rcases Finset.mem_union.mp hg with hg | hg
      · rcases Finset.mem_union.mp hg with hg | hg
        · exact Finset.disjoint_left.mp hDK hg hgK
        · exact Finset.disjoint_left.mp hIK hg hgK
      · exact hgNot hg
    have hOldNotCore (f : Good) (hf : f ∈ profile.oldSingletonGoods) : f ∉ profile.core :=
      fun hfK => Finset.disjoint_left.mp hCoreOld hfK hf
    have hreleasedNew : Disjoint ({data.r, data.h, z, g} : Finset Good)
        (({p, profile.d} : Finset Good) ∪ I ∪ P) := by
      apply Finset.disjoint_left.mpr
      intro f hf hfNew
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hfr | hfh | hfz | hfg
      · subst f
        exact hOldNotCore data.r hrOld (hNewCore hfNew)
      · subst f
        exact hOldNotCore data.h hhOld (hNewCore hfNew)
      · subst f
        exact hOldNotCore z hzOld (hNewCore hfNew)
      · subst f
        exact hgNew hfNew
    have hreleasedOld : Disjoint ({data.r, data.h, z, g} : Finset Good) (data.threeReleasedOld z) := by
      apply Finset.disjoint_left.mpr
      intro f hf hfOld
      obtain ⟨hfAllOld, hfNot⟩ := Finset.mem_sdiff.mp hfOld
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hfr | hfh | hfz | hfg
      · exact hfNot (by simp [hfr])
      · exact hfNot (by simp [hfh])
      · exact hfNot (by simp [hfz])
      · subst f
        exact hOldNotCore g hfAllOld (hK hgK)
    have hinventory : profile.NonsourceInventory Z {data.r, data.h, z, g} := by
      refine ⟨hZd, ?_, ?_⟩
      · intro i
        exact (Finset.disjoint_union_right.mpr ⟨hreleasedNew, hreleasedOld⟩).mono_right (hstock i)
      · intro f
        rcases profile.core_or_oldSingletonGoods f with hfCore | hfOld
        · have hfPart : f ∈ ({p, profile.d} : Finset Good) ∪ I ∪ (P ∪ {g}) := by
            rw [hsplit, hpartition]
            exact hfCore
          rcases Finset.mem_union.mp hfPart with hf | hf
          · rcases Finset.mem_union.mp hf with hf | hf
            · exact Or.inr ⟨data.fixedRow, hZs.symm ▸ hf⟩
            · exact Or.inr ⟨tRow, hZt.symm ▸ hf⟩
          · rcases Finset.mem_union.mp hf with hf | hf
            · exact Or.inr ⟨e, hZe.symm ▸ hf⟩
            · have heq := Finset.mem_singleton.mp hf
              exact Or.inl (by simp [heq])
        · by_cases hfMissing : f ∈ ({data.r, data.h, z} : Finset Good)
          · exact Or.inl (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hfMissing ⊢
              tauto)
          · obtain ⟨i, hi⟩ := hcoverOld f (Finset.mem_sdiff.mpr ⟨hfOld, hfMissing⟩)
            exact Or.inr ⟨i, by simp [hi]⟩
    have hshapeZ : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old} := by
      intro i
      by_cases his : i = data.fixedRow
      · subst i
        exact Or.inl (by simpa only [hZs] using And.intro Finset.card_le_two hDcore)
      by_cases hit : i = tRow
      · subst i
        exact Or.inl (by simpa only [hZt] using And.intro hIcard hI)
      by_cases hie : i = e
      · subst i
        exact Or.inl (by simpa only [hZe] using And.intro hPcard.le hPcore)
      obtain ⟨old, _, hi⟩ := hsingle i his hit hie
      exact Or.inr ⟨old, hi⟩
    exact ⟨g, Z, hsplit, hgNot, hinventory, hfloor, hshapeZ, hZs, hZt, hZe⟩
  rcases heChoice with heO | heK
  · have hPfloor : data.singletonFloor e ≤ value (profile.singletonValuation v) e (M o) := by
      rw [heO]
      exact hM.floor_le o
    obtain ⟨g, Z, hsplit, hgNot, hinv, hfloor, hshapeZ, hZs, hZt, hZe⟩ :=
      hbuild (M o) hshape.1 hshape.2.1 hPfloor
    exact ⟨exposed, z, g, tRow, e, M o, Z, hz, hMz, hZcovered, htRow,
      Or.inl ⟨heO, rfl⟩, hshape.1, hshape.2.1, hsplit, hgNot, hinv, hfloor, hshapeZ, hZs, hZt, hZe⟩
  · have hPfloor : data.singletonFloor e ≤ value (profile.singletonValuation v) e W := by
      rw [heK]
      exact (hM.floor_le k).trans hgainW.le
    obtain ⟨g, Z, hsplit, hgNot, hinv, hfloor, hshapeZ, hZs, hZt, hZe⟩ :=
      hbuild W hWcard hWK hPfloor
    exact ⟨exposed, z, g, tRow, e, W, Z, hz, hMz, hZcovered, htRow,
      Or.inr ⟨heK, rfl⟩, hWcard, hWK, hsplit, hgNot, hinv, hfloor, hshapeZ, hZs, hZt, hZe⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_captured_nonsource_matching
