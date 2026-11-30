module

public import EFXExcessFour.OutsideMatchingInventory

/-! Glue captured outside old goods to the original inside r-suffix reference. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem outside_capture_old_reference (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (z : Good) (hz : z ∈ data.outsideOld) (o k : data.OutsideRow)
    (O : Allocation data.OutsideRow Good)
    (hO : OldSingletonMatching data.outsideValuation (data.outsideOld.erase z)
      data.outsideFloor {o, k} O) :
    ∃ S : Allocation profile.SingletonRow Good,
      OldSingletonMatching (profile.singletonValuation v)
        (profile.oldSingletonGoods \ {data.r, data.h, z}) data.singletonFloor
        {data.fixedRow, o.val, k.val} S := by
  classical
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
  have haR := simple_path_avoids_distinct_source data.rPath data.source_a hra
  have hbR := simple_path_avoids_distinct_source data.rPath data.source_b hrb
  have hcR := simple_path_avoids_distinct_source data.rPath data.source_c hrc
  let perm : Equiv.Perm (Fin n) := data.rVertices.formPerm
  have hps : perm data.s = data.entryR := data.rPath.formPerm_finish
  have hfix (i : Fin n) (hi : i ∉ data.rVertices) : perm i = i := List.formPerm_apply_of_notMem hi
  have hpa := hfix profile.a haR
  have hpb := hfix profile.b hbR
  have hpc := hfix profile.c hcR
  let permNS := profile.singletonPermutation perm hpa hpb hpc
  have hpsNS : permNS data.fixedRow = data.entryRRow := Subtype.ext hps
  have hsCut : data.InCut data.fixedRow.val := data.s_in_cut hv hXd hXe hmax hnone
  have hhOutside := data.h_mem_outsideOldGoods hv hXd hXe hmax
  have hzOutside := Finset.mem_of_mem_erase hz
  have hpermCut (i : profile.SingletonRow) (hi : data.InCut i.val) :
      data.InCut (permNS i).val := by
    by_cases hiR : i.val ∈ data.rVertices
    · exact data.r_path_inside hv hXd hXe hmax hnone _ (List.formPerm_apply_mem_of_mem hiR)
    · change data.InCut (perm i.val)
      rw [hfix i.val hiR]
      exact hi
  have hpermFloor (i : profile.SingletonRow) (his : i ≠ data.fixedRow) :
      value v i.val (X i.val) ≤ value v i.val (X (perm i.val)) := by
    by_cases hiR : i.val ∈ data.rVertices
    · exact (data.rPath.edge_to_successor i.val hiR (fun h => his (Subtype.ext h))).le
    · rw [hfix i.val hiR]
  let holes : Finset profile.SingletonRow := {data.fixedRow, o.val, k.val}
  let S : Allocation profile.SingletonRow Good := fun i =>
    if hi : data.InCut i.val then
      if i = data.fixedRow then ∅ else X (perm i.val)
    else O ⟨i, hi⟩
  have hinside (i : profile.SingletonRow) (hi : data.InCut i.val) :
      S i = if i = data.fixedRow then ∅ else X (perm i.val) := by simp only [S, dite_eq_left hi]
  have houtside (i : profile.SingletonRow) (hi : ¬ data.InCut i.val) :
      S i = O ⟨i, hi⟩ := by simp only [S, dite_eq_right hi]
  have hcross (i : profile.SingletonRow) (hi : data.InCut i.val) (j : data.OutsideRow) :
      Disjoint (X (perm i.val)) (O j) := by
    apply Finset.disjoint_left.mpr
    intro g hgI hgJ
    have hlabel : g = profile.oldSingleton (permNS i) := by
      change g ∈ X (permNS i).val at hgI
      rw [profile.oldSingleton_bundle (permNS i)] at hgI
      exact Finset.mem_singleton.mp hgI
    have hgOutside : g ∈ data.outsideOldGoods :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hO.membership j g hgJ))
    exact data.outsideOldGoods_not_inside_label hXd (permNS i) (hpermCut i hi) g hgOutside hlabel
  have hSd : DisjointBundles S := by
    intro i j hij
    by_cases hi : data.InCut i.val
    · rw [hinside i hi]
      by_cases his : i = data.fixedRow
      · rw [ite_eq_left his]
        simp
      · rw [ite_eq_right his]
        by_cases hj : data.InCut j.val
        · rw [hinside j hj]
          by_cases hjs : j = data.fixedRow
          · rw [ite_eq_left hjs]
            simp
          · rw [ite_eq_right hjs]
            exact hXd (fun heq => hij (Subtype.ext (perm.injective heq)))
        · rw [houtside j hj]
          exact hcross i hi ⟨j, hj⟩
    · rw [houtside i hi]
      by_cases hj : data.InCut j.val
      · rw [hinside j hj]
        by_cases hjs : j = data.fixedRow
        · rw [ite_eq_left hjs]
          simp
        · rw [ite_eq_right hjs]
          exact (hcross j hj ⟨i, hi⟩).symm
      · rw [houtside j hj]
        exact hO.disjoint (fun heq => hij (congrArg Subtype.val heq))
  refine ⟨S, ⟨hSd, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with his | hi
    · subst i
      rw [hinside data.fixedRow hsCut, ite_eq_left rfl]
    · rcases Finset.mem_insert.mp hi with hio | hik
      · subst i
        rw [houtside o.val o.property]
        exact hO.vacant o (by simp)
      · have heq := Finset.mem_singleton.mp hik
        subst i
        rw [houtside k.val k.property]
        exact hO.vacant k (by simp)
  · intro i hi
    have his : i ≠ data.fixedRow := fun heq => hi (Finset.mem_insert.mpr (Or.inl heq))
    by_cases hiCut : data.InCut i.val
    · let donor := permNS i
      let g := profile.oldSingleton donor
      have hgr : g ≠ data.r := by
        intro heq
        have hlabels : profile.oldSingleton donor = profile.oldSingleton data.entryRRow :=
          heq.trans (profile.oldSingleton_eq data.entryRRow data.r data.r_singleton).symm
        exact his (permNS.injective ((profile.oldSingleton_injective hXd hlabels).trans hpsNS.symm))
      have hgh : g ≠ data.h :=
        (data.outsideOldGoods_not_inside_label hXd donor (hpermCut i hiCut) data.h hhOutside).symm
      have hgz : g ≠ z :=
        (data.outsideOldGoods_not_inside_label hXd donor (hpermCut i hiCut) z hzOutside).symm
      refine ⟨g, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (profile.mem_oldSingletonGoods g).mpr ⟨donor, rfl⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨hgr, hgh, hgz⟩
      · rw [hinside i hiCut, ite_eq_right his]
        exact profile.oldSingleton_bundle donor
    · let row : data.OutsideRow := ⟨i, hiCut⟩
      have hiHoles : row ∉ ({o, k} : Finset data.OutsideRow) := by
        intro hm
        rcases Finset.mem_insert.mp hm with hio | hik
        · exact hi (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hio))))
        · exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton.mpr (congrArg Subtype.val (Finset.mem_singleton.mp hik)))))
      obtain ⟨g, hg, hOg⟩ := hO.singletons row hiHoles
      obtain ⟨hgz, hgOut⟩ := Finset.mem_erase.mp hg
      have hgh := (Finset.mem_erase.mp hgOut).1
      have hgr := data.outsideOld_ne_r hv hXd hXe hmax hnone g hgOut
      refine ⟨g, Finset.mem_sdiff.mpr ⟨data.outsideOld_subset_old hgOut, ?_⟩, ?_⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ⟨hgr, hgh, hgz⟩
      · exact (houtside i hiCut).trans hOg
  · intro i hi
    by_cases hiCut : data.InCut i.val
    · have his : i ≠ data.fixedRow := fun heq => hi (Finset.mem_insert.mpr (Or.inl heq))
      rw [hinside i hiCut, ite_eq_right his]
      exact hpermFloor i his
    · rw [houtside i hiCut]
      apply hO.floor_le ⟨i, hiCut⟩
      intro hm
      rcases Finset.mem_insert.mp hm with hio | hik
      · exact hi (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hio))))
      · exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (congrArg Subtype.val (Finset.mem_singleton.mp hik)))))
  · intro g hg
    obtain ⟨hgOld, hgMissing⟩ := Finset.mem_sdiff.mp hg
    have hgr : g ≠ data.r := fun heq => hgMissing (by simp [heq])
    have hgh : g ≠ data.h := fun heq => hgMissing (by simp [heq])
    have hgz : g ≠ z := fun heq => hgMissing (by simp [heq])
    obtain ⟨owner, howner⟩ := (profile.mem_oldSingletonGoods g).mp hgOld
    by_cases hownerCut : data.InCut owner.val
    · let row := permNS.symm owner
      have hpermRow : perm row.val = owner.val := congrArg Subtype.val (permNS.apply_symm_apply owner)
      have hrowCut : data.InCut row.val := by
        by_cases hrowPath : row.val ∈ data.rVertices
        · exact data.r_path_inside hv hXd hXe hmax hnone row.val hrowPath
        · have hrowEq : row.val = owner.val := (hfix row.val hrowPath).symm.trans hpermRow
          exact hrowEq.symm ▸ hownerCut
      have hrowS : row ≠ data.fixedRow := by
        intro heq
        have hownerEntry : owner = data.entryRRow :=
          (permNS.apply_symm_apply owner).symm.trans ((congrArg permNS heq).trans hpsNS)
        have hlabels := congrArg profile.oldSingleton hownerEntry
        exact hgr (howner.symm.trans (hlabels.trans
          (profile.oldSingleton_eq data.entryRRow data.r data.r_singleton)))
      refine ⟨row, ?_⟩
      rw [hinside row hrowCut, ite_eq_right hrowS, hpermRow, profile.oldSingleton_bundle owner, howner]
    · have hgOutside : g ∈ data.outsideOld.erase z :=
        Finset.mem_erase.mpr ⟨hgz, Finset.mem_erase.mpr ⟨hgh,
          (data.mem_outsideOldGoods g).mpr ⟨⟨owner, hownerCut⟩, howner⟩⟩⟩
      obtain ⟨i, hOi⟩ := hO.covered g hgOutside
      exact ⟨i.val, (houtside i.val i.property).trans hOi⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_capture_old_reference
