module

public import EFXExcessFour.SingletonRows
public import EFXExcessFour.SharedOppositeTests
public import EFXExcessFour.OverlappingCapture

/-! The finite matching family on actual old rows outside the original cut. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

abbrev OutsideRow (data : SharedEntryData v X p profile) :=
  {i : profile.SingletonRow // ¬ data.InCut i.val}

noncomputable instance outsideRowFintype (data : SharedEntryData v X p profile) :
    Fintype data.OutsideRow := Fintype.ofFinite data.OutsideRow

abbrev outsideValuation (data : SharedEntryData v X p profile) :
    Valuation data.OutsideRow Good := fun i => v i.val.val

def outsideFloor (data : SharedEntryData v X p profile) : data.OutsideRow → ℝ :=
  fun i => value v i.val.val (X i.val.val)

noncomputable def outsideOldGoods (data : SharedEntryData v X p profile) : Finset Good := by
  classical
  exact Finset.univ.image (fun i : data.OutsideRow => profile.oldSingleton i.val)

noncomputable def outsideOld (data : SharedEntryData v X p profile) : Finset Good :=
  data.outsideOldGoods.erase data.h

theorem mem_outsideOldGoods (data : SharedEntryData v X p profile) (g : Good) :
    g ∈ data.outsideOldGoods ↔ ∃ i : data.OutsideRow, profile.oldSingleton i.val = g := by
  classical
  simp only [outsideOldGoods, Finset.mem_image, Finset.mem_univ, true_and]

theorem outsideOld_subset_old (data : SharedEntryData v X p profile) :
    data.outsideOld ⊆ profile.oldSingletonGoods := by
  intro g hg
  obtain ⟨i, hi⟩ := (data.mem_outsideOldGoods g).mp (Finset.mem_of_mem_erase hg)
  exact (profile.mem_oldSingletonGoods g).mpr ⟨i.val, hi⟩

theorem outsideOld_core_disjoint (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (K : Finset Good) (hK : K ⊆ profile.core) :
    Disjoint K data.outsideOld :=
  (profile.oldSingletonGoods_disjoint_core hXd).symm.mono hK data.outsideOld_subset_old

theorem outside_matching_seed [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (K : Finset Good) (hK : K ⊆ profile.core)
    (hJK : ({profile.x, profile.beta} : Finset Good) ⊆ K) :
    ∃ M : Allocation data.OutsideRow Good,
      OnePairMatching data.outsideValuation K data.outsideOld data.outsideFloor M := by
  classical
  obtain ⟨hha, hhb, hhc⟩ := profile.singleton_owner_distinct data.entryH data.h data.h_singleton
  have haR := simple_path_avoids_distinct_source data.hPath data.source_a hha
  have hbR := simple_path_avoids_distinct_source data.hPath data.source_b hhb
  have hcR := simple_path_avoids_distinct_source data.hPath data.source_c hhc
  let perm : Equiv.Perm (Fin n) := data.hVertices.formPerm
  have hpj : perm data.j = data.entryH := data.hPath.formPerm_finish
  have hfix (i : Fin n) (hi : i ∉ data.hVertices) : perm i = i :=
    List.formPerm_apply_of_notMem hi
  have hpa : perm profile.a = profile.a := hfix profile.a haR
  have hpb : perm profile.b = profile.b := hfix profile.b hbR
  have hpc : perm profile.c = profile.c := hfix profile.c hcR
  have hpermOutside (i : data.OutsideRow) : ¬ data.InCut (perm i.val.val) := by
    by_cases hi : i.val.val ∈ data.hVertices
    · exact data.h_path_outside hv hXd hXe hmax _ (List.formPerm_apply_mem_of_mem hi)
    · rw [hfix i.val.val hi]
      exact i.property
  let holder : data.OutsideRow :=
    ⟨⟨data.j, data.j_not_source⟩, data.h_path_outside hv hXd hXe hmax data.j data.hPath.finish_mem⟩
  let J : Finset Good := {profile.x, profile.beta}
  let M : Allocation data.OutsideRow Good :=
    fun i => if i.val.val = data.j then J else X (perm i.val.val)
  have hMj : M holder = J := by simp [M, holder]
  have hordinary (i : data.OutsideRow) (hij : i.val.val ≠ data.j) :
      ∃ g ∈ data.outsideOld, M i = {g} := by
    have hia : perm i.val.val ≠ profile.a :=
      fun h => i.val.property.1 (perm.injective (h.trans hpa.symm))
    have hib : perm i.val.val ≠ profile.b :=
      fun h => i.val.property.2.1 (perm.injective (h.trans hpb.symm))
    have hic : perm i.val.val ≠ profile.c :=
      fun h => i.val.property.2.2 (perm.injective (h.trans hpc.symm))
    let oldRow : profile.SingletonRow := ⟨perm i.val.val, hia, hib, hic⟩
    let outsideRow : data.OutsideRow := ⟨oldRow, hpermOutside i⟩
    let g := profile.oldSingleton oldRow
    have hXg : X (perm i.val.val) = {g} := profile.oldSingleton_bundle oldRow
    have hgh : g ≠ data.h := by
      intro h
      have hneq : perm i.val.val ≠ data.entryH :=
        fun heq => hij (perm.injective (heq.trans hpj.symm))
      have hd := hXd hneq
      rw [hXg, data.h_singleton, h] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    refine ⟨g, Finset.mem_erase.mpr ⟨hgh, ?_⟩, ?_⟩
    · exact (data.mem_outsideOldGoods g).mpr ⟨outsideRow, rfl⟩
    · simpa only [M, ite_eq_right hij] using hXg
  have hMd : DisjointBundles M := by
    intro i k hik
    by_cases hij : i.val.val = data.j
    · have hkj : k.val.val ≠ data.j := by
        intro h
        exact hik (Subtype.ext (Subtype.ext (hij.trans h.symm)))
      obtain ⟨g, hg, hMg⟩ := hordinary k hkj
      rw [show M i = J by simp only [M, ite_eq_left hij], hMg]
      exact Finset.disjoint_singleton_right.mpr
        (fun hgJ => Finset.disjoint_left.mp (data.outsideOld_core_disjoint hXd K hK) (hJK hgJ) hg)
    · by_cases hkj : k.val.val = data.j
      · obtain ⟨g, hg, hMg⟩ := hordinary i hij
        rw [show M k = J by simp only [M, ite_eq_left hkj], hMg]
        exact Finset.disjoint_singleton_left.mpr
          (fun hgJ => Finset.disjoint_left.mp (data.outsideOld_core_disjoint hXd K hK) (hJK hgJ) hg)
      · have hne : perm i.val.val ≠ perm k.val.val :=
          fun h => hik (Subtype.ext (Subtype.ext (perm.injective h)))
        simpa only [M, ite_eq_right hij, ite_eq_right hkj] using hXd hne
  refine ⟨M, ⟨hMd, ?_, ?_, ?_⟩⟩
  · intro i
    change value v i.val.val (X i.val.val) ≤ value v i.val.val (M i)
    by_cases hij : i.val.val = data.j
    · simpa only [M, ite_eq_left hij, hij, J] using data.gain_j.le
    · rw [show M i = X (perm i.val.val) by simp only [M, ite_eq_right hij]]
      by_cases hi : i.val.val ∈ data.hVertices
      · exact (data.hPath.edge_to_successor i.val.val hi hij).le
      · rw [hfix i.val.val hi]
  · have hxBeta : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
      (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
    refine ⟨holder, ?_, ?_, ?_⟩
    · simp [hMj, J, hxBeta]
    · rw [hMj]
      exact hJK
    · intro i hi
      apply hordinary i
      intro h
      exact hi (Subtype.ext (Subtype.ext h))
  · intro g hg
    obtain ⟨hgh, hgOld⟩ := Finset.mem_erase.mp hg
    obtain ⟨oldRow, hOld⟩ := (data.mem_outsideOldGoods g).mp hgOld
    let z := perm.symm oldRow.val.val
    have hzperm : perm z = oldRow.val.val := perm.apply_symm_apply _
    have hza : z ≠ profile.a := by
      intro h
      exact oldRow.val.property.1 (hzperm.symm.trans ((congrArg perm h).trans hpa))
    have hzb : z ≠ profile.b := by
      intro h
      exact oldRow.val.property.2.1 (hzperm.symm.trans ((congrArg perm h).trans hpb))
    have hzc : z ≠ profile.c := by
      intro h
      exact oldRow.val.property.2.2 (hzperm.symm.trans ((congrArg perm h).trans hpc))
    have hzoutside : ¬ data.InCut z := by
      by_cases hz : z ∈ data.hVertices
      · exact data.h_path_outside hv hXd hXe hmax z hz
      · have hzeq : z = oldRow.val.val := (hfix z hz).symm.trans hzperm
        exact hzeq.symm ▸ oldRow.property
    have hzj : z ≠ data.j := by
      intro h
      have hrow : oldRow.val.val = data.entryH := hzperm.symm.trans ((congrArg perm h).trans hpj)
      have hX : X oldRow.val.val = {data.h} := by rw [hrow, data.h_singleton]
      exact hgh (hOld.symm.trans (profile.oldSingleton_eq oldRow.val data.h hX))
    let i : data.OutsideRow := ⟨⟨z, hza, hzb, hzc⟩, hzoutside⟩
    refine ⟨i, ?_⟩
    change (if z = data.j then J else X (perm z)) = {g}
    rw [ite_eq_right hzj, hzperm, profile.oldSingleton_bundle oldRow.val, hOld]

theorem exists_optimal_outside_matching [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (K : Finset Good) (hK : K ⊆ profile.core)
    (hJK : ({profile.x, profile.beta} : Finset Good) ⊆ K) :
    ∃ M : Allocation data.OutsideRow Good,
      OnePairMatching data.outsideValuation K data.outsideOld data.outsideFloor M ∧
      OnePairSumMaximal data.outsideValuation K data.outsideOld data.outsideFloor M := by
  obtain ⟨M, hM⟩ := data.outside_matching_seed hv hXd hXe hmax K hK hJK
  exact exists_sum_maximal_one_pair data.outsideValuation K data.outsideOld data.outsideFloor M hM

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_matching_seed
#print axioms EFXExcessFour.SharedEntryData.exists_optimal_outside_matching
