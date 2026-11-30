module

public import EFXExcessFour.OutsideMatchingFamily
public import EFXExcessFour.OldPermutationMatching
public import EFXExcessFour.FinalMatchingFamily

/-! Original owner information and old-only references for the outside family. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

def singletonFloor (_data : SharedEntryData v X p profile) : profile.SingletonRow → ℝ :=
  fun i => value v i.val (X i.val)

theorem outsideOldGoods_not_inside_label (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (i : profile.SingletonRow) (hi : data.InCut i.val)
    (g : Good) (hg : g ∈ data.outsideOldGoods) : g ≠ profile.oldSingleton i := by
  intro heq
  obtain ⟨j, hj⟩ := (data.mem_outsideOldGoods g).mp hg
  have hji := profile.oldSingleton_injective hXd (hj.trans heq)
  exact j.property (hji.symm ▸ hi)

theorem h_mem_outsideOldGoods (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X) :
    data.h ∈ data.outsideOldGoods := by
  let i : data.OutsideRow :=
    ⟨data.entryHRow, data.h_path_outside hv hXd hXe hmax data.entryH data.hPath.start_mem⟩
  exact (data.mem_outsideOldGoods data.h).mpr
    ⟨i, profile.oldSingleton_eq data.entryHRow data.h data.h_singleton⟩

theorem outsideOld_ne_r [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (g : Good) (hg : g ∈ data.outsideOld) : g ≠ data.r := by
  have hne := data.outsideOldGoods_not_inside_label hXd data.entryRRow
    (data.r_in_cut hv hXd hXe hmax hnone) g (Finset.mem_of_mem_erase hg)
  simpa only [profile.oldSingleton_eq data.entryRRow data.r data.r_singleton] using hne

theorem outside_old_label_cut_bound (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : g ∈ data.outsideOldGoods)
    (i : Fin n) (hi : data.InCut i) : v i g < data.threshold i := by
  obtain ⟨owner, howner⟩ := (data.mem_outsideOldGoods g).mp hg
  have hsingle : X owner.val.val = {g} := (profile.oldSingleton_bundle owner.val).trans
    (congrArg (fun z : Good => ({z} : Finset Good)) howner)
  exact outside_old_good_cut_bound v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
    owner.val.val owner.val.property.1 owner.val.property.2.1 owner.val.property.2.2
    owner.property g hsingle i hi

theorem outside_old_label_low_at_b (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : g ∈ data.outsideOldGoods) : v profile.b g < v profile.b profile.y := by
  have hbound := data.outside_old_label_cut_bound hv hXd hXe hmax g hg profile.b Relation.ReflTransGen.refl
  have hthreshold : data.threshold profile.b = profile.coreMaximum v profile.b := by
    simp [threshold, priorityThreshold, not_lt_of_ge data.q_before_b.le]
  rw [hthreshold] at hbound
  exact hbound.trans_le ((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b)

/-- The original r-to-s and h-to-t shifts, with both pair blocks removed,
match exactly all old singleton goods other than r,h. This reference may
cross the cut on its h path and is defined on all original nonsources. -/
theorem two_suffix_old_reference (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (t : Fin n)
    (ht : Relation.ReflTransGen (Envy v X) data.entryH t) :
    ∃ (tRow : profile.SingletonRow) (N : Allocation profile.SingletonRow Good),
      tRow.val = t ∧ data.fixedRow ≠ tRow ∧
      OldSingletonMatching (profile.singletonValuation v)
        (profile.oldSingletonGoods \ {data.r, data.h}) data.singletonFloor {data.fixedRow, tRow} N := by
  classical
  obtain ⟨right, ph⟩ := exists_simple_directed_path (Envy v X) ht
  have hpaths := data.h_supported_path_disjoint_r t right ph
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
  obtain ⟨hha, hhb, hhc⟩ := profile.singleton_owner_distinct data.entryH data.h data.h_singleton
  have haL := simple_path_avoids_distinct_source data.rPath data.source_a hra
  have hbL := simple_path_avoids_distinct_source data.rPath data.source_b hrb
  have hcL := simple_path_avoids_distinct_source data.rPath data.source_c hrc
  have haR := simple_path_avoids_distinct_source ph data.source_a hha
  have hbR := simple_path_avoids_distinct_source ph data.source_b hhb
  have hcR := simple_path_avoids_distinct_source ph data.source_c hhc
  obtain ⟨perm, hps, hpt, hedgeL, hedgeR, hfix⟩ := disjoint_path_permutation data.rPath ph hpaths
  have hpa := hfix profile.a haL haR
  have hpb := hfix profile.b hbL hbR
  have hpc := hfix profile.c hcL hcR
  let permNS := profile.singletonPermutation perm hpa hpb hpc
  let tRow : profile.SingletonRow := ⟨t, data.h_supported_not_source t ht⟩
  have hst : data.fixedRow ≠ tRow := by
    intro heq
    have hval : data.s = t := congrArg Subtype.val heq
    exact hpaths t (hval ▸ data.rPath.finish_mem) ph.finish_mem
  have hsRow : permNS data.fixedRow = data.entryRRow := Subtype.ext hps
  have htRow : permNS tRow = data.entryHRow := Subtype.ext hpt
  let holes : Finset profile.SingletonRow := {data.fixedRow, tRow}
  have hfloor : ∀ i : profile.SingletonRow, i ∉ holes →
      data.singletonFloor i ≤ profile.singletonValuation v i (profile.oldSingleton (permNS i)) := by
    intro i hi
    have his : i.val ≠ data.s := by
      intro heq
      exact hi (Finset.mem_insert.mpr (Or.inl (Subtype.ext heq)))
    have hit : i.val ≠ t := by
      intro heq
      exact hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext heq))))
    change value v i.val (X i.val) ≤ v i.val (profile.oldSingleton (permNS i))
    rw [← value_singleton v i.val (profile.oldSingleton (permNS i)),
      ← profile.oldSingleton_bundle (permNS i)]
    change value v i.val (X i.val) ≤ value v i.val (X (perm i.val))
    by_cases hiL : i.val ∈ data.rVertices
    · exact (hedgeL i.val hiL his).le
    · by_cases hiR : i.val ∈ right
      · exact (hedgeR i.val hiR hit).le
      · rw [hfix i.val hiL hiR]
  have hmissing : holes.image (fun i => profile.oldSingleton (permNS i)) = {data.r, data.h} := by
    simp only [holes, Finset.image_insert, Finset.image_singleton, hsRow, htRow,
      profile.oldSingleton_eq data.entryRRow data.r data.r_singleton,
      profile.oldSingleton_eq data.entryHRow data.h data.h_singleton]
  have hvalid := oldPermutationMatching_valid (profile.singletonValuation v) profile.oldSingleton
    (profile.oldSingleton_injective hXd) permNS holes data.singletonFloor hfloor
  rw [hmissing] at hvalid
  exact ⟨tRow, oldPermutationMatching profile.oldSingleton permNS holes, rfl, hst, hvalid⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_old_label_cut_bound
#print axioms EFXExcessFour.SharedEntryData.two_suffix_old_reference
