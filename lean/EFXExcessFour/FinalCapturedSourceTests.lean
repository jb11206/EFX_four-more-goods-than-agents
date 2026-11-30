module

public import EFXExcessFour.FinalOldTailMenus

/-! The released old singleton is small at every source and large at the fixed row. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData
namespace FinalCapture

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}
variable {data : SharedEntryData v X p profile}
variable {M : Allocation data.MatchingRow Good} {t : data.MatchingRow}

theorem z_source_bound (cap : FinalCapture data M t)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) : v (data.sourceRow d) cap.z < data.sourceFloor (data.sourceRow d) := by
  have hgK := data.matchingCore_subset (Finset.mem_sdiff.mp cap.g_remaining).1
  have hzg : cap.z ≠ cap.g := by intro h; exact cap.z_outside_core hXd (h.symm ▸ hgK)
  have hhr : data.r ≠ data.h := data.goods_distinct hXd
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hgh : cap.g ≠ data.h := by intro h; exact hhK (h ▸ hgK)
  have hDR : Disjoint ({cap.z} : Finset Good) {data.r, cap.g} := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cap.z_ne_r, hzg⟩
  have hDH : Disjoint ({cap.z} : Finset Good) {data.h} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using cap.z_ne_h
  have hRH : Disjoint ({data.r, cap.g} : Finset Good) {data.h} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_singleton]
    exact ⟨hhr, hgh⟩
  have hcover : ({data.r, data.h, cap.z, cap.g} : Finset Good) ⊆ {cap.z} ∪ {data.r, cap.g} ∪ {data.h} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hg ⊢
    tauto
  have hRtails : ({data.r, cap.g} : Finset Good) ⊆ profile.core ∪ {data.r} := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgr | hgg
    · subst g
      exact Finset.mem_union_right _ (by simp)
    · have hgg' := Finset.mem_singleton.mp hgg
      subst g
      exact Finset.mem_union_left _ hgK
  by_contra hnot
  have hfloor : data.sourceFloor (data.sourceRow d) ≤ value v (data.sourceRow d) {cap.z} := by
    simpa only [value_singleton] using le_of_not_gt hnot
  apply hnone
  exact data.source_entry_floor_completion hv hXd hXe hmax hnone
    (data.extendMatching cap.N) {data.r, data.h, cap.z, cap.g}
    (cap.residual_inventory hXd hM ht) (cap.extended_floor hM) (cap.extended_small_shape ht)
    d {cap.z} {data.r, cap.g} {data.h}
    (by intro g hg; have hgz := Finset.mem_singleton.mp hg; simp [hgz])
    (by intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢; tauto)
    (by intro g hg; have hgh' := Finset.mem_singleton.mp hg; simp [hgh'])
    hcover hDR hDH hRH (Or.inl ⟨cap.z, rfl⟩) (Or.inr ⟨Finset.card_le_two, hRtails⟩)
    (Or.inl ⟨data.h, rfl⟩) (by simp) (by simp) hfloor

omit [Fintype Good] in
theorem z_covered_by_extended (cap : FinalCapture data M t)
    (hs : v data.s cap.z ≤ value v data.s {p, profile.d}) :
    ∀ i : profile.SingletonRow, v i.val cap.z ≤ value v i.val (data.extendMatching cap.N i) := by
  intro i
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact hs
  · let row : data.MatchingRow := ⟨i, his⟩
    have h := (cap.covered row).trans (cap.shift.weak row)
    have heq : data.extendMatching cap.N i = cap.N row := data.extendMatching_other cap.N row
    rw [heq]
    exact h

theorem z_core_threshold_impossible (cap : FinalCapture data M t)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (hs : v data.s cap.z ≤ value v data.s {p, profile.d})
    (hz : profile.coreMaximum v (data.sourceRow d) ≤ v (data.sourceRow d) cap.z) : False := by
  have hnonneg := positive_nonnegative v hv
  have hgK := data.matchingCore_subset (Finset.mem_sdiff.mp cap.g_remaining).1
  have hrK := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hgr : cap.g ≠ data.r := by intro h; exact hrK (h ▸ hgK)
  have hgh : cap.g ≠ data.h := by intro h; exact hhK (h ▸ hgK)
  have hDR : Disjoint ({cap.z, cap.g} : Finset Good) {data.r} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_singleton]
    exact ⟨cap.z_ne_r, hgr⟩
  have hDH : Disjoint ({cap.z, cap.g} : Finset Good) {data.h} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_singleton]
    exact ⟨cap.z_ne_h, hgh⟩
  have hRH : Disjoint ({data.r} : Finset Good) {data.h} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using data.goods_distinct hXd
  have hDtail : ({cap.z, cap.g} : Finset Good) ⊆ profile.core ∪ {cap.z} := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgz | hgg
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hgz)
    · have hgg' := Finset.mem_singleton.mp hgg
      subst g
      exact Finset.mem_union_left _ hgK
  have hshape : ∀ i : profile.SingletonRow,
      ((data.extendMatching cap.N i).card ≤ 2 ∧ data.extendMatching cap.N i ⊆ profile.core ∪ {cap.z}) ∨
        ∃ g, data.extendMatching cap.N i = {g} := by
    intro i
    rcases cap.extended_small_shape ht i with ⟨hc, hsub⟩ | h
    · exact Or.inl ⟨hc, hsub.trans Finset.subset_union_left⟩
    · exact Or.inr h
  have hYe := data.source_menu_old_tail_efx hv hXd hXe hmax hnone (data.extendMatching cap.N)
    cap.z (cap.extended_floor hM) hshape (cap.z_covered_by_extended hs) d {cap.z, cap.g}
    (Or.inl ⟨Finset.card_le_two, hDtail⟩)
    (hz.trans (individual_le_pair_left v hnonneg _ cap.z cap.g))
    (individual_le_pair_left v hnonneg _ cap.z cap.g)
    (fun k _ => (cap.z_source_bound hv hXd hXe hmax hnone hM ht k).le)
  obtain ⟨hYd, hcomplete⟩ := data.placeSourceMenu_inventory (data.extendMatching cap.N)
    {data.r, data.h, cap.z, cap.g} (cap.residual_inventory hXd hM ht) d {cap.z, cap.g} {data.r} {data.h}
    (by intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢; tauto)
    (by intro g hg; have hgr' := Finset.mem_singleton.mp hg; simp [hgr'])
    (by intro g hg; have hgh' := Finset.mem_singleton.mp hg; simp [hgh']) hDR hDH hRH
  apply hnone
  refine ⟨_, hYd, hcomplete ?_, hYe⟩
  intro g hg
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  tauto

end FinalCapture
end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.FinalCapture.z_source_bound
#print axioms EFXExcessFour.SharedEntryData.FinalCapture.z_core_threshold_impossible
