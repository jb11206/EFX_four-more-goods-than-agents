module

public import EFXExcessFour.FinalCapturedSourceTests

/-! Restoring the optimal matching gives the second exposed-singleton test. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData
namespace FinalCapture

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}
variable {data : SharedEntryData v X p profile}
variable {M : Allocation data.MatchingRow Good} {t : data.MatchingRow}

theorem restore_small_z_impossible (cap : FinalCapture data M t)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (f : Good) (hf : f ∈ data.matchingCore \ M t)
    (hfavorite : ∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f)
    (hs : v data.s cap.z ≤ value v data.s {p, profile.d})
    (hz : v (data.sourceRow d) cap.z < profile.coreMaximum v (data.sourceRow d)) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  let T := data.matchingCore \ M t
  have hTc : T.card = 3 := data.matching_remainder_card (M t) ht.2.1 ht.1
  have hnonempty : (T.erase f).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hf, hTc]
    decide
  obtain ⟨g, hgfT⟩ := hnonempty
  have hgT : g ∈ T := (Finset.mem_erase.mp hgfT).2
  have hgf : g ≠ f := (Finset.mem_erase.mp hgfT).1
  let E := T.erase g
  have hfE : f ∈ E := Finset.mem_erase.mpr ⟨Ne.symm hgf, hf⟩
  have hEc : E.card = 2 := by rw [Finset.card_erase_of_mem hgT, hTc]
  have hEK : E ⊆ profile.core :=
    (Finset.erase_subset _ _).trans (Finset.sdiff_subset.trans data.matchingCore_subset)
  have hgK : g ∈ profile.core := data.matchingCore_subset (Finset.mem_sdiff.mp hgT).1
  have hrK := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hrg : data.r ≠ g := by intro h; exact hrK (h.symm ▸ hgK)
  have hhg : data.h ≠ g := by intro h; exact hhK (h.symm ▸ hgK)
  let Z₀ := data.extendMatching M
  let Z := Function.update Z₀ cap.source.val {cap.z, g}
  let released := T ∪ {data.r, data.h}
  have hsource : Z₀ cap.source.val = {cap.z} := by
    change data.extendMatching M cap.source.val = {cap.z}
    rw [data.extendMatching_other M cap.source, cap.source_bundle]
  have hZsource : Z cap.source.val = {cap.z, g} := by simp [Z]
  have hinv₀ : profile.NonsourceInventory Z₀ released := data.matching_remainder_inventory hXd M hM t ht
  have hinv : profile.NonsourceInventory Z (released.erase g) :=
    ThreePairProfile.NonsourceInventory.augment_singleton profile Z₀ released hinv₀
      cap.source.val cap.z g hsource (Finset.mem_union_left _ hgT)
  have hfloor₀ : ∀ i : profile.SingletonRow, value v i.val (X i.val) ≤ value v i.val (Z₀ i) := by
    intro i
    rw [profile.oldSingleton_bundle i]
    exact data.extendMatching_floor M hM i
  have hfloor : ∀ i : profile.SingletonRow, value v i.val (X i.val) ≤ value v i.val (Z i) := by
    intro i
    by_cases his : i = cap.source.val
    · subst i
      have hbase : value v cap.source.val.val (X cap.source.val.val) ≤ v cap.source.val.val cap.z := by
        simpa only [hsource, value_singleton] using hfloor₀ cap.source.val
      simpa only [hZsource] using
        hbase.trans (individual_le_pair_left v hnonneg _ cap.z g)
    · simpa only [Z, Function.update_of_ne his] using hfloor₀ i
  have hshape : ∀ i : profile.SingletonRow,
      ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core ∪ {cap.z}) ∨ ∃ z, Z i = {z} := by
    intro i
    by_cases his : i = cap.source.val
    · subst i
      simp only [hZsource]
      left
      refine ⟨Finset.card_le_two, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hzz | hzg
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hzz)
      · have hzg' := Finset.mem_singleton.mp hzg
        subst z
        exact Finset.mem_union_left _ hgK
    · rw [show Z i = Z₀ i by simp only [Z, Function.update_of_ne his]]
      rcases data.extendMatching_small_shape M hM i with ⟨hcard, hsub⟩ | h
      · exact Or.inl ⟨hcard, hsub.trans Finset.subset_union_left⟩
      · exact Or.inr h
  have hzRows : ∀ i : profile.SingletonRow, v i.val cap.z ≤ value v i.val (Z i) := by
    intro i
    by_cases hisrc : i = cap.source.val
    · subst i
      simpa only [hZsource] using individual_le_pair_left v hnonneg _ cap.z g
    · rw [show Z i = Z₀ i by simp only [Z, Function.update_of_ne hisrc]]
      by_cases his : i.val = data.s
      · have hi : i = data.fixedRow := Subtype.ext his
        change v i.val cap.z ≤ value v i.val (data.extendMatching M i)
        rw [hi, data.extendMatching_fixed]
        exact hs
      · let row : data.MatchingRow := ⟨i, his⟩
        change v row.val.val cap.z ≤ value v row.val.val (data.extendMatching M row.val)
        rw [data.extendMatching_other M row]
        exact cap.covered row
  have hEcore : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) E :=
    ((profile.coreMaximum_le_iff v _ _).mpr hfavorite).trans
      (individual_le_value_of_membership v hnonneg _ f E hfE)
  have hYe := data.source_menu_old_tail_efx hv hXd hXe hmax hnone Z cap.z hfloor hshape hzRows
    d E (Or.inl ⟨hEc.le, hEK.trans Finset.subset_union_left⟩) hEcore (hz.le.trans hEcore)
    (fun k _ => (cap.z_source_bound hv hXd hXe hmax hnone hM ht k).le)
  have hEsub : E ⊆ released.erase g := by
    intro z hz
    obtain ⟨hzg, hzT⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨hzg, Finset.mem_union_left _ hzT⟩
  have hrsub : ({data.r} : Finset Good) ⊆ released.erase g := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_erase.mpr ⟨hrg, Finset.mem_union_right _ (by simp)⟩
  have hhsub : ({data.h} : Finset Good) ⊆ released.erase g := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_erase.mpr ⟨hhg, Finset.mem_union_right _ (by simp)⟩
  have hEr : Disjoint E {data.r} := Finset.disjoint_singleton_right.mpr (fun h => hrK (hEK h))
  have hEh : Disjoint E {data.h} := Finset.disjoint_singleton_right.mpr (fun h => hhK (hEK h))
  have hrh : Disjoint ({data.r} : Finset Good) {data.h} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using data.goods_distinct hXd
  obtain ⟨hYd, hcomplete⟩ := data.placeSourceMenu_inventory Z (released.erase g) hinv
    d E {data.r} {data.h} hEsub hrsub hhsub hEr hEh hrh
  apply hnone
  refine ⟨_, hYd, hcomplete ?_, hYe⟩
  intro z hz
  obtain ⟨hzg, hzR⟩ := Finset.mem_erase.mp hz
  rcases Finset.mem_union.mp hzR with hzT | hzEntries
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzg, hzT⟩))
  · rcases Finset.mem_insert.mp hzEntries with hzr | hzh
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hzr))
    · exact Finset.mem_union_right _ hzh

theorem fixed_row_exposed (cap : FinalCapture data M t)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (f : Good) (hf : f ∈ data.matchingCore \ M t)
    (hfavorite : ∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f) :
    value v data.s {p, profile.d} < v data.s cap.z := by
  by_contra hnot
  have hs := le_of_not_gt hnot
  by_cases hz : profile.coreMaximum v (data.sourceRow d) ≤ v (data.sourceRow d) cap.z
  · exact cap.z_core_threshold_impossible hv hXd hXe hmax hnone hM ht d hs hz
  · exact cap.restore_small_z_impossible hv hXd hXe hmax hnone hM ht d f hf hfavorite hs
      (lt_of_not_ge hz)

end FinalCapture
end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.FinalCapture.fixed_row_exposed
