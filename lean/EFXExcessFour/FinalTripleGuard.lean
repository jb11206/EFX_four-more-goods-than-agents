module

public import EFXExcessFour.FinalFavouriteMenus

/-! The actual final matching has a later holder and a genuine triple guard. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

omit [Fintype Good] in
theorem matching_source_menu_inventory (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (D : Finset Good) (hD : D ⊆ data.matchingCore \ M t) :
    DisjointBundles (data.placeSourceMenu (data.extendMatching M) d D {data.r} {data.h}) ∧
      (data.matchingCore \ M t ⊆ D →
        Complete (data.placeSourceMenu (data.extendMatching M) d D {data.r} {data.h})) := by
  have hrK := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hDK : D ⊆ profile.core := hD.trans (Finset.sdiff_subset.trans data.matchingCore_subset)
  have hDr : Disjoint D {data.r} :=
    Finset.disjoint_singleton_right.mpr (fun hr => hrK (hDK hr))
  have hDh : Disjoint D {data.h} :=
    Finset.disjoint_singleton_right.mpr (fun hh => hhK (hDK hh))
  have hrh : Disjoint ({data.r} : Finset Good) {data.h} := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using data.goods_distinct hXd
  obtain ⟨hdisjoint, hcomplete⟩ := data.placeSourceMenu_inventory (data.extendMatching M)
    ((data.matchingCore \ M t) ∪ {data.r, data.h}) (data.matching_remainder_inventory hXd M hM t ht)
    d D {data.r} {data.h} (hD.trans Finset.subset_union_left)
    (by intro g hg; exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hg))))
    (by intro g hg; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hg)) hDr hDh hrh
  refine ⟨hdisjoint, ?_⟩
  intro hcover
  apply hcomplete
  intro g hg
  rcases Finset.mem_union.mp hg with hgT | hgrh
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hcover hgT))
  · rcases Finset.mem_insert.mp hgrh with hgr | hgh
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hgr))
    · exact Finset.mem_union_right _ hgh

theorem matching_favourite_holder_priority (data : SharedEntryData v X p profile)
    (hv : Positive v) (hgeneric : Generic v) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hbc : profile.b < profile.c)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (hd : d ≠ 0) (f : Good) (hf : f ∈ data.matchingCore \ M t)
    (hfavorite : ∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f) :
    profile.b < t.val.val := by
  have hnonneg := positive_nonnegative v hv
  let Z := data.extendMatching M
  let Y := data.placeSourceMenu Z d {f} {data.r} {data.h}
  have hfloor : ∀ i : profile.SingletonRow, value v i.val (X i.val) ≤ value v i.val (Z i) := by
    intro i
    rw [profile.oldSingleton_bundle i]
    exact data.extendMatching_floor M hM i
  have hDcore : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) {f} := by
    rw [value_singleton]
    exact (profile.coreMaximum_le_iff v _ _).mpr hfavorite
  have hsource : ∀ k : Fin 3, ∀ g ∈ ({f} : Finset Good),
      value v (data.sourceRow k) (({f} : Finset Good).erase g) ≤ data.sourceFloor (data.sourceRow k) := by
    intro k g hg
    have hgf := Finset.mem_singleton.mp hg
    subst g
    rw [Finset.erase_singleton, value_empty]
    exact (hv (data.sourceRow k) data.r).le.trans (data.entry_le_sourceFloor _)
  have hrows : ∀ i : profile.SingletonRow, ∀ g ∈ ({f} : Finset Good),
      value v i.val (({f} : Finset Good).erase g) ≤ value v i.val (Z i) := by
    intro i g hg
    have hgf := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i.val (Z i)
  have hYe : EFX v Y := data.favourite_triple_menu_efx hv hXd hXe hmax hnone Z hfloor
    (data.extendMatching_small_shape M hM) d {f} hDcore hsource hrows
  have hYd : DisjointBundles Y :=
    (data.matching_source_menu_inventory hXd M hM t ht d {f} (Finset.singleton_subset_iff.mpr hf)).1
  have hgainA : value v profile.a (X profile.a) < value v profile.a (Y profile.a) := by
    change value v profile.a (X profile.a) <
      value v profile.a (data.placeSourceMenu Z d {f} {data.r} {data.h} (data.sourceRow 0))
    rw [data.placeSourceMenu_source]
    fin_cases d
    · exact (hd rfl).elim
    · simpa [sourceMenu] using data.gain_r_a
    · simpa [sourceMenu] using data.gain_h_a
  have hgainT : value v t.val.val (X t.val.val) < value v t.val.val (Y t.val.val) := by
    simpa only [Y, data.placeSourceMenu_row, Z, data.extendMatching_other] using
      data.matching_holder_strict_gain hgeneric hXd M hM t ht
  by_contra hnot
  have htb : t.val.val < profile.b := by
    rcases lt_or_eq_of_le (le_of_not_gt hnot) with h | h
    · exact h
    · exact (t.val.property.2.1 h).elim
  have hearly : ∀ i, i < t.val.val → value v i (X i) ≤ value v i (Y i) := by
    intro i hit
    by_cases hia : i = profile.a
    · subst i
      exact hgainA.le
    have hib : i ≠ profile.b := by
      intro h
      have hbb : profile.b < profile.b := by simpa only [h] using hit.trans htb
      exact (lt_irrefl _) hbb
    have hic : i ≠ profile.c := by
      intro h
      have hcb : profile.c < profile.b := by simpa only [h] using hit.trans htb
      exact (not_lt_of_ge hbc.le) hcb
    let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
    change value v row.val (X row.val) ≤
      value v row.val (data.placeSourceMenu Z d {f} {data.r} {data.h} row.val)
    rw [data.placeSourceMenu_row]
    exact hfloor row
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses t.val.val hearly hgainT)

theorem matching_triple_has_guard (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (f : Good) (hf : f ∈ data.matchingCore \ M t)
    (hfavorite : ∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f)
    (hfixed : ∀ g ∈ data.matchingCore \ M t,
      value v data.s ((data.matchingCore \ M t).erase g) ≤ value v data.s {p, profile.d}) :
    ∃ (k : data.MatchingRow) (g : Good), g ∈ data.matchingCore \ M t ∧
      value v k.val.val (M k) < value v k.val.val ((data.matchingCore \ M t).erase g) := by
  classical
  let T := data.matchingCore \ M t
  have hTc : T.card = 3 := data.matching_remainder_card (M t) ht.2.1 ht.1
  have hfloor : ∀ i : profile.SingletonRow,
      value v i.val (X i.val) ≤ value v i.val (data.extendMatching M i) := by
    intro i
    rw [profile.oldSingleton_bundle i]
    exact data.extendMatching_floor M hM i
  have hDcore : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) T :=
    ((profile.coreMaximum_le_iff v _ _).mpr hfavorite).trans
      (individual_le_value_of_membership v (positive_nonnegative v hv) _ f T hf)
  have hsource : ∀ k : Fin 3, ∀ g ∈ T,
      value v (data.sourceRow k) (T.erase g) ≤ data.sourceFloor (data.sourceRow k) := by
    intro k g hg
    have hcard : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg, hTc]
    exact (data.matching_source_pair_bound hv hXd hXe hmax hnone M hM t ht
      k (T.erase g) (Finset.erase_subset g T) hcard).le
  by_contra hnot
  have hrows : ∀ i : profile.SingletonRow, ∀ g ∈ T,
      value v i.val (T.erase g) ≤ value v i.val (data.extendMatching M i) := by
    intro i g hg
    by_cases his : i.val = data.s
    · have hi : i = data.fixedRow := Subtype.ext his
      rw [hi, data.extendMatching_fixed]
      exact hfixed g hg
    · let row : data.MatchingRow := ⟨i, his⟩
      have hle : value v i.val (T.erase g) ≤ value v i.val (M row) :=
        le_of_not_gt (fun hgain => hnot ⟨row, g, hg, hgain⟩)
      have heq : data.extendMatching M i = M row := data.extendMatching_other M row
      rw [heq]
      exact hle
  have hYe := data.favourite_triple_menu_efx hv hXd hXe hmax hnone
    (data.extendMatching M) hfloor (data.extendMatching_small_shape M hM) d T hDcore hsource hrows
  obtain ⟨hYd, hcomplete⟩ := data.matching_source_menu_inventory hXd M hM t ht d T (fun _ hg => hg)
  exact hnone ⟨_, hYd, hcomplete (fun _ hg => hg), hYe⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.matching_favourite_holder_priority
#print axioms EFXExcessFour.SharedEntryData.matching_triple_has_guard
