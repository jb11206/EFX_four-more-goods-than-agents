module

public import EFXExcessFour.FinalSourceMenus

/-! Every two-good deletion of a matching remainder is below each source floor. -/

@[expose] public section

namespace EFXExcessFour

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem matching_source_pair_bound (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (E : Finset Good) (hE : E ⊆ data.matchingCore \ M t) (hEc : E.card = 2) :
    value v (data.sourceRow d) E < data.sourceFloor (data.sourceRow d) := by
  classical
  by_contra hnot
  have hDfloor := le_of_not_gt hnot
  let T := data.matchingCore \ M t
  have hTcard : T.card = 3 := data.matching_remainder_card (M t) ht.2.1 ht.1
  have hETcard : (T \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset hE, hTcard, hEc]
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hETcard
  have heDiff : e ∈ T \ E := by rw [he]; simp
  have heT := (Finset.mem_sdiff.mp heDiff).1
  have heE := (Finset.mem_sdiff.mp heDiff).2
  have hpart : E ∪ {e} = T := by
    rw [← he]
    exact Finset.union_sdiff_of_subset hE
  have hTK : T ⊆ profile.core := Finset.sdiff_subset.trans data.matchingCore_subset
  have hEK : E ⊆ profile.core := hE.trans hTK
  have heK := hTK heT
  have hrK : data.r ∉ profile.core :=
    profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK : data.h ∉ profile.core :=
    profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hrh := data.goods_distinct hXd
  have hDR : Disjoint E ({data.r, e} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgE hgR
    rcases Finset.mem_insert.mp hgR with hgr | hge
    · subst g
      exact hrK (hEK hgE)
    · have hge' : g = e := Finset.mem_singleton.mp hge
      subst g
      exact heE hgE
  have hDH : Disjoint E ({data.h} : Finset Good) := by
    apply Finset.disjoint_singleton_right.mpr
    exact fun h => hhK (hEK h)
  have hRH : Disjoint ({data.r, e} : Finset Good) {data.h} := by
    apply Finset.disjoint_singleton_right.mpr
    intro h
    rcases Finset.mem_insert.mp h with hhr | hhe
    · exact hrh hhr.symm
    · have hhe' : data.h = e := Finset.mem_singleton.mp hhe
      exact hhK (hhe'.symm ▸ heK)
  have hDsub : E ⊆ T ∪ {data.r, data.h} :=
    hE.trans (Finset.subset_union_left)
  have hRsub : ({data.r, e} : Finset Good) ⊆ T ∪ {data.r, data.h} := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgr | hge
    · subst g
      exact Finset.mem_union_right _ (by simp)
    · have hge' : g = e := Finset.mem_singleton.mp hge
      subst g
      exact Finset.mem_union_left _ heT
  have hHsub : ({data.h} : Finset Good) ⊆ T ∪ {data.r, data.h} := by
    intro g hg
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hg)
  have hcover : T ∪ {data.r, data.h} ⊆ E ∪ {data.r, e} ∪ {data.h} := by
    rw [← hpart]
    intro g hg
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hRtails : ({data.r, e} : Finset Good) ⊆ profile.core ∪ {data.r} := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgr | hge
    · subst g
      exact Finset.mem_union_right _ (by simp)
    · have hge' : g = e := Finset.mem_singleton.mp hge
      subst g
      exact Finset.mem_union_left _ heK
  have hfloor : ∀ i : profile.SingletonRow,
      value v i.val (X i.val) ≤ value v i.val (data.extendMatching M i) := by
    intro i
    rw [profile.oldSingleton_bundle i]
    exact data.extendMatching_floor M hM i
  apply hnone
  exact data.source_entry_floor_completion hv hXd hXe hmax hnone
    (data.extendMatching M) (T ∪ {data.r, data.h})
    (data.matching_remainder_inventory hXd M hM t ht) hfloor (data.extendMatching_small_shape M hM)
    d E {data.r, e} {data.h} hDsub hRsub hHsub hcover hDR hDH hRH
    (Or.inr ⟨hEc.le, hEK.trans Finset.subset_union_left⟩)
    (Or.inr ⟨Finset.card_le_two, hRtails⟩) (Or.inl ⟨data.h, rfl⟩)
    (by simp) (by simp) hDfloor

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.matching_source_pair_bound
