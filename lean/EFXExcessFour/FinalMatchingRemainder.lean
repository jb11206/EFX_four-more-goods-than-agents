module

public import EFXExcessFour.FinalMatchingSupport
public import EFXExcessFour.SourceAssembly

/-! Exact three-good core remainder and the two released entry goods. -/

@[expose] public section

namespace EFXExcessFour

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem matchingCore_eq (data : SharedEntryData v X p profile) :
    data.matchingCore = {profile.x, profile.alpha, profile.y, profile.beta, profile.e} := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  ext g
  simp only [matchingCore, ThreePairProfile.core, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  aesop

theorem matchingCore_card (data : SharedEntryData v X p profile) : data.matchingCore.card = 5 := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hxα : profile.x ≠ profile.alpha := by tauto
  have hxy : profile.x ≠ profile.y := by tauto
  have hxβ : profile.x ≠ profile.beta := by tauto
  have hxe : profile.x ≠ profile.e := by tauto
  have hαy : profile.alpha ≠ profile.y := by tauto
  have hαβ : profile.alpha ≠ profile.beta := by tauto
  have hαe : profile.alpha ≠ profile.e := by tauto
  have hyβ : profile.y ≠ profile.beta := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have hβe : profile.beta ≠ profile.e := by tauto
  rw [data.matchingCore_eq]
  simp [hxα, hxy, hxβ, hxe, hαy, hαβ, hαe, hyβ, hye, hβe]

theorem matching_remainder_card (data : SharedEntryData v X p profile)
    (P : Finset Good) (hP : P ⊆ data.matchingCore) (hPc : P.card = 2) :
    (data.matchingCore \ P).card = 3 := by
  rw [Finset.card_sdiff_of_subset hP, data.matchingCore_card, hPc]

theorem extendMatching_small_shape (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M) :
    ∀ i : profile.SingletonRow,
      ((data.extendMatching M i).card ≤ 2 ∧ data.extendMatching M i ⊆ profile.core) ∨
        ∃ g, data.extendMatching M i = {g} := by
  intro i
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact Or.inl ⟨Finset.card_le_two, data.fixed_pair_subset_core⟩
  · let row : data.MatchingRow := ⟨i, his⟩
    rw [data.extendMatching_other M row]
    obtain ⟨t, hcard, hcore, hsingles⟩ := hM.pair
    by_cases hit : row = t
    · rw [hit]
      exact Or.inl ⟨hcard.le, hcore.trans data.matchingCore_subset⟩
    · obtain ⟨g, _, hg⟩ := hsingles row hit
      exact Or.inr ⟨g, hg⟩

theorem extendMatching_goods (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (g : Good) :
    (∃ i : profile.SingletonRow, g ∈ data.extendMatching M i) ↔
      g ∈ ({p, profile.d} : Finset Good) ∨ g ∈ M t ∨ g ∈ data.matchingOld := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases his : i.val = data.s
    · have heq : i = data.fixedRow := Subtype.ext his
      exact Or.inl (by simpa only [heq, data.extendMatching_fixed] using hi)
    · let row : data.MatchingRow := ⟨i, his⟩
      have hMi : g ∈ M row := by
        change g ∈ data.extendMatching M row.val at hi
        rw [data.extendMatching_other M row] at hi
        exact hi
      by_cases hit : row = t
      · exact Or.inr (Or.inl (hit ▸ hMi))
      · obtain ⟨z, hz, hMz⟩ := ht.2.2 row hit
        have hgz : g = z := by simpa only [hMz, Finset.mem_singleton] using hMi
        exact Or.inr (Or.inr (hgz.symm ▸ hz))
  · rintro (h | h | h)
    · exact ⟨data.fixedRow, by simpa only [data.extendMatching_fixed] using h⟩
    · exact ⟨t.val, by simpa only [data.extendMatching_other] using h⟩
    · obtain ⟨i, hi⟩ := hM.old_covered g h
      exact ⟨i.val, by simp only [data.extendMatching_other, hi, Finset.mem_singleton]⟩

theorem matching_remainder_inventory (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    profile.NonsourceInventory (data.extendMatching M)
      ((data.matchingCore \ M t) ∪ {data.r, data.h}) := by
  have hrK : data.r ∉ profile.core :=
    profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK : data.h ∉ profile.core :=
    profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  refine ⟨data.extendMatching_disjoint hXd M hM, ?_, ?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro g hgR hgZ
    have hgAllocated := (data.extendMatching_goods M hM t ht g).mp ⟨i, hgZ⟩
    rcases Finset.mem_union.mp hgR with hgT | hgEntries
    · obtain ⟨hgL, hgP⟩ := Finset.mem_sdiff.mp hgT
      rcases hgAllocated with hgD | hgP' | hgOld
      · exact (Finset.mem_sdiff.mp hgL).2 hgD
      · exact hgP hgP'
      · exact Finset.disjoint_left.mp (profile.oldSingletonGoods_disjoint_core hXd)
          (Finset.mem_sdiff.mp hgOld).1 (data.matchingCore_subset hgL)
    · have hgNotCore : g ∉ profile.core := by
        rcases Finset.mem_insert.mp hgEntries with hgr | hgh
        · exact hgr.symm ▸ hrK
        · exact (Finset.mem_singleton.mp hgh).symm ▸ hhK
      rcases hgAllocated with hgD | hgP | hgOld
      · exact hgNotCore (data.fixed_pair_subset_core hgD)
      · exact hgNotCore (data.matchingCore_subset (ht.2.1 hgP))
      · exact (Finset.mem_sdiff.mp hgOld).2 hgEntries
  · intro g
    rcases profile.core_or_oldSingletonGoods g with hgK | hgOld
    · by_cases hgD : g ∈ ({p, profile.d} : Finset Good)
      · exact Or.inr ((data.extendMatching_goods M hM t ht g).mpr (Or.inl hgD))
      · have hgL : g ∈ data.matchingCore := Finset.mem_sdiff.mpr ⟨hgK, hgD⟩
        by_cases hgP : g ∈ M t
        · exact Or.inr ((data.extendMatching_goods M hM t ht g).mpr (Or.inr (Or.inl hgP)))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hgL, hgP⟩))
    · by_cases hgEntries : g ∈ ({data.r, data.h} : Finset Good)
      · exact Or.inl (Finset.mem_union_right _ hgEntries)
      · exact Or.inr ((data.extendMatching_goods M hM t ht g).mpr
          (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hgOld, hgEntries⟩))))

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.matching_remainder_card
#print axioms EFXExcessFour.SharedEntryData.matching_remainder_inventory
