module

public import EFXExcessFour.FinalCapture

/-! Reconstructing every physical block after the final capture. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData
namespace FinalCapture

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}
variable {data : SharedEntryData v X p profile}
variable {M : Allocation data.MatchingRow Good} {t : data.MatchingRow}

theorem goods (cap : FinalCapture data M t)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) (g : Good) :
    (∃ i, g ∈ cap.N i) ↔ g ∈ cap.pair ∨ g ∈ M t ∨ (g ∈ data.matchingOld ∧ g ≠ cap.z) := by
  constructor
  · rintro ⟨i, hgi⟩
    rcases (cap.shift.blocks (cap.N i)).mp ⟨i, rfl⟩ with hD | ⟨j, hjs, hj⟩
    · change cap.N i = cap.pair at hD
      exact Or.inl (Eq.mp (congrArg (fun S : Finset Good => g ∈ S) hD) hgi)
    · have hgj : g ∈ M j := hj.symm ▸ hgi
      by_cases hjt : j = t
      · exact Or.inr (Or.inl (hjt ▸ hgj))
      · obtain ⟨z, hz, hMj⟩ := ht.2.2 j hjt
        have hgz : g = z := by simpa only [hMj, Finset.mem_singleton] using hgj
        refine Or.inr (Or.inr ⟨hgz.symm ▸ hz, ?_⟩)
        intro h
        have hgSource : g ∈ M cap.source := by
          rw [cap.source_bundle]
          exact Finset.mem_singleton.mpr h
        exact Finset.disjoint_left.mp (hM.disjoint hjs) hgj hgSource
  · rintro (hgD | hgP | ⟨hgOld, hgz⟩)
    · exact ⟨cap.guard, by simpa only [cap.guard_bundle] using hgD⟩
    · exact ⟨t, by simpa only [cap.holder_bundle] using hgP⟩
    · obtain ⟨i, hi⟩ := hM.old_covered g hgOld
      have his : i ≠ cap.source := by
        intro h
        subst i
        have hg : g ∈ M cap.source := by simp [hi]
        exact hgz (by simpa only [cap.source_bundle, Finset.mem_singleton] using hg)
      obtain ⟨j, hj⟩ := (cap.shift.blocks {g}).mpr (Or.inr ⟨i, his, hi⟩)
      exact ⟨j, by simp [hj]⟩

theorem extended_goods (cap : FinalCapture data M t)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) (g : Good) :
    (∃ i : profile.SingletonRow, g ∈ data.extendMatching cap.N i) ↔
      g ∈ ({p, profile.d} : Finset Good) ∨ g ∈ cap.pair ∨ g ∈ M t ∨
        (g ∈ data.matchingOld ∧ g ≠ cap.z) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases his : i.val = data.s
    · have heq : i = data.fixedRow := Subtype.ext his
      exact Or.inl (by simpa only [heq, data.extendMatching_fixed] using hi)
    · let row : data.MatchingRow := ⟨i, his⟩
      have heq : data.extendMatching cap.N i = cap.N row := data.extendMatching_other cap.N row
      rw [heq] at hi
      exact Or.inr ((cap.goods hM ht g).mp ⟨row, hi⟩)
  · rintro (hgD | hrest)
    · exact ⟨data.fixedRow, by simpa only [data.extendMatching_fixed] using hgD⟩
    · obtain ⟨i, hi⟩ := (cap.goods hM ht g).mpr hrest
      exact ⟨i.val, by simpa only [data.extendMatching_other] using hi⟩

theorem extended_floor (cap : FinalCapture data M t)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M) :
    ∀ i : profile.SingletonRow,
      value v i.val (X i.val) ≤ value v i.val (data.extendMatching cap.N i) := by
  intro i
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact data.gain_s.le
  · let row : data.MatchingRow := ⟨i, his⟩
    rw [data.extendMatching_other cap.N row]
    exact (hM.floor_le row).trans (cap.shift.weak row)

theorem extended_small_shape (cap : FinalCapture data M t)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    ∀ i : profile.SingletonRow,
      ((data.extendMatching cap.N i).card ≤ 2 ∧ data.extendMatching cap.N i ⊆ profile.core) ∨
        ∃ g, data.extendMatching cap.N i = {g} := by
  intro i
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact Or.inl ⟨Finset.card_le_two, data.fixed_pair_subset_core⟩
  · let row : data.MatchingRow := ⟨i, his⟩
    rw [data.extendMatching_other cap.N row]
    rcases cap.block_shape ht row with ⟨hcard, hsub⟩ | ⟨g, _, hg⟩
    · exact Or.inl ⟨hcard, hsub.trans data.matchingCore_subset⟩
    · exact Or.inr ⟨g, hg⟩

theorem fixed_disjoint (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (i : data.MatchingRow) : Disjoint ({p, profile.d} : Finset Good) (cap.N i) := by
  rcases cap.block_shape ht i with ⟨_, hsub⟩ | ⟨g, hg, hi⟩
  · exact data.fixed_pair_disjoint_matchingCore.mono_right hsub
  · rw [hi]
    exact Finset.disjoint_singleton_right.mpr (fun h =>
      Finset.disjoint_left.mp (profile.oldSingletonGoods_disjoint_core hXd)
        (Finset.mem_sdiff.mp hg).1 (data.fixed_pair_subset_core h))

theorem extended_disjoint (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    DisjointBundles (data.extendMatching cap.N) := by
  intro i j hij
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    have hjs : j.val ≠ data.s := fun h => hij (Subtype.ext (his.trans h.symm))
    rw [hi, data.extendMatching_fixed, data.extendMatching_other cap.N ⟨j, hjs⟩]
    exact cap.fixed_disjoint hXd ht ⟨j, hjs⟩
  · by_cases hjs : j.val = data.s
    · have hj : j = data.fixedRow := Subtype.ext hjs
      rw [hj, data.extendMatching_fixed, data.extendMatching_other cap.N ⟨i, his⟩]
      exact (cap.fixed_disjoint hXd ht ⟨i, his⟩).symm
    · rw [data.extendMatching_other cap.N ⟨i, his⟩, data.extendMatching_other cap.N ⟨j, hjs⟩]
      exact cap.shift.disjoint (fun h => hij (congrArg Subtype.val h))

theorem z_outside_core (cap : FinalCapture data M t) (hXd : DisjointBundles X) : cap.z ∉ profile.core :=
  fun hz => Finset.disjoint_left.mp (profile.oldSingletonGoods_disjoint_core hXd)
    (Finset.mem_sdiff.mp cap.z_old).1 hz

theorem z_ne_r (cap : FinalCapture data M t) : cap.z ≠ data.r := by
  intro h
  exact (Finset.mem_sdiff.mp cap.z_old).2 (by simp [h])

theorem z_ne_h (cap : FinalCapture data M t) : cap.z ≠ data.h := by
  intro h
  exact (Finset.mem_sdiff.mp cap.z_old).2 (by simp [h])

theorem residual_inventory (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    profile.NonsourceInventory (data.extendMatching cap.N) {data.r, data.h, cap.z, cap.g} := by
  have hrK := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hzK := cap.z_outside_core hXd
  have hgL := (Finset.mem_sdiff.mp cap.g_remaining).1
  have hgP := (Finset.mem_sdiff.mp cap.g_remaining).2
  have hgK := data.matchingCore_subset hgL
  have hgD : cap.g ∉ ({p, profile.d} : Finset Good) := (Finset.mem_sdiff.mp hgL).2
  have hgPair : cap.g ∉ cap.pair := by simp [pair]
  have hnotOldCore : ∀ g, g ∈ data.matchingOld → g ∉ profile.core := by
    intro g hg hK
    exact Finset.disjoint_left.mp (profile.oldSingletonGoods_disjoint_core hXd)
      (Finset.mem_sdiff.mp hg).1 hK
  refine ⟨cap.extended_disjoint hXd ht, ?_, ?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro g hg hgi
    have halloc := (cap.extended_goods hM ht g).mp ⟨i, hgi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · rcases halloc with h | h | h | ⟨h, _⟩
      · exact hrK (data.fixed_pair_subset_core h)
      · exact hrK (data.matchingCore_subset (cap.pair_subset h))
      · exact hrK (data.matchingCore_subset (ht.2.1 h))
      · exact (Finset.mem_sdiff.mp h).2 (by simp)
    · rcases halloc with h | h | h | ⟨h, _⟩
      · exact hhK (data.fixed_pair_subset_core h)
      · exact hhK (data.matchingCore_subset (cap.pair_subset h))
      · exact hhK (data.matchingCore_subset (ht.2.1 h))
      · exact (Finset.mem_sdiff.mp h).2 (by simp)
    · rcases halloc with h | h | h | ⟨_, h⟩
      · exact hzK (data.fixed_pair_subset_core h)
      · exact hzK (data.matchingCore_subset (cap.pair_subset h))
      · exact hzK (data.matchingCore_subset (ht.2.1 h))
      · exact h rfl
    · rcases halloc with h | h | h | ⟨h, _⟩
      · exact hgD h
      · exact hgPair h
      · exact hgP h
      · exact hnotOldCore _ h hgK
  · intro g
    by_cases hg : g ∈ ({data.r, data.h, cap.z, cap.g} : Finset Good)
    · exact Or.inl hg
    · right
      apply (cap.extended_goods hM ht g).mpr
      rcases profile.core_or_oldSingletonGoods g with hK | hOld
      · by_cases hD : g ∈ ({p, profile.d} : Finset Good)
        · exact Or.inl hD
        · have hL : g ∈ data.matchingCore := Finset.mem_sdiff.mpr ⟨hK, hD⟩
          by_cases hP : g ∈ M t
          · exact Or.inr (Or.inr (Or.inl hP))
          · have hgg : g ≠ cap.g := by intro h; exact hg (by simp [h])
            exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hgg, Finset.mem_sdiff.mpr ⟨hL, hP⟩⟩))
      · have hentries : g ∉ ({data.r, data.h} : Finset Good) := by
          intro h
          apply hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          tauto
        have hgz : g ≠ cap.z := by intro h; exact hg (by simp [h])
        exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hOld, hentries⟩, hgz⟩))

end FinalCapture
end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.FinalCapture.residual_inventory
