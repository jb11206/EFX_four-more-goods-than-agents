module

public import EFXExcessFour.FinalMatchingFamily

/-!
# Restoring the fixed row of a feasible final matching

The extension has exactly two core recipients and releases exactly the
two physical old goods r and h. Its old-good arrow paths therefore start
at the actual original owners of those goods.
-/

@[expose] public section

namespace EFXExcessFour

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

def extendMatching (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good) : Allocation profile.SingletonRow Good :=
  fun i => if h : i.val = data.s then {p, profile.d} else M ⟨i, h⟩

theorem extendMatching_fixed (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good) : data.extendMatching M data.fixedRow = {p, profile.d} := by
  simp [extendMatching, fixedRow]

theorem extendMatching_other (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good) (i : data.MatchingRow) :
    data.extendMatching M i.val = M i := by
  simp [extendMatching, i.property]

theorem fixed_pair_subset_core (data : SharedEntryData v X p profile) :
    ({p, profile.d} : Finset Good) ⊆ profile.core := by
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]

theorem fixed_pair_disjoint_matchingCore (data : SharedEntryData v X p profile) :
    Disjoint ({p, profile.d} : Finset Good) data.matchingCore := by
  apply Finset.disjoint_left.mpr
  intro g hg hL
  exact (Finset.mem_sdiff.mp hL).2 hg

theorem extendMatching_floor (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M) :
    ∀ i : profile.SingletonRow,
      value (profile.singletonValuation v) i {profile.oldSingleton i} ≤
        value (profile.singletonValuation v) i (data.extendMatching M i) := by
  intro i
  change value v i.val {profile.oldSingleton i} ≤ value v i.val (data.extendMatching M i)
  rw [← profile.oldSingleton_bundle i]
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact data.gain_s.le
  · let row : data.MatchingRow := ⟨i, his⟩
    have heq : data.extendMatching M i = M row := data.extendMatching_other M row
    rw [heq]
    exact hM.floor_le row

theorem matching_block_core_or_old (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (i : data.MatchingRow) :
    M i ⊆ data.matchingCore ∨ ∃ g ∈ data.matchingOld, M i = {g} := by
  obtain ⟨t, hcard, hcore, hsingle⟩ := hM.pair
  by_cases hit : i = t
  · subst i
    exact Or.inl hcore
  · exact Or.inr (hsingle i hit)

theorem fixed_pair_disjoint_matching (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (i : data.MatchingRow) : Disjoint ({p, profile.d} : Finset Good) (M i) := by
  rcases data.matching_block_core_or_old M hM i with hcore | ⟨g, hg, hMi⟩
  · exact data.fixed_pair_disjoint_matchingCore.mono_right hcore
  · rw [hMi]
    apply Finset.disjoint_singleton_right.mpr
    intro hgD
    exact Finset.disjoint_left.mp (profile.oldSingletonGoods_disjoint_core hXd)
      (Finset.mem_sdiff.mp hg).1 (data.fixed_pair_subset_core hgD)

theorem extendMatching_disjoint (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M) :
    DisjointBundles (data.extendMatching M) := by
  intro i j hij
  by_cases his : i.val = data.s
  · have hi : i = data.fixedRow := Subtype.ext his
    have hjs : j.val ≠ data.s := fun h => hij (Subtype.ext (his.trans h.symm))
    rw [hi, data.extendMatching_fixed, data.extendMatching_other M ⟨j, hjs⟩]
    exact data.fixed_pair_disjoint_matching hXd M hM ⟨j, hjs⟩
  · by_cases hjs : j.val = data.s
    · have hj : j = data.fixedRow := Subtype.ext hjs
      rw [hj, data.extendMatching_fixed, data.extendMatching_other M ⟨i, his⟩]
      exact (data.fixed_pair_disjoint_matching hXd M hM ⟨i, his⟩).symm
    · rw [data.extendMatching_other M ⟨i, his⟩, data.extendMatching_other M ⟨j, hjs⟩]
      exact hM.disjoint (fun h => hij (congrArg Subtype.val h))

theorem core_block_is_core_recipient (_data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (Y : Allocation profile.SingletonRow Good)
    (i : profile.SingletonRow) (hi : Y i ⊆ profile.core) :
    CoreRecipient profile.oldSingleton Y i := by
  intro j hj
  exact profile.oldSingleton_outside_core hXd j (hi hj)

theorem extendMatching_shape (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M) :
    ∀ i : profile.SingletonRow,
      CoreRecipient profile.oldSingleton (data.extendMatching M) i ∨
        ∃ j : profile.SingletonRow, data.extendMatching M i = {profile.oldSingleton j} := by
  intro i
  by_cases his : i.val = data.s
  · left
    apply data.core_block_is_core_recipient hXd
    have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact data.fixed_pair_subset_core
  · let row : data.MatchingRow := ⟨i, his⟩
    have hYi : data.extendMatching M i = M row := data.extendMatching_other M row
    rcases data.matching_block_core_or_old M hM row with hcore | ⟨g, hg, hMi⟩
    · left
      apply data.core_block_is_core_recipient hXd
      rw [hYi]
      exact hcore.trans data.matchingCore_subset
    · right
      obtain ⟨j, hj⟩ := (profile.mem_oldSingletonGoods g).mp (Finset.mem_sdiff.mp hg).1
      exact ⟨j, hYi.trans (hMi.trans (congrArg (fun z : Good => ({z} : Finset Good)) hj.symm))⟩

theorem extendMatching_core_recipients (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (_hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    ∀ i : profile.SingletonRow,
      CoreRecipient profile.oldSingleton (data.extendMatching M) i ↔ i = data.fixedRow ∨ i = t.val := by
  intro i
  constructor
  · intro hcore
    by_cases his : i.val = data.s
    · exact Or.inl (Subtype.ext his)
    · let row : data.MatchingRow := ⟨i, his⟩
      by_cases hit : row = t
      · exact Or.inr (congrArg Subtype.val hit)
      · obtain ⟨g, hg, hMi⟩ := ht.2.2 row hit
        obtain ⟨j, hj⟩ := (profile.mem_oldSingletonGoods g).mp (Finset.mem_sdiff.mp hg).1
        apply False.elim
        apply hcore j
        rw [data.extendMatching_other M row, hMi, hj]
        simp
  · rintro (rfl | rfl)
    · apply data.core_block_is_core_recipient hXd
      rw [data.extendMatching_fixed]
      exact data.fixed_pair_subset_core
    · apply data.core_block_is_core_recipient hXd
      rw [data.extendMatching_other]
      exact ht.2.1.trans data.matchingCore_subset

theorem extendMatching_free_old (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M) :
    ∀ i : profile.SingletonRow,
      Free (data.extendMatching M) (profile.oldSingleton i) ↔
        i = data.entryRRow ∨ i = data.entryHRow := by
  have hR : profile.oldSingleton data.entryRRow = data.r :=
    profile.oldSingleton_eq data.entryRRow data.r data.r_singleton
  have hH : profile.oldSingleton data.entryHRow = data.h :=
    profile.oldSingleton_eq data.entryHRow data.h data.h_singleton
  intro i
  constructor
  · intro hfree
    by_contra hnot
    have hgr : profile.oldSingleton i ≠ data.r := by
      intro h
      apply hnot
      exact Or.inl (profile.oldSingleton_injective hXd (h.trans hR.symm))
    have hgh : profile.oldSingleton i ≠ data.h := by
      intro h
      apply hnot
      exact Or.inr (profile.oldSingleton_injective hXd (h.trans hH.symm))
    have hg : profile.oldSingleton i ∈ data.matchingOld := by
      apply Finset.mem_sdiff.mpr
      refine ⟨(profile.mem_oldSingletonGoods _).mpr ⟨i, rfl⟩, ?_⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hgr hgh
    obtain ⟨j, hj⟩ := hM.old_covered _ hg
    apply hfree j.val
    rw [data.extendMatching_other, hj]
    simp
  · intro hreleased j hmem
    have hgEntry : profile.oldSingleton i ∈ ({data.r, data.h} : Finset Good) := by
      rcases hreleased with rfl | rfl
      · simp [hR]
      · simp [hH]
    by_cases hjs : j.val = data.s
    · have hj : j = data.fixedRow := Subtype.ext hjs
      rw [hj, data.extendMatching_fixed] at hmem
      exact profile.oldSingleton_outside_core hXd i (data.fixed_pair_subset_core hmem)
    · let row : data.MatchingRow := ⟨j, hjs⟩
      have hmem' : profile.oldSingleton i ∈ M row := by
        have heq : data.extendMatching M j = M row := data.extendMatching_other M row
        rw [heq] at hmem
        exact hmem
      rcases data.matching_block_core_or_old M hM row with hcore | ⟨g, hg, hMi⟩
      · exact profile.oldSingleton_outside_core hXd i (data.matchingCore_subset (hcore hmem'))
      · have hgi : profile.oldSingleton i = g := by simpa only [hMi, Finset.mem_singleton] using hmem'
        exact (Finset.mem_sdiff.mp hg).2 (hgi ▸ hgEntry)

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.extendMatching_disjoint
#print axioms EFXExcessFour.SharedEntryData.extendMatching_free_old
