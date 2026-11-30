module

public import EFXExcessFour.FinalMatchingRemainder
public import EFXExcessFour.SharedHolderTests

/-! Actual source entry floors and the three choices of source assignment. -/

@[expose] public section

namespace EFXExcessFour

theorem individual_le_value_of_membership
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (g : Good) (S : Finset Good) (hg : g ∈ S) : v i g ≤ value v i S := by
  simpa only [value_singleton] using
    value_mono v hv i (Finset.singleton_subset_iff.mpr hg)

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

def sourceFloor (data : SharedEntryData v X p profile) (i : Fin n) : ℝ :=
  if i = profile.c then max (profile.coreMaximum v i) (v i data.r) else v i data.r

@[simp] theorem sourceFloor_a (data : SharedEntryData v X p profile) :
    data.sourceFloor profile.a = v profile.a data.r := by simp [sourceFloor, profile.ac]

@[simp] theorem sourceFloor_b (data : SharedEntryData v X p profile) :
    data.sourceFloor profile.b = v profile.b data.r := by simp [sourceFloor, profile.bc]

@[simp] theorem sourceFloor_c (data : SharedEntryData v X p profile) :
    data.sourceFloor profile.c = max (profile.coreMaximum v profile.c) (v profile.c data.r) := by
  simp [sourceFloor]

theorem entry_le_sourceFloor (data : SharedEntryData v X p profile) (i : Fin n) :
    v i data.r ≤ data.sourceFloor i := by
  by_cases hic : i = profile.c
  · simp only [sourceFloor, ite_eq_left hic]
    exact le_max_right _ _
  · simp only [sourceFloor, ite_eq_right hic]
    exact le_rfl

abbrev sourceRow (_data : SharedEntryData v X p profile) : Fin 3 → Fin n :=
  ![profile.a, profile.b, profile.c]

theorem core_le_sourceFloor [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (k : Fin 3) : profile.coreMaximum v (data.sourceRow k) ≤ data.sourceFloor (data.sourceRow k) := by
  fin_cases k
  · change profile.coreMaximum v profile.a ≤ data.sourceFloor profile.a
    rw [data.sourceFloor_a]
    exact (profile.coreMaximum_le_old v hv hXd hXe hmax profile.a).trans data.gain_r_a.le
  · change profile.coreMaximum v profile.b ≤ data.sourceFloor profile.b
    rw [data.sourceFloor_b]
    exact ((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
      (shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone).le
  · change profile.coreMaximum v profile.c ≤ data.sourceFloor profile.c
    rw [data.sourceFloor_c]
    exact le_max_left _ _

theorem sourceFloor_a_below_h [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    data.sourceFloor profile.a < v profile.a data.h := by
  rw [data.sourceFloor_a]
  exact shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone

theorem sourceFloor_c_below_h (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X) :
    data.sourceFloor profile.c < v profile.c data.h := by
  rw [data.sourceFloor_c]
  apply max_lt
  · exact (profile.coreMaximum_le_old v hv hXd hXe hmax profile.c).trans_lt data.gain_h_c
  · exact (data.private_r profile.c profile.ac.symm).trans_lt data.gain_h_c

def sourceMenu (_data : SharedEntryData v X p profile)
    (distinguished : Fin 3) (D R H : Finset Good) : Fin 3 → Finset Good :=
  if distinguished = 0 then ![D, R, H] else
    if distinguished = 1 then ![R, D, H] else ![H, R, D]

theorem sourceMenu_union (data : SharedEntryData v X p profile)
    (d : Fin 3) (D R H : Finset Good) :
    data.sourceMenu d D R H 0 ∪ data.sourceMenu d D R H 1 ∪ data.sourceMenu d D R H 2 = D ∪ R ∪ H := by
  fin_cases d <;> dsimp [sourceMenu] <;> ac_rfl

theorem sourceMenu_pairwise (data : SharedEntryData v X p profile)
    (d : Fin 3) (D R H : Finset Good)
    (hDR : Disjoint D R) (hDH : Disjoint D H) (hRH : Disjoint R H) :
    ∀ k l : Fin 3, k ≠ l → Disjoint (data.sourceMenu d D R H k) (data.sourceMenu d D R H l) := by
  intro k l hkl
  fin_cases d <;> fin_cases k <;> fin_cases l <;> simp_all [sourceMenu, disjoint_comm]

theorem sourceMenu_floor [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (d : Fin 3) (D R H : Finset Good) (hrR : data.r ∈ R) (hhH : data.h ∈ H)
    (hD : data.sourceFloor (data.sourceRow d) ≤ value v (data.sourceRow d) D) :
    ∀ k : Fin 3, data.sourceFloor (data.sourceRow k) ≤
      value v (data.sourceRow k) (data.sourceMenu d D R H k) := by
  have hnonneg := positive_nonnegative v hv
  have hAR : data.sourceFloor profile.a ≤ value v profile.a R := by
    rw [data.sourceFloor_a]
    exact individual_le_value_of_membership v hnonneg profile.a data.r R hrR
  have hBR : data.sourceFloor profile.b ≤ value v profile.b R := by
    rw [data.sourceFloor_b]
    exact individual_le_value_of_membership v hnonneg profile.b data.r R hrR
  have hAH : data.sourceFloor profile.a ≤ value v profile.a H :=
    (data.sourceFloor_a_below_h hv hXd hXe hmax hnone).le.trans
      (individual_le_value_of_membership v hnonneg profile.a data.h H hhH)
  have hCH : data.sourceFloor profile.c ≤ value v profile.c H :=
    (data.sourceFloor_c_below_h hv hXd hXe hmax).le.trans
      (individual_le_value_of_membership v hnonneg profile.c data.h H hhH)
  intro k
  fin_cases d
  · fin_cases k
    · simpa [sourceMenu, sourceRow] using hD
    · simpa [sourceMenu, sourceRow] using hBR
    · simpa [sourceMenu, sourceRow] using hCH
  · fin_cases k
    · simpa [sourceMenu, sourceRow] using hAR
    · simpa [sourceMenu, sourceRow] using hD
    · simpa [sourceMenu, sourceRow] using hCH
  · fin_cases k
    · simpa [sourceMenu, sourceRow] using hAH
    · simpa [sourceMenu, sourceRow] using hBR
    · simpa [sourceMenu, sourceRow] using hD

theorem sourceMenu_small_shape (data : SharedEntryData v X p profile)
    (d : Fin 3) (D R H tails : Finset Good)
    (hD : (∃ g, D = {g}) ∨ D.card ≤ 2 ∧ D ⊆ tails)
    (hR : (∃ g, R = {g}) ∨ R.card ≤ 2 ∧ R ⊆ tails)
    (hH : (∃ g, H = {g}) ∨ H.card ≤ 2 ∧ H ⊆ tails) :
    ∀ k : Fin 3, (∃ g, data.sourceMenu d D R H k = {g}) ∨
      (data.sourceMenu d D R H k).card ≤ 2 ∧ data.sourceMenu d D R H k ⊆ tails := by
  intro k
  fin_cases d <;> fin_cases k <;> simp_all [sourceMenu]

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.core_le_sourceFloor
#print axioms EFXExcessFour.SharedEntryData.sourceMenu_floor
