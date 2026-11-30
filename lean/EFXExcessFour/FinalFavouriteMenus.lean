module

public import EFXExcessFour.FinalSourceBounds

/-! Source assignments when the distinguished source receives its core favourite. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

omit [Fintype Good] in
@[simp] theorem sourceMenu_at_distinguished (data : SharedEntryData v X p profile)
    (d : Fin 3) (D R H : Finset Good) : data.sourceMenu d D R H d = D := by
  fin_cases d <;> simp [sourceMenu]

omit [Fintype Good] in
theorem sourceMenu_member (data : SharedEntryData v X p profile)
    (d k : Fin 3) (D R H : Finset Good) :
    data.sourceMenu d D R H k = D ∨ data.sourceMenu d D R H k = R ∨
      data.sourceMenu d D R H k = H := by
  fin_cases d <;> fin_cases k <;> simp [sourceMenu]

theorem sourceMenu_other_floor (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (d k : Fin 3) (D R H : Finset Good) (hrR : data.r ∈ R) (hhH : data.h ∈ H)
    (hkd : k ≠ d) : data.sourceFloor (data.sourceRow k) ≤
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
  fin_cases d <;> fin_cases k <;> simp_all [sourceMenu, sourceRow]

theorem sourceMenu_core_floor (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (d : Fin 3) (D R H : Finset Good) (hrR : data.r ∈ R) (hhH : data.h ∈ H)
    (hD : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) D)
    (k : Fin 3) : profile.coreMaximum v (data.sourceRow k) ≤
      value v (data.sourceRow k) (data.sourceMenu d D R H k) := by
  by_cases hkd : k = d
  · subst k
    simpa only [data.sourceMenu_at_distinguished] using hD
  · exact (data.core_le_sourceFloor hv hXd hXe hmax hnone k).trans
      (data.sourceMenu_other_floor hv hXd hXe hmax hnone d k D R H hrR hhH hkd)

def placeSourceMenu (data : SharedEntryData v X p profile)
    (Z : Allocation profile.SingletonRow Good) (d : Fin 3) (D R H : Finset Good) :
    Allocation (Fin n) Good :=
  profile.assembleSources Z (data.sourceMenu d D R H 0)
    (data.sourceMenu d D R H 1) (data.sourceMenu d D R H 2)

omit [Fintype Good] in
@[simp] theorem placeSourceMenu_source (data : SharedEntryData v X p profile)
    (Z : Allocation profile.SingletonRow Good) (d k : Fin 3) (D R H : Finset Good) :
    data.placeSourceMenu Z d D R H (data.sourceRow k) = data.sourceMenu d D R H k := by
  fin_cases k <;> simp [placeSourceMenu, sourceRow]

omit [Fintype Good] in
@[simp] theorem placeSourceMenu_row (data : SharedEntryData v X p profile)
    (Z : Allocation profile.SingletonRow Good) (d : Fin 3) (D R H : Finset Good)
    (i : profile.SingletonRow) : data.placeSourceMenu Z d D R H i.val = Z i :=
  profile.assembleSources_row Z _ _ _ i

omit [Fintype Good] in
theorem placeSourceMenu_inventory (data : SharedEntryData v X p profile)
    (Z : Allocation profile.SingletonRow Good) (released : Finset Good)
    (hinv : profile.NonsourceInventory Z released)
    (d : Fin 3) (D R H : Finset Good)
    (hDsub : D ⊆ released) (hRsub : R ⊆ released) (hHsub : H ⊆ released)
    (hDR : Disjoint D R) (hDH : Disjoint D H) (hRH : Disjoint R H) :
    DisjointBundles (data.placeSourceMenu Z d D R H) ∧
      (released ⊆ D ∪ R ∪ H → Complete (data.placeSourceMenu Z d D R H)) := by
  have hsub : ∀ k : Fin 3, data.sourceMenu d D R H k ⊆ released := by
    intro k
    rcases data.sourceMenu_member d k D R H with h | h | h
    · simpa only [h] using hDsub
    · simpa only [h] using hRsub
    · simpa only [h] using hHsub
  have hpairs := data.sourceMenu_pairwise d D R H hDR hDH hRH
  obtain ⟨hdisjoint, hcomplete⟩ := profile.assembleSources_inventory Z released hinv
    (data.sourceMenu d D R H 0) (data.sourceMenu d D R H 1) (data.sourceMenu d D R H 2)
    (hsub 0) (hsub 1) (hsub 2) (hpairs 0 1 (by decide))
    (hpairs 0 2 (by decide)) (hpairs 1 2 (by decide))
  refine ⟨hdisjoint, ?_⟩
  intro hcover
  apply hcomplete
  rw [data.sourceMenu_union]
  exact hcover

theorem placeSourceMenu_core (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (Z : Allocation profile.SingletonRow Good)
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (d : Fin 3) (D R H : Finset Good) (hrR : data.r ∈ R) (hhH : data.h ∈ H)
    (hD : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) D) :
    ∀ i g, g ∈ profile.core → v i g ≤ value v i (data.placeSourceMenu Z d D R H i) := by
  apply profile.assembleSources_core_coverage v hv hXd hXe hmax Z _ _ _ hfloor
  · intro g hg
    exact (profile.individual_le_coreMaximum v profile.a g hg).trans
      (data.sourceMenu_core_floor hv hXd hXe hmax hnone d D R H hrR hhH hD 0)
  · intro g hg
    exact (profile.individual_le_coreMaximum v profile.b g hg).trans
      (data.sourceMenu_core_floor hv hXd hXe hmax hnone d D R H hrR hhH hD 1)
  · intro g hg
    exact (profile.individual_le_coreMaximum v profile.c g hg).trans
      (data.sourceMenu_core_floor hv hXd hXe hmax hnone d D R H hrR hhH hD 2)

theorem favourite_triple_menu_efx (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (Z : Allocation profile.SingletonRow Good)
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (hshape : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ g, Z i = {g})
    (d : Fin 3) (D : Finset Good)
    (hD : profile.coreMaximum v (data.sourceRow d) ≤ value v (data.sourceRow d) D)
    (hsource : ∀ k : Fin 3, ∀ g ∈ D,
      value v (data.sourceRow k) (D.erase g) ≤ data.sourceFloor (data.sourceRow k))
    (hrows : ∀ i : profile.SingletonRow, ∀ g ∈ D, value v i.val (D.erase g) ≤ value v i.val (Z i)) :
    EFX v (data.placeSourceMenu Z d D {data.r} {data.h}) := by
  let Y := data.placeSourceMenu Z d D {data.r} {data.h}
  have hnonneg := positive_nonnegative v hv
  have hcore := data.placeSourceMenu_core hv hXd hXe hmax hnone Z hfloor
    d D {data.r} {data.h} (by simp) (by simp) hD
  have hsourceSafe : ∀ k : Fin 3, ∀ g ∈ D,
      value v (data.sourceRow k) (D.erase g) ≤ value v (data.sourceRow k) (Y (data.sourceRow k)) := by
    intro k g hg
    by_cases hkd : k = d
    · subst k
      change value v (data.sourceRow d) (D.erase g) ≤
        value v (data.sourceRow d) (data.placeSourceMenu Z d D {data.r} {data.h} (data.sourceRow d))
      rw [data.placeSourceMenu_source, data.sourceMenu_at_distinguished]
      exact value_mono v hnonneg _ (Finset.erase_subset g D)
    · have hf := data.sourceMenu_other_floor hv hXd hXe hmax hnone d k D
        {data.r} {data.h} (by simp) (by simp) hkd
      have hb := (hsource k g hg).trans hf
      simpa only [Y, data.placeSourceMenu_source] using hb
  have hDsafe : ∀ i g, g ∈ D → value v i (D.erase g) ≤ value v i (Y i) := by
    intro i g hg
    by_cases hia : i = profile.a
    · subst i
      exact hsourceSafe 0 g hg
    by_cases hib : i = profile.b
    · subst i
      exact hsourceSafe 1 g hg
    by_cases hic : i = profile.c
    · subst i
      exact hsourceSafe 2 g hg
    let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
    have hiY : Y i = Z row := data.placeSourceMenu_row Z d D {data.r} {data.h} row
    rw [hiY]
    exact hrows row g hg
  apply profile.assembleSources_efx v hnonneg Z _ _ _ hshape hcore
  intro i S hS g hg
  have hkind : S = D ∨ S = {data.r} ∨ S = {data.h} := by
    rcases hS with rfl | rfl | rfl
    · exact data.sourceMenu_member d 0 D {data.r} {data.h}
    · exact data.sourceMenu_member d 1 D {data.r} {data.h}
    · exact data.sourceMenu_member d 2 D {data.r} {data.h}
  rcases hkind with rfl | rfl | rfl
  · exact hDsafe i g hg
  · have hgr : g = data.r := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty, Y, placeSourceMenu] using value_nonnegative v hnonneg i (Y i)
  · have hgh : g = data.h := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty, Y, placeSourceMenu] using value_nonnegative v hnonneg i (Y i)

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.favourite_triple_menu_efx
