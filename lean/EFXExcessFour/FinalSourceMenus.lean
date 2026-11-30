module

public import EFXExcessFour.FinalSourceFloors

/-!
# Source-table completions with the physical r tail exposed

Every nonsource retains its actual old floor and therefore covers r by
privacy. Every source attains its derived source floor. These comparisons
are checked against the actual assembled allocation and its real tails.
-/

@[expose] public section

namespace EFXExcessFour

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem source_entry_floor_completion (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (Z : Allocation profile.SingletonRow Good) (released : Finset Good)
    (hinv : profile.NonsourceInventory Z released)
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (hshape : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ g, Z i = {g})
    (d : Fin 3) (D R H : Finset Good)
    (hDsub : D ⊆ released) (hRsub : R ⊆ released) (hHsub : H ⊆ released)
    (hcover : released ⊆ D ∪ R ∪ H)
    (hDR : Disjoint D R) (hDH : Disjoint D H) (hRH : Disjoint R H)
    (hDshape : (∃ g, D = {g}) ∨ D.card ≤ 2 ∧ D ⊆ profile.core ∪ {data.r})
    (hRshape : (∃ g, R = {g}) ∨ R.card ≤ 2 ∧ R ⊆ profile.core ∪ {data.r})
    (hHshape : (∃ g, H = {g}) ∨ H.card ≤ 2 ∧ H ⊆ profile.core ∪ {data.r})
    (hrR : data.r ∈ R) (hhH : data.h ∈ H)
    (hDfloor : data.sourceFloor (data.sourceRow d) ≤ value v (data.sourceRow d) D) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  let blocks := data.sourceMenu d D R H
  let Y := profile.assembleSources Z (blocks 0) (blocks 1) (blocks 2)
  have hsub : ∀ k : Fin 3, blocks k ⊆ released := by
    intro k
    fin_cases d <;> fin_cases k <;> simp_all [blocks, sourceMenu]
  have hpairs : ∀ k l : Fin 3, k ≠ l → Disjoint (blocks k) (blocks l) :=
    data.sourceMenu_pairwise d D R H hDR hDH hRH
  obtain ⟨hYd, hcomplete⟩ := profile.assembleSources_inventory Z released hinv
    (blocks 0) (blocks 1) (blocks 2) (hsub 0) (hsub 1) (hsub 2)
    (hpairs 0 1 (by decide)) (hpairs 0 2 (by decide)) (hpairs 1 2 (by decide))
  have hYcomplete : Complete Y := by
    apply hcomplete
    change released ⊆ data.sourceMenu d D R H 0 ∪ data.sourceMenu d D R H 1 ∪ data.sourceMenu d D R H 2
    rw [data.sourceMenu_union]
    exact hcover
  have hsourceFloors := data.sourceMenu_floor hv hXd hXe hmax hnone d D R H hrR hhH hDfloor
  have hactual : ∀ k : Fin 3, data.sourceFloor (data.sourceRow k) ≤
      value v (data.sourceRow k) (Y (data.sourceRow k)) := by
    intro k
    fin_cases k
    · change data.sourceFloor profile.a ≤ value v profile.a (profile.assembleSources Z _ _ _ profile.a)
      rw [profile.assembleSources_a]
      exact hsourceFloors 0
    · change data.sourceFloor profile.b ≤ value v profile.b (profile.assembleSources Z _ _ _ profile.b)
      rw [profile.assembleSources_b]
      exact hsourceFloors 1
    · change data.sourceFloor profile.c ≤ value v profile.c (profile.assembleSources Z _ _ _ profile.c)
      rw [profile.assembleSources_c]
      exact hsourceFloors 2
  have hcore : ∀ i g, g ∈ profile.core → v i g ≤ value v i (Y i) := by
    apply profile.assembleSources_core_coverage v hv hXd hXe hmax Z (blocks 0) (blocks 1) (blocks 2) hfloor
    · intro g hg
      exact (profile.individual_le_coreMaximum v profile.a g hg).trans
        ((data.core_le_sourceFloor hv hXd hXe hmax hnone 0).trans (hsourceFloors 0))
    · intro g hg
      exact (profile.individual_le_coreMaximum v profile.b g hg).trans
        ((data.core_le_sourceFloor hv hXd hXe hmax hnone 1).trans (hsourceFloors 1))
    · intro g hg
      exact (profile.individual_le_coreMaximum v profile.c g hg).trans
        ((data.core_le_sourceFloor hv hXd hXe hmax hnone 2).trans (hsourceFloors 2))
  have hentry : ∀ i, v i data.r ≤ value v i (Y i) := by
    intro i
    by_cases hia : i = profile.a
    · subst i
      exact (data.entry_le_sourceFloor profile.a).trans (hactual 0)
    by_cases hib : i = profile.b
    · subst i
      exact (data.entry_le_sourceFloor profile.b).trans (hactual 1)
    by_cases hic : i = profile.c
    · subst i
      exact (data.entry_le_sourceFloor profile.c).trans (hactual 2)
    let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
    change v i data.r ≤ value v i (profile.assembleSources Z _ _ _ i)
    rw [profile.assembleSources_row Z (blocks 0) (blocks 1) (blocks 2) row]
    exact (data.private_r i hia).trans (hfloor row)
  have hsmall := data.sourceMenu_small_shape d D R H (profile.core ∪ {data.r}) hDshape hRshape hHshape
  have haccept : ∀ i, AcceptsThree v i (Y i) (blocks 0) (blocks 1) (blocks 2) := by
    intro i
    apply accepts_three_of_small_tails v (positive_nonnegative v hv) i (Y i)
      (blocks 0) (blocks 1) (blocks 2) (profile.core ∪ {data.r})
    · intro k
      fin_cases k
      · exact hsmall 0
      · exact hsmall 1
      · exact hsmall 2
    · intro g hg
      rcases Finset.mem_union.mp hg with hgK | hgr
      · exact hcore i g hgK
      · have hgr' : g = data.r := Finset.mem_singleton.mp hgr
        subst g
        exact hentry i
  exact ⟨Y, hYd, hYcomplete,
    profile.assembleSources_efx v (positive_nonnegative v hv) Z (blocks 0) (blocks 1) (blocks 2)
      hshape hcore haccept⟩

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.source_entry_floor_completion
