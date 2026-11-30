module

public import EFXExcessFour.OutsideExtension
public import EFXExcessFour.SourceInventoryReplacement

/-! Extend an outside matching by actual inside old paths and choose the better C block. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem outside_current_extension (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (K I : Finset Good) (hK : K ⊆ profile.core) (hI : I ⊆ profile.core)
    (hDI : Disjoint ({p, profile.d} : Finset Good) I)
    (hDK : Disjoint ({p, profile.d} : Finset Good) K) (hIK : Disjoint I K)
    (hpartition : ({p, profile.d} : Finset Good) ∪ I ∪ K = profile.core)
    (M : Allocation data.OutsideRow Good)
    (hM : OnePairMatching data.outsideValuation K data.outsideOld data.outsideFloor M)
    (o : data.OutsideRow) (hshape : OnePairShape K data.outsideOld M o)
    (g : Good) (hsplit : M o ∪ {g} = K) (hgNot : g ∉ M o) :
    ∃ (C : Finset Good) (Z : Allocation profile.SingletonRow Good),
      (C = {p, profile.d} ∨ C = {data.r}) ∧
      value v profile.c C = max (value v profile.c {p, profile.d}) (v profile.c data.r) ∧
      profile.NonsourceInventory Z (insert data.h (I ∪ C ∪ {g})) ∧
      (∀ i, data.singletonFloor i ≤ value (profile.singletonValuation v) i (Z i)) ∧
      (∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old}) ∧
      (∀ i : data.OutsideRow, Z i.val = M i) := by
  classical
  let B := data.outsideExtension M
  obtain ⟨hBinv, hBfloor, hBshape⟩ := data.outside_extension_inventory hv hXd hXe hmax
    K I hK hI hDK hIK hpartition M hM o hshape g hsplit hgNot
  by_cases hchoose : v profile.c data.r ≤ value v profile.c {p, profile.d}
  · refine ⟨{p, profile.d}, B, Or.inl rfl, ?_, ?_, hBfloor, hBshape, ?_⟩
    · exact (max_eq_left hchoose).symm
    · have hrelease : insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g}) =
          insert data.h (I ∪ ({p, profile.d} : Finset Good) ∪ {g}) := by
        rw [Finset.union_comm ({p, profile.d} : Finset Good) I]
      exact hrelease ▸ hBinv
    · exact data.outsideExtension_outside M
  · obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
    have haR := simple_path_avoids_distinct_source data.rPath data.source_a hra
    have hbR := simple_path_avoids_distinct_source data.rPath data.source_b hrb
    have hcR := simple_path_avoids_distinct_source data.rPath data.source_c hrc
    let perm : Equiv.Perm (Fin n) := data.rVertices.formPerm
    have hps : perm data.s = data.entryR := data.rPath.formPerm_finish
    have hfix (i : Fin n) (hi : i ∉ data.rVertices) : perm i = i :=
      List.formPerm_apply_of_notMem hi
    let permNS := profile.singletonPermutation perm (hfix profile.a haR)
      (hfix profile.b hbR) (hfix profile.c hcR)
    have hpsNS : permNS data.fixedRow = data.entryRRow := Subtype.ext hps
    have hsCut : data.InCut data.fixedRow.val := data.s_in_cut hv hXd hXe hmax hnone
    have hrCut : data.InCut data.entryRRow.val := data.r_in_cut hv hXd hXe hmax hnone
    have hentryB : B data.entryRRow = {data.r} :=
      (data.outsideExtension_inside M data.entryRRow hrCut).trans data.r_singleton
    have hDreleased : ({p, profile.d} : Finset Good) ⊆
        insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g}) := by
      intro f hf
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
    let Z : Allocation profile.SingletonRow Good :=
      Function.update (fun i => B (permNS i)) data.fixedRow {p, profile.d}
    have hZs : Z data.fixedRow = {p, profile.d} := by simp [Z]
    have hZother (i : profile.SingletonRow) (hi : i ≠ data.fixedRow) : Z i = B (permNS i) := by
      simp only [Z, Function.update_of_ne hi]
    have hZinv := profile.replace_permuted_singleton_inventory B
      (insert data.h (({p, profile.d} : Finset Good) ∪ I ∪ {g})) hBinv
      permNS data.fixedRow data.entryRRow hpsNS data.r hentryB {p, profile.d} hDreleased
    have hgK : g ∈ K := by rw [← hsplit]; simp
    have hDcore : ({p, profile.d} : Finset Good) ⊆ profile.core := by
      intro f hf
      simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
      tauto
    have hhD : data.h ∉ ({p, profile.d} : Finset Good) := fun hh =>
      profile.singleton_outside_core hXd data.entryH data.h data.h_singleton (hDcore hh)
    have hgD : g ∉ ({p, profile.d} : Finset Good) := fun hg =>
      Finset.disjoint_left.mp hDK hg hgK
    have hrelease := replace_singleton_release_identity ({p, profile.d} : Finset Good) I
      data.h g data.r hDI hhD hgD
    have hZinv' : profile.NonsourceInventory Z (insert data.h (I ∪ {data.r} ∪ {g})) :=
      hrelease ▸ hZinv
    have houtside (i : data.OutsideRow) : Z i.val = M i := by
      have hiR : i.val.val ∉ data.rVertices := fun hm =>
        i.property (data.r_path_inside hv hXd hXe hmax hnone _ hm)
      have his : i.val ≠ data.fixedRow := fun heq => i.property
        ((congrArg Subtype.val heq).symm ▸ hsCut)
      have hpermI : permNS i.val = i.val := Subtype.ext (hfix _ hiR)
      rw [hZother i.val his, hpermI]
      exact data.outsideExtension_outside M i
    have hZfloor : ∀ i, data.singletonFloor i ≤
        value (profile.singletonValuation v) i (Z i) := by
      intro i
      by_cases his : i = data.fixedRow
      · subst i
        rw [hZs]
        exact data.gain_s.le
      · rw [hZother i his]
        by_cases hiR : i.val ∈ data.rVertices
        · have hdonorCut := data.r_path_inside hv hXd hXe hmax hnone _
            (List.formPerm_apply_mem_of_mem hiR)
          change data.singletonFloor i ≤
            value (profile.singletonValuation v) i (data.outsideExtension M (permNS i))
          rw [data.outsideExtension_inside M (permNS i) hdonorCut]
          change value v i.val (X i.val) ≤ value v i.val (X (perm i.val))
          exact (data.rPath.edge_to_successor i.val hiR (fun heq => his (Subtype.ext heq))).le
        · have hpermI : permNS i = i := Subtype.ext (hfix _ hiR)
          rw [hpermI]
          exact hBfloor i
    have hZshape : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old} := by
      intro i
      by_cases his : i = data.fixedRow
      · subst i
        rw [hZs]
        refine Or.inl ⟨?_, hDcore⟩
        exact (Finset.card_insert_le p ({profile.d} : Finset Good)).trans (by simp)
      · rw [hZother i his]
        exact hBshape (permNS i)
    refine ⟨{data.r}, Z, Or.inr rfl, ?_, hZinv', hZfloor, hZshape, houtside⟩
    rw [value_singleton, max_eq_right (le_of_lt (lt_of_not_ge hchoose))]

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_current_extension
