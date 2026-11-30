module

public import EFXExcessFour.OutsideCurrentExtension
public import EFXExcessFour.SharedSupportedCurrent
public import EFXExcessFour.SharedSupportedHigh

/-! The complete supported-pair matching kernel, including both exposed-singleton exits. -/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
/-- An actual h-supported preferred pair leaves a residual triple. If all
residual pairs satisfy the original cut bounds and source c can attain
its core maximum, the finite outside matching gives a complete EFX
allocation. Both the current low-singleton exit and the rematched high
exit use their actual inventories. -/
theorem shared_supported_pair_kernel
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (I K : Finset Good) (hI : I ⊆ profile.core) (hIcard : I.card ≤ 2)
    (hyI : profile.y ∈ I) (hgainI : value v t (X t) < value v t I)
    (hK : K ⊆ profile.core) (hKcard : K.card = 3)
    (hJK : ({profile.x, profile.beta} : Finset Good) ⊆ K)
    (hDI : Disjoint ({p, profile.d} : Finset Good) I)
    (hDK : Disjoint ({p, profile.d} : Finset Good) K) (hIK : Disjoint I K)
    (hpartition : ({p, profile.d} : Finset Good) ∪ I ∪ K = profile.core)
    (hattain : profile.coreMaximum v profile.c ≤
      max (value v profile.c {p, profile.d}) (v profile.c data.r))
    (hcut : ∀ i, data.InCut i → ∀ P ⊆ K, P.card = 2 → value v i P < data.threshold i) :
    False := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hpartition' : K ∪ {p, profile.d} ∪ I = profile.core := by
    calc
      K ∪ {p, profile.d} ∪ I = ({p, profile.d} : Finset Good) ∪ I ∪ K := by ac_rfl
      _ = profile.core := hpartition
  obtain ⟨M, hM, hopt⟩ := data.exists_optimal_outside_matching hv hXd hXe hmax K hK hJK
  obtain ⟨o, hshape⟩ := hM.pair
  have hdiff : (K \ M o).card = 1 := by
    rw [Finset.card_sdiff_of_subset hshape.2.1, hKcard, hshape.1]
  obtain ⟨g, hdiff⟩ := Finset.card_eq_one.mp hdiff
  have hgDiff : g ∈ K \ M o := by simp [hdiff]
  obtain ⟨hgK, hgNot⟩ := Finset.mem_sdiff.mp hgDiff
  have hsplit : M o ∪ {g} = K := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hshape.2.1
  obtain ⟨C, Z, hCchoice, hCvalue, hZinv, hZfloor, hZshape, hZoutside⟩ :=
    data.outside_current_extension hv hXd hXe hmax hnone K I hK hI hDI hDK hIK
      hpartition M hM o hshape g hsplit hgNot
  have hrelease : ({data.h} : Finset Good) ∪ I ∪ C ∪ {g} =
      insert data.h (I ∪ C ∪ {g}) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hZinv' : profile.NonsourceInventory Z (({data.h} : Finset Good) ∪ I ∪ C ∪ {g}) := by
    rw [hrelease]
    exact hZinv
  have hgI : g ∉ I := fun hg => Finset.disjoint_left.mp hIK hg hgK
  have hgD : g ∉ ({p, profile.d} : Finset Good) := fun hg =>
    Finset.disjoint_left.mp hDK hg hgK
  obtain ⟨Y, hYd, hYe, hgFree, hYcover, hYa, hYb, hYc, hYrows, hYcore⟩ :=
    shared_supported_current_allocation v hv X hXd hXe hmax p profile data I C hI hIcard hyI
      hCchoice hCvalue hattain hDI g (hK hgK) hgI hgD Z hZinv' hZfloor hZshape
  have hOutside (i : data.OutsideRow) : Y i.val.val = M i :=
    (hYrows i.val).trans (hZoutside i)
  have hOld (i : profile.SingletonRow) : value v i.val (X i.val) ≤ value v i.val (Y i.val) := by
    rw [hYrows i]
    exact hZfloor i
  have hyB : v profile.b profile.y ≤ value v profile.b (Y profile.b) := by
    rw [hYb]
    simpa only [value_singleton] using value_mono v hnonneg profile.b
      (Finset.singleton_subset_iff.mpr hyI)
  by_cases hguard : ∃ (k : data.OutsideRow) (W : Finset Good),
      W ⊆ K ∧ W.card = 2 ∧ value data.outsideValuation k (M k) < value data.outsideValuation k W
  · obtain ⟨k, W, hWK, hWcard, hgainW⟩ := hguard
    obtain ⟨exposed, z, gstar, _tRow, _e, _P, Zhigh, hz, hMz, hzCovered,
        _htRow, _hchoice, _hPcard, _hPK, hPsplit, _hgP, hHighInv, hHighFloor,
        hHighShape, _hHighS, _hHighT, _hHighE⟩ :=
      data.outside_captured_nonsource_matching hv hXd hXe hmax hnone K I hK hI hKcard
        hIcard hDI hDK hIK hpartition t ht hgainI M hM hopt o k hshape W hWcard hWK hgainW
    have hzGoods : z ∈ data.outsideOldGoods := Finset.mem_of_mem_erase hz
    by_cases hlow : v profile.a z ≤ v profile.a data.h ∧
        v profile.c z ≤ max (value v profile.c {p, profile.d}) (v profile.c data.r)
    · have hzAll : ∀ i, v i z ≤ value v i (Y i) := by
        intro i
        by_cases hia : i = profile.a
        · subst i
          rw [hYa, value_singleton]
          exact hlow.1
        by_cases hib : i = profile.b
        · subst i
          exact (data.outside_old_label_low_at_b hv hXd hXe hmax z hzGoods).le.trans hyB
        by_cases hic : i = profile.c
        · subst i
          rw [hYc, hCvalue]
          exact hlow.2
        let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
        by_cases hiCut : data.InCut i
        · exact (data.outside_old_label_cut_bound hv hXd hXe hmax z hzGoods i hiCut).le.trans
            ((data.threshold_le_old hv hXd hXe hmax i).trans (hOld row))
        · let out : data.OutsideRow := ⟨row, hiCut⟩
          change v out.val.val z ≤ value v out.val.val (Y out.val.val)
          rw [hOutside out]
          exact hzCovered out
      have hYexposed : Y exposed.val.val = {z} := (hOutside exposed).trans hMz
      exact hnone (complete_by_pairing_free_good v hnonneg Y hYd hYe g hgFree hYcover
        exposed.val.val z hYexposed hzAll (fun i => hYcore i g (hK hgK)))
    · have hhigh : v profile.a data.h < v profile.a z ∨
          max (value v profile.c {p, profile.d}) (v profile.c data.r) < v profile.c z := by
        by_cases hA : v profile.a z ≤ v profile.a data.h
        · exact Or.inr (lt_of_not_ge (fun hC => hlow ⟨hA, hC⟩))
        · exact Or.inl (lt_of_not_ge hA)
      have hzCore : z ∉ profile.core := fun hzK =>
        Finset.disjoint_left.mp (profile.oldSingletonGoods_disjoint_core hXd)
          (data.outsideOld_subset_old hz) hzK
      have hzr := data.outsideOld_ne_r hv hXd hXe hmax hnone z hz
      have hzh : z ≠ data.h := (Finset.mem_erase.mp hz).1
      have hgstarK : gstar ∈ K := by rw [← hPsplit]; simp
      exact hnone (shared_supported_high_source_completion v hv X hXd hXe hmax p profile data
        hnone z gstar hzCore hzr hzh (hK hgstarK) Zhigh hHighInv hHighFloor hHighShape hattain hhigh)
  · have hpair : ∀ i, ∀ P ⊆ K, P.card = 2 → value v i P ≤ value v i (Y i) := by
      intro i P hPK hPcard
      by_cases hia : i = profile.a
      · subst i
        rw [hYa, value_singleton]
        exact (shared_h_residual_source_a_test v hv X hXd hXe hmax p profile data hnone
          t ht I K hIcard hgainI hpartition' hDK.symm hIK.symm hDI hKcard P hPK hPcard).le
      by_cases hib : i = profile.b
      · subst i
        exact (shared_supported_source_b_bound v X p profile data K hcut P hPK hPcard).le.trans hyB
      by_cases hic : i = profile.c
      · subst i
        rw [hYc, hCvalue]
        exact (shared_h_residual_source_c_bound v hv X hXd hXe hmax p profile data hnone
          t ht I K hIcard hgainI hpartition' hDK.symm hIK.symm hDI hKcard hattain P hPK hPcard).le
      let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
      by_cases hiCut : data.InCut i
      · exact (hcut i hiCut P hPK hPcard).le.trans
          ((data.threshold_le_old hv hXd hXe hmax i).trans (hOld row))
      · let out : data.OutsideRow := ⟨row, hiCut⟩
        change value v out.val.val P ≤ value v out.val.val (Y out.val.val)
        rw [hOutside out]
        exact le_of_not_gt (fun h => hguard ⟨out, P, hPK, hPcard, h⟩)
    have hYsplit : Y o.val.val ∪ {g} = K := by rw [hOutside o]; exact hsplit
    exact hnone (complete_by_residual_triple v hnonneg Y hYd hYe g hgFree hYcover
      o.val.val K hKcard hYsplit hpair)

 /-- No original h-descendant can prefer the physical y/e pair. The
proof is independent of the original holder's ranking of d and e. -/
theorem shared_h_y_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t) :
    value v t {profile.y, profile.e} ≤ value v t (X t) := by
  apply le_of_not_gt
  intro hgain
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hxa : profile.x ≠ profile.alpha := by tauto
  have hxb : profile.x ≠ profile.beta := by tauto
  have hab : profile.alpha ≠ profile.beta := by tauto
  have hI : ({profile.y, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hK : ({profile.x, profile.alpha, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hJK : ({profile.x, profile.beta} : Finset Good) ⊆ {profile.x, profile.alpha, profile.beta} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hDI : Disjoint ({p, profile.d} : Finset Good) {profile.y, profile.e} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hDK : Disjoint ({p, profile.d} : Finset Good) {profile.x, profile.alpha, profile.beta} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hIK : Disjoint ({profile.y, profile.e} : Finset Good) {profile.x, profile.alpha, profile.beta} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hpartition : ({p, profile.d} : Finset Good) ∪ {profile.y, profile.e} ∪
      {profile.x, profile.alpha, profile.beta} = profile.core := by
    ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact shared_supported_pair_kernel v hv X hXd hXe hmax p profile data hnone t ht
    {profile.y, profile.e} {profile.x, profile.alpha, profile.beta} hI Finset.card_le_two
    (by simp) hgain hK (by simp [hxa, hxb, hab]) hJK hDI hDK hIK hpartition
    (shared_y_e_attainable_source v hv X hXd hXe hmax p profile data hnone t ht hgain)
    (data.base_residual_cut_bound hv hXd hXe hmax)

end EFXExcessFour

#print axioms EFXExcessFour.shared_supported_pair_kernel
#print axioms EFXExcessFour.shared_h_y_e_bound
