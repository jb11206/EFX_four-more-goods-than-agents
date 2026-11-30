module

public import EFXExcessFour.GuardCuts
public import EFXExcessFour.SharedOriginCut

/-!
# Source packing against accepted blocks in the fixed cut

An accepted core block at a cut row prevents a disjoint core block from
covering the displaced later source. The c-origin replacement preserves
the original cut and gives the corresponding bound for source a as well.
-/

@[expose] public section

namespace EFXExcessFour

theorem original_cut_third_source_packing
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hqc : q < profile.c)
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hPsafe : DeletionSafe v (profile.coreMaximum v) P)
    (hHsafe : DeletionSafe v (profile.coreMaximum v) H)
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i)
    (haccepted : priorityThreshold v X (profile.coreMaximum v) q i ≤ value v i H) :
    value v profile.c P < profile.coreMaximum v profile.c := by
  classical
  by_contra hnot
  have hP : profile.coreMaximum v profile.c ≤ value v profile.c P := le_of_not_gt hnot
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q left pa hactive
  have hcoutside : ¬ OriginalCutMember v X p profile q left profile.c := by
    intro hcin
    have hrow := alternating_cut_mem_rows v _ _ _ _ hM.matching hcin
    exact ((mem_originalCutRows q profile.c profile.c).mp hrow).2 rfl
  have hcnot : profile.c ∉ left := by
    intro hcL
    exact profile.ac (source_reachable_eq profile.c hc (pa.reaches_mem _ hcL))
  have hdisjoint : ∀ z, z ∈ left → z ∈ [profile.c] → False := by
    intro z hzL hzC
    exact hcnot ((List.mem_singleton.mp hzC) ▸ hzL)
  have hPfloor : priorityThreshold v X (profile.coreMaximum v) q profile.c ≤ value v profile.c P := by
    simpa [priorityThreshold, not_lt_of_ge hqc.le] using hP
  obtain ⟨N, hN, _hsame, hroute, hfree, _hretained⟩ :=
    original_cut_two_path_menu v hv X hXd hXe hmax p profile ha hb hc q profile.c
      left [profile.c] pa (SimpleDirectedPath.single profile.c) hdisjoint hactive
      hcoutside P hPcore hQP hPsafe hPfloor
  have hiU := (mem_alternatingCut v (priorityThreshold v X (profile.coreMaximum v) q)
    (originalCutRows q profile.c) profile.b
    (originalCutAllocation X profile.b q left {p, profile.y}) i).mpr hi
  have hbound : value v i H < priorityThreshold v X (profile.coreMaximum v) q i := by
    apply anchored_cut_fresh_safe_block_strict v X hmax (profile.coreMaximum v) q
      _ profile.b N hN i (hroute i hiU) H _ hHsafe
    intro k
    apply Finset.disjoint_left.mpr
    intro g hgH hgN
    have hgQ : g ∉ ({p, profile.y} : Finset Good) :=
      fun hg => Finset.disjoint_left.mp hQH hg hgH
    have hgP : g ∉ P := fun hg => Finset.disjoint_left.mp hPH hg hgH
    exact hfree g (hHcore hgH) hgQ hgP k hgN
  exact (not_lt_of_ge haccepted) hbound

/-- Both source-packing inequalities hold on the same original cut when
the anchor is shared and precedes both displaced sources. -/
theorem shared_original_cut_source_packing
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c q right)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hqa : q < profile.a) (hqc : q < profile.c)
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hPsafe : DeletionSafe v (profile.coreMaximum v) P)
    (hHsafe : DeletionSafe v (profile.coreMaximum v) H)
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i)
    (haccepted : priorityThreshold v X (profile.coreMaximum v) q i ≤ value v i H) :
    value v profile.a P < profile.coreMaximum v profile.a ∧
      value v profile.c P < profile.coreMaximum v profile.c := by
  classical
  refine ⟨?_, original_cut_third_source_packing v hv X hXd hXe hmax p profile ha hb hc
    q left pa hactive hqc P H hPcore hHcore hQP hQH hPH hPsafe hHsafe i hi haccepted⟩
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  let M := originalCutAllocation X profile.b q left {p, profile.y}
  let U := alternatingCut v floor (originalCutRows q profile.c) profile.b M
  let N := originalCutAllocation X profile.b q right {p, profile.y}
  obtain ⟨hN, _hsame, hroute, _hfree⟩ :=
    shared_original_cut_switch v hv X hXd hXe hmax p profile ha hb hc q left right pa pc hactive
  have hiU : i ∈ U := (mem_alternatingCut v floor _ profile.b M i).mpr hi
  have hsub : U ⊆ originalCutRows q profile.a := by
    intro k hk
    have hkU := (mem_alternatingCut v floor _ profile.b M k).mp hk
    have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q left pa hactive
    have hkrow := alternating_cut_mem_rows v floor _ profile.b M hM.matching hkU
    have hkq := ((mem_originalCutRows q profile.c k).mp hkrow).1
    have hka : k ≠ profile.a := by
      intro heq
      exact original_cut_path_outside v hv X hXd hXe hmax p profile hb hc
        q left pa hactive profile.a pa.start_mem (heq ▸ hkU)
    exact (mem_originalCutRows q profile.a k).mpr ⟨hkq, hka⟩
  have hrel : ThresholdArrow v floor U N ≤ ThresholdArrow v floor (originalCutRows q profile.a) N := by
    intro a b hedge
    exact ⟨hsub hedge.1, hsub hedge.2.1, hedge.2.2⟩
  have hfull : InAlternatingCut v floor (originalCutRows q profile.a) profile.b N i :=
    Relation.ReflTransGen.mono hrel profile.b i (hroute i hiU)
  have hiswapped : OriginalCutMember v X p profile.swapAC q right i := by
    unfold OriginalCutMember
    rw [profile.swapAC_coreMaximum v]
    exact hfull
  have hPcore' : P ⊆ profile.swapAC.core := by simpa only [profile.swapAC_core] using hPcore
  have hHcore' : H ⊆ profile.swapAC.core := by simpa only [profile.swapAC_core] using hHcore
  have hPsafe' : DeletionSafe v (profile.swapAC.coreMaximum v) P := by
    simpa only [profile.swapAC_coreMaximum v] using hPsafe
  have hHsafe' : DeletionSafe v (profile.swapAC.coreMaximum v) H := by
    simpa only [profile.swapAC_coreMaximum v] using hHsafe
  have haccepted' : priorityThreshold v X (profile.swapAC.coreMaximum v) q i ≤ value v i H := by
    simpa only [profile.swapAC_coreMaximum v] using haccepted
  have hbound := original_cut_third_source_packing v hv X hXd hXe hmax p profile.swapAC
    hc hb ha q right pc hactive hqa P H hPcore' hHcore' hQP hQH hPH
    hPsafe' hHsafe' i hiswapped haccepted'
  have hsource : profile.swapAC.c = profile.a := rfl
  rw [profile.swapAC_coreMaximum v, hsource] at hbound
  exact hbound

end EFXExcessFour

#print axioms EFXExcessFour.original_cut_third_source_packing
#print axioms EFXExcessFour.shared_original_cut_source_packing
