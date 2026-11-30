module

public import EFXExcessFour.OptimalCapture
public import EFXExcessFour.Endgame

/-!+# Actual threshold matchings and alternating cuts

The matching is an allocation of physical goods with one empty row. An
alternating arrow goes from a row to the current owner of an acceptable
singleton. Reachability starts at the genuinely empty row. A simple path
rotates those actual singleton bundles and fills its last row with a fresh
block. No bound on the path length or numerical approximation is used.
-/

@[expose] public section

namespace EFXExcessFour

/-- The original priority is retained: earlier rows keep their old utility,
and later rows use the stated core floor. -/
def priorityThreshold {n : ℕ} {Good : Type*}
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (coreFloor : Fin n → ℝ) (anchor i : Fin n) : ℝ :=
  if i < anchor then value v i (X i) else coreFloor i

theorem priorityThreshold_le_old {n : ℕ} {Good : Type*}
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (coreFloor : Fin n → ℝ) (anchor : Fin n)
    (hcore : ∀ i, coreFloor i ≤ value v i (X i)) (i : Fin n) :
    priorityThreshold v X coreFloor anchor i ≤ value v i (X i) := by
  unfold priorityThreshold
  split_ifs <;> first | exact le_rfl | exact hcore i

theorem core_le_priorityThreshold {n : ℕ} {Good : Type*}
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (coreFloor : Fin n → ℝ) (anchor : Fin n)
    (hcore : ∀ i, coreFloor i ≤ value v i (X i)) (i : Fin n) :
    coreFloor i ≤ priorityThreshold v X coreFloor anchor i := by
  unfold priorityThreshold
  split_ifs <;> first | exact hcore i | exact le_rfl

/-- A physical singleton matching on `rows`, with exactly `vacant` empty.
The allocation may additionally contain fixed bundles outside the row set. -/
structure ThresholdMatching {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good) : Prop where
  vacant_mem : vacant ∈ rows
  vacant_empty : M vacant = ∅
  disjoint : DisjointBundles M
  singletons : ∀ i, i ∈ rows → i ≠ vacant → ∃ g, M i = {g}
  meets_floor : ∀ i, i ∈ rows → i ≠ vacant → floor i ≤ value v i (M i)

/-- A threshold edge followed by the old matching edge, with the intermediate
physical good recorded by the receiving row's actual singleton bundle. -/
def ThresholdArrow {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (M : Allocation Agent Good) (i j : Agent) : Prop :=
  i ∈ rows ∧ j ∈ rows ∧ ∃ g, M j = {g} ∧ floor i ≤ v i g

def InAlternatingCut {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good) (i : Agent) : Prop :=
  Relation.ReflTransGen (ThresholdArrow v floor rows M) vacant i

theorem alternating_cut_contains_vacancy {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good) :
    InAlternatingCut v floor rows vacant M vacant := Relation.ReflTransGen.refl

theorem alternating_cut_mem_rows {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good)
    (hmatching : ThresholdMatching v floor rows vacant M)
    {i : Agent} (hi : InAlternatingCut v floor rows vacant M i) : i ∈ rows := by
  induction hi with
  | refl => exact hmatching.vacant_mem
  | tail _ edge _ => exact edge.2.1

theorem alternating_cut_closed {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good)
    {i j : Agent} (hi : InAlternatingCut v floor rows vacant M i)
    (hedge : ThresholdArrow v floor rows M i j) :
    InAlternatingCut v floor rows vacant M j := hi.tail hedge

/-- Every acceptable singleton owned by a matching row is owned inside the
cut whenever it is acceptable at a row already in the cut. -/
theorem alternating_cut_owner_closed {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good)
    (hmatching : ThresholdMatching v floor rows vacant M)
    {i j : Agent} (hi : InAlternatingCut v floor rows vacant M i)
    (hj : j ∈ rows) (g : Good) (hgood : M j = {g})
    (haccept : floor i ≤ v i g) : InAlternatingCut v floor rows vacant M j := by
  exact hi.tail ⟨alternating_cut_mem_rows v floor rows vacant M hmatching hi,
    hj, g, hgood, haccept⟩

/-- The strict cut inequality follows from actual matching ownership. -/
theorem outside_matching_good_strict {Agent Good : Type*}
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good)
    (hmatching : ThresholdMatching v floor rows vacant M)
    {i j : Agent} (hi : InAlternatingCut v floor rows vacant M i)
    (hj : j ∈ rows) (hjoutside : ¬ InAlternatingCut v floor rows vacant M j)
    (g : Good) (hgood : M j = {g}) : v i g < floor i := by
  by_contra hnot
  exact hjoutside (alternating_cut_owner_closed v floor rows vacant M hmatching
    hi hj g hgood (le_of_not_gt hnot))

/-- A concrete alternating reroute fills its terminal row, preserves every
previously allocated good, and meets all matching thresholds. -/
theorem threshold_path_sink {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good)
    (hmatching : ThresholdMatching v floor rows vacant M)
    (sink : Agent) (vertices : List Agent)
    (path : SimpleDirectedPath (ThresholdArrow v floor rows M) vacant sink vertices)
    (P : Finset Good) (hfresh : ∀ j, Disjoint P (M j))
    (hP : floor sink ≤ value v sink P) :
    ∃ Y : Allocation Agent Good,
      DisjointBundles Y ∧ Y sink = P ∧
      (∀ i, i ∉ rows → Y i = M i) ∧
      (∀ i, i ∉ vertices → Y i = M i) ∧
      (∀ i, i ∈ rows → floor i ≤ value v i (Y i)) ∧
      (∀ i, Y i = P ∨ ∃ j, Y i = M j) ∧
      (∀ g, (∃ i, g ∈ Y i) ↔ g ∈ P ∨ ∃ i, g ∈ M i) := by
  let perm := vertices.formPerm
  let Y : Allocation Agent Good := Function.update (fun i => M (perm i)) sink P
  have hterminal : Y sink = P := by simp [Y]
  have hother : ∀ i, i ≠ sink → Y i = M (perm i) := by
    intro i hi
    simp [Y, Function.update_of_ne hi]
  have hperm : perm sink = vacant := path.formPerm_finish
  have hpathrows : ∀ i, i ∈ vertices → i ∈ rows := by
    intro i hi
    exact alternating_cut_mem_rows v floor rows vacant M hmatching (path.reaches_mem i hi)
  have hoffpath : ∀ i, i ∉ vertices → Y i = M i := by
    intro i hi
    have hine : i ≠ sink := fun heq => hi (heq.symm ▸ path.finish_mem)
    rw [hother i hine]
    exact congrArg M (List.formPerm_apply_of_notMem hi)
  have hYd : DisjointBundles Y := by
    apply disjoint_update (fun i => M (perm i)) (permute_disjoint M hmatching.disjoint perm)
      sink P
    intro i _hi
    exact hfresh (perm i)
  refine ⟨Y, hYd, hterminal, ?_, hoffpath, ?_, ?_, ?_⟩
  · intro i hi
    exact hoffpath i (fun hmem => hi (hpathrows i hmem))
  · intro i hi
    by_cases hisink : i = sink
    · subst i
      simpa only [hterminal] using hP
    · by_cases himem : i ∈ vertices
      · obtain ⟨_, _, g, hgood, hbound⟩ := path.edge_to_successor i himem hisink
        rw [hother i hisink, hgood, value_singleton]
        exact hbound
      · have hine : i ≠ vacant := fun heq => himem (heq.symm ▸ path.start_mem)
        rw [hoffpath i himem]
        exact hmatching.meets_floor i hi hine
  · intro i
    by_cases hi : i = sink
    · subst i
      exact Or.inl hterminal
    · exact Or.inr ⟨perm i, hother i hi⟩
  · intro g
    constructor
    · rintro ⟨i, hgi⟩
      by_cases hi : i = sink
      · subst i
        exact Or.inl (hterminal ▸ hgi)
      · exact Or.inr ⟨perm i, hother i hi ▸ hgi⟩
    · rintro (hgP | ⟨j, hgj⟩)
      · exact ⟨sink, hterminal.symm ▸ hgP⟩
      · have hne : perm.symm j ≠ sink := by
          intro heq
          have hj : j = vacant := by
            have heq' := congrArg perm heq
            simpa only [Equiv.apply_symm_apply, hperm] using heq'
          rw [hj, hmatching.vacant_empty] at hgj
          exact Finset.notMem_empty g hgj
        refine ⟨perm.symm j, ?_⟩
        rw [hother _ hne, Equiv.apply_symm_apply]
        exact hgj

/-- The original anchored matching before its deficit is filled. These are
properties of the actual bundles, not conclusions about its alternating cut.
Outside rows may lose after the anchor if they still cover the core floor. -/
structure AnchoredThresholdMatching {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (coreFloor : Fin n → ℝ) (anchor : Fin n) (rows : Finset (Fin n))
    (vacant : Fin n) (M : Allocation (Fin n) Good) : Prop where
  matching : ThresholdMatching v (priorityThreshold v X coreFloor anchor) rows vacant M
  core_le_old : ∀ i, coreFloor i ≤ value v i (X i)
  outside_core : ∀ i, i ∉ rows → coreFloor i ≤ value v i (M i)
  outside_early : ∀ i, i ∉ rows → i < anchor → value v i (X i) ≤ value v i (M i)
  anchor_outside : anchor ∉ rows
  anchor_gain : value v anchor (X anchor) < value v anchor (M anchor)
  safe_targets : ∀ j, DeletionSafe v coreFloor (M j)

/-- Filling any reachable row with a fresh deletion-safe accepted block
constructs an EFX allocation which improves the original lexicographic
maximum. Consequently every such block is strictly below that row's real
threshold. This proves both the absence of augmentation and adaptive sinks. -/
theorem anchored_cut_fresh_safe_block_strict {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hmax : LexMaximal v X) (coreFloor : Fin n → ℝ)
    (anchor : Fin n) (rows : Finset (Fin n)) (vacant : Fin n)
    (M : Allocation (Fin n) Good)
    (hM : AnchoredThresholdMatching v X coreFloor anchor rows vacant M)
    (i : Fin n)
    (hi : InAlternatingCut v (priorityThreshold v X coreFloor anchor) rows vacant M i)
    (P : Finset Good) (hfresh : ∀ j, Disjoint P (M j))
    (hsafe : DeletionSafe v coreFloor P) :
    value v i P < priorityThreshold v X coreFloor anchor i := by
  by_contra hnot
  obtain ⟨vertices, path⟩ := exists_simple_directed_path
    (ThresholdArrow v (priorityThreshold v X coreFloor anchor) rows M) hi
  obtain ⟨Y, hYd, _hterminal, houtside, _hoffpath, hfloor, htargets, _hinventory⟩ :=
    threshold_path_sink v _ rows vacant M hM.matching i vertices path P hfresh
      (le_of_not_gt hnot)
  have hYcore : ∀ j, coreFloor j ≤ value v j (Y j) := by
    intro j
    by_cases hj : j ∈ rows
    · exact (core_le_priorityThreshold v X coreFloor anchor hM.core_le_old j).trans
        (hfloor j hj)
    · rw [houtside j hj]
      exact hM.outside_core j hj
  have hYe : EFX v Y := by
    apply efx_of_safe_targets v Y coreFloor _ hYcore
    intro j
    rcases htargets j with heq | ⟨k, heq⟩
    · exact heq.symm ▸ hsafe
    · exact heq.symm ▸ hM.safe_targets k
  have hearly : ∀ j, j < anchor → value v j (X j) ≤ value v j (Y j) := by
    intro j hja
    by_cases hj : j ∈ rows
    · simpa only [priorityThreshold, ite_eq_left hja] using hfloor j hj
    · rw [houtside j hj]
      exact hM.outside_early j hj hja
  have hgain : value v anchor (X anchor) < value v anchor (Y anchor) := by
    rw [houtside anchor hM.anchor_outside]
    exact hM.anchor_gain
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses anchor hearly hgain)

/-- No reachable row can accept a genuinely free physical good. -/
theorem anchored_cut_free_good_strict {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hmax : LexMaximal v X) (coreFloor : Fin n → ℝ)
    (hcore_nonneg : ∀ j, 0 ≤ coreFloor j)
    (anchor : Fin n) (rows : Finset (Fin n)) (vacant : Fin n)
    (M : Allocation (Fin n) Good)
    (hM : AnchoredThresholdMatching v X coreFloor anchor rows vacant M)
    (i : Fin n)
    (hi : InAlternatingCut v (priorityThreshold v X coreFloor anchor) rows vacant M i)
    (g : Good) (hg : Free M g) :
    v i g < priorityThreshold v X coreFloor anchor i := by
  have hfree : ∀ j, Disjoint ({g} : Finset Good) (M j) := by
    intro j
    apply Finset.disjoint_left.mpr
    intro z hz hzm
    exact hg j ((Finset.mem_singleton.mp hz) ▸ hzm)
  simpa only [value_singleton] using
    anchored_cut_fresh_safe_block_strict v X hmax coreFloor anchor rows vacant M hM i hi
      {g} hfree (singleton_safe v coreFloor hcore_nonneg g)

/-- Every fresh pair of core-bounded goods is strictly below every reachable
row's original threshold. Equality is excluded by the actual reroute. -/
theorem anchored_cut_free_pair_strict {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hmax : LexMaximal v X) (coreFloor : Fin n → ℝ)
    (hcore_nonneg : ∀ j, 0 ≤ coreFloor j)
    (anchor : Fin n) (rows : Finset (Fin n)) (vacant : Fin n)
    (M : Allocation (Fin n) Good)
    (hM : AnchoredThresholdMatching v X coreFloor anchor rows vacant M)
    (i : Fin n)
    (hi : InAlternatingCut v (priorityThreshold v X coreFloor anchor) rows vacant M i)
    (g h : Good) (hg : Free M g) (hh : Free M h)
    (hgcore : ∀ j, v j g ≤ coreFloor j) (hhcore : ∀ j, v j h ≤ coreFloor j) :
    value v i {g, h} < priorityThreshold v X coreFloor anchor i := by
  apply anchored_cut_fresh_safe_block_strict v X hmax coreFloor anchor rows vacant M hM i hi
  · intro j
    apply Finset.disjoint_left.mpr
    intro z hz hzm
    rcases Finset.mem_insert.mp hz with heq | heq
    · exact hg j (heq ▸ hzm)
    · exact hh j ((Finset.mem_singleton.mp heq) ▸ hzm)
  · exact pair_safe v coreFloor g h hcore_nonneg hgcore hhcore

/-- The cut is a finite set of actual rows, not a set of utility labels. -/
noncomputable def alternatingCut {Agent Good : Type*} [Fintype Agent]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good) : Finset Agent := by
  classical
  exact Finset.univ.filter (InAlternatingCut v floor rows vacant M)

theorem mem_alternatingCut {Agent Good : Type*} [Fintype Agent]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good) (i : Agent) :
    i ∈ alternatingCut v floor rows vacant M ↔ InAlternatingCut v floor rows vacant M i := by
  classical
  simp [alternatingCut]

/-- Restricting to the reachable rows keeps the same genuinely vacant row
and the same physical singleton assignment. -/
theorem ThresholdMatching.restrict_to_cut {Agent Good : Type*} [Fintype Agent]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M : Allocation Agent Good)
    (hM : ThresholdMatching v floor rows vacant M) :
    ThresholdMatching v floor (alternatingCut v floor rows vacant M) vacant M := by
  refine ⟨(mem_alternatingCut v floor rows vacant M vacant).mpr
    (alternating_cut_contains_vacancy v floor rows vacant M), hM.vacant_empty,
    hM.disjoint, ?_, ?_⟩
  · intro i hi hine
    exact hM.singletons i (alternating_cut_mem_rows v floor rows vacant M hM
      ((mem_alternatingCut v floor rows vacant M i).mp hi)) hine
  · intro i hi hine
    exact hM.meets_floor i (alternating_cut_mem_rows v floor rows vacant M hM
      ((mem_alternatingCut v floor rows vacant M i).mp hi)) hine

/-- Changing only the assignment outside the original cut preserves every
original alternating route, now regarded entirely inside that same cut. -/
theorem original_cut_routes_preserved {Agent Good : Type*} [Fintype Agent]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (rows : Finset Agent)
    (vacant : Agent) (M M' : Allocation Agent Good)
    (hsame : ∀ j, j ∈ alternatingCut v floor rows vacant M → M' j = M j)
    {i : Agent} (hi : InAlternatingCut v floor rows vacant M i) :
    InAlternatingCut v floor (alternatingCut v floor rows vacant M) vacant M' i := by
  induction hi with
  | refl => exact Relation.ReflTransGen.refl
  | @tail j k previous edge ih =>
      have hj := (mem_alternatingCut v floor rows vacant M j).mpr previous
      have hk := (mem_alternatingCut v floor rows vacant M k).mpr (previous.tail edge)
      obtain ⟨_, _, g, hgood, hvalue⟩ := edge
      exact ih.tail ⟨hj, hk, g, (hsame k hk).trans hgood, hvalue⟩

/-- Restricting the variable rows to any subset containing the vacancy
retains the same anchored matching. Removed matching rows already meet
their appropriate original-priority floors. -/
theorem AnchoredThresholdMatching.restrict_rows {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (coreFloor : Fin n → ℝ) (anchor : Fin n) (rows smaller : Finset (Fin n))
    (vacant : Fin n) (M : Allocation (Fin n) Good)
    (hM : AnchoredThresholdMatching v X coreFloor anchor rows vacant M)
    (hsub : smaller ⊆ rows) (hroot : vacant ∈ smaller) :
    AnchoredThresholdMatching v X coreFloor anchor smaller vacant M := by
  refine ⟨⟨hroot, hM.matching.vacant_empty, hM.matching.disjoint, ?_, ?_⟩,
    hM.core_le_old, ?_, ?_, ?_, hM.anchor_gain, hM.safe_targets⟩
  · intro i hi hine
    exact hM.matching.singletons i (hsub hi) hine
  · intro i hi hine
    exact hM.matching.meets_floor i (hsub hi) hine
  · intro i hi
    by_cases hiold : i ∈ rows
    · have hine : i ≠ vacant := fun heq => hi (heq.symm ▸ hroot)
      exact (core_le_priorityThreshold v X coreFloor anchor hM.core_le_old i).trans
        (hM.matching.meets_floor i hiold hine)
    · exact hM.outside_core i hiold
  · intro i hi hia
    by_cases hiold : i ∈ rows
    · have hine : i ≠ vacant := fun heq => hi (heq.symm ▸ hroot)
      simpa only [priorityThreshold, ite_eq_left hia] using hM.matching.meets_floor i hiold hine
    · exact hM.outside_early i hiold hia
  · exact fun hi => hM.anchor_outside (hsub hi)

end EFXExcessFour

#print axioms EFXExcessFour.threshold_path_sink
#print axioms EFXExcessFour.anchored_cut_fresh_safe_block_strict
#print axioms EFXExcessFour.original_cut_routes_preserved
