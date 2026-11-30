module

public import EFXExcessFour.BaseAlternatingCut
public import EFXExcessFour.VacantMenus

/-!
# Disjoint guard paths and adaptive pair packing

A second old path outside the original cut is combined with the anchor
path. Both core endpoints and the true vacant row are assigned explicitly.
The unchanged original cut then supplies the actual alternating reroute.
-/

@[expose] public section

namespace EFXExcessFour

/-- Build a two-path menu while keeping the original cut and its original
singleton ownership. The endpoint's exclusion propagates to every ancestor
on the second path by the proved old-edge closure. -/
theorem original_cut_two_path_menu
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q j : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c j right)
    (hdisjoint : ∀ i, i ∈ left → i ∈ right → False)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hjoutside : ¬ OriginalCutMember v X p profile q left j)
    (P : Finset Good) (hPcore : P ⊆ profile.core)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hPsafe : DeletionSafe v (profile.coreMaximum v) P)
    (hPfloor : priorityThreshold v X (profile.coreMaximum v) q j ≤ value v j P) :
    let floor := priorityThreshold v X (profile.coreMaximum v) q
    let rows := originalCutRows q profile.c
    let M := originalCutAllocation X profile.b q left {p, profile.y}
    let U := alternatingCut v floor rows profile.b M
    ∃ N : Allocation (Fin n) Good,
      AnchoredThresholdMatching v X (profile.coreMaximum v) q U profile.b N ∧
      (∀ i, i ∈ U → N i = M i) ∧
      (∀ i, i ∈ U → InAlternatingCut v floor U profile.b N i) ∧
      (∀ g, g ∈ profile.core → g ∉ ({p, profile.y} : Finset Good) → g ∉ P → Free N g) ∧
      (∀ t, t ≠ profile.a → t ≠ profile.b → t ≠ profile.c → ∃ i, N i = X t) := by
  classical
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  let rows := originalCutRows q profile.c
  let M := originalCutAllocation X profile.b q left {p, profile.y}
  let U := alternatingCut v floor rows profile.b M
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q left pa hactive
  have hU : ∀ i, i ∈ U ↔ OriginalCutMember v X p profile q left i :=
    mem_alternatingCut v floor rows profile.b M
  have hroot : profile.b ∈ U :=
    (hU profile.b).mpr (alternating_cut_contains_vacancy v floor rows profile.b M)
  have hleftOut : ∀ i, i ∈ left → i ∉ U := by
    intro i hi hcut
    exact original_cut_path_outside v hv X hXd hXe hmax p profile hb hc q left pa hactive
      i hi ((hU i).mp hcut)
  have hrightOut : ∀ i, i ∈ right → i ∉ U := by
    intro i hi hcut
    obtain ⟨suffix, hsuffix⟩ := pc.suffix i hi
    exact original_cut_ancestor_outside v hv X hXd hXe hmax p profile ha hb hc
      q left pa hactive i j hsuffix.reachable hjoutside ((hU i).mp hcut)
  have hbLeft : profile.b ∉ left := by
    intro hmem
    exact profile.ab (source_reachable_eq profile.b hb (pa.reaches_mem _ hmem))
  have hbRight : profile.b ∉ right := by
    intro hmem
    exact profile.bc.symm (source_reachable_eq profile.b hb (pc.reaches_mem _ hmem))
  obtain ⟨perm, hpermq, hpermj, hedgeL, hedgeR, hfix⟩ :=
    disjoint_path_permutation pa pc hdisjoint
  have hpermb : perm profile.b = profile.b := hfix profile.b hbLeft hbRight
  have hQcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hQsafe := profile.pair_safe_at_coreMaximum v (positive_nonnegative v hv) p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  obtain ⟨N, hNd, hNq, hNb, hNj, hother, hsafe, hfree, hretained⟩ :=
    physical_vacancy_menu v (positive_nonnegative v hv) X hXd p profile perm
      q profile.b j hpermq hpermb hpermj {p, profile.y} P hQP hQcore hPcore hQsafe hPsafe
  have hweak : ∀ i, i ≠ q → i ≠ profile.b → i ≠ j → value v i (X i) ≤ value v i (N i) := by
    intro i hiq hib hij
    rw [hother i hiq hib hij]
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hiq).le
    by_cases hiR : i ∈ right
    · exact (hedgeR i hiR hij).le
    · rw [hfix i hiL hiR]
  have hsame : ∀ i, i ∈ U → N i = M i := by
    intro i hi
    by_cases hib : i = profile.b
    · subst i
      exact hNb.trans hM.matching.vacant_empty.symm
    · have hiL : i ∉ left := fun hmem => hleftOut i hmem hi
      have hiR : i ∉ right := fun hmem => hrightOut i hmem hi
      have hiq : i ≠ q := fun heq => hiL (heq.symm ▸ pa.finish_mem)
      have hij : i ≠ j := fun heq => hiR (heq.symm ▸ pc.finish_mem)
      have hold := original_cut_self_matching v hv X hXd hXe hmax p profile hb hc
        q left pa hactive i ((hU i).mp hi) hib
      calc
        N i = X (perm i) := hother i hiq hib hij
        _ = X i := congrArg X (hfix i hiL hiR)
        _ = M i := hold.symm
  have hmatch := ThresholdMatching.restrict_to_cut v floor rows profile.b M hM.matching
  have hcore := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hanchored : AnchoredThresholdMatching v X (profile.coreMaximum v) q U profile.b N := by
    refine ⟨⟨hroot, hNb, hNd, ?_, ?_⟩, hcore, ?_, ?_,
      hleftOut q pa.finish_mem, ?_, hsafe⟩
    · intro i hi hib
      obtain ⟨g, hg⟩ := hmatch.singletons i hi hib
      exact ⟨g, (hsame i hi).trans hg⟩
    · intro i hi hib
      rw [hsame i hi]
      exact hmatch.meets_floor i hi hib
    · intro i hi
      by_cases hiq : i = q
      · subst i
        rw [hNq]
        exact (hcore q).trans hactive.le
      by_cases hib : i = profile.b
      · exact (hi (hib.symm ▸ hroot)).elim
      by_cases hij : i = j
      · subst i
        rw [hNj]
        exact (core_le_priorityThreshold v X _ q hcore j).trans hPfloor
      · exact (hcore i).trans (hweak i hiq hib hij)
    · intro i hi hiqbefore
      by_cases hiq : i = q
      · subst i
        rw [hNq]
        exact hactive.le
      by_cases hib : i = profile.b
      · exact (hi (hib.symm ▸ hroot)).elim
      by_cases hij : i = j
      · subst i
        rw [hNj]
        simpa only [priorityThreshold, ite_eq_left hiqbefore] using hPfloor
      · exact hweak i hiq hib hij
    · exact hNq.symm ▸ hactive
  refine ⟨N, hanchored, hsame, ?_, hfree, ?_⟩
  · intro i hi
    exact original_cut_routes_preserved v floor rows profile.b M N hsame ((hU i).mp hi)
  · intro t hta htb htc
    exact ⟨perm.symm t, hretained t hta htb htc⟩

/-- A genuine old guard of the initial complementary pair lies outside the
cut; its arbitrary replacement block and a disjoint accepted cut block
therefore admit the actual two-path-plus-alternating construction. -/
theorem disjoint_guard_cut_packing
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q j : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c j right)
    (hdisjoint : ∀ i, i ∈ left → i ∈ right → False)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hPsafe : DeletionSafe v (profile.coreMaximum v) P)
    (hHsafe : DeletionSafe v (profile.coreMaximum v) H)
    (hPfloor : priorityThreshold v X (profile.coreMaximum v) q j ≤ value v j P)
    (i : Fin n) (hi : OriginalCutMember v X p profile q left i) :
    value v i H < priorityThreshold v X (profile.coreMaximum v) q i := by
  classical
  have hcore := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hjoutside : ¬ OriginalCutMember v X p profile q left j := by
    intro hj
    have hbound := (original_cut_pool_bounds v hv X hXd hXe hmax p profile hb hc
      q left pa hactive j hj).2 profile.x (by simp) profile.beta (by simp)
    have hfloor := priorityThreshold_le_old v X _ q hcore j
    exact (not_lt_of_ge hfloor) (hguard.trans hbound)
  obtain ⟨N, hN, _hsame, hroute, hfree, _hretained⟩ :=
    original_cut_two_path_menu v hv X hXd hXe hmax p profile ha hb hc q j left right
      pa pc hdisjoint hactive hjoutside P hPcore hQP hPsafe hPfloor
  have hiU := (mem_alternatingCut v (priorityThreshold v X (profile.coreMaximum v) q)
    (originalCutRows q profile.c) profile.b
    (originalCutAllocation X profile.b q left {p, profile.y}) i).mpr hi
  apply anchored_cut_fresh_safe_block_strict v X hmax (profile.coreMaximum v) q
    _ profile.b N hN i (hroute i hiU) H _ hHsafe
  intro k
  apply Finset.disjoint_left.mpr
  intro g hgH hgN
  have hgQ : g ∉ ({p, profile.y} : Finset Good) :=
    fun hg => Finset.disjoint_left.mp hQH hg hgH
  have hgP : g ∉ P := fun hg => Finset.disjoint_left.mp hPH hg hgH
  exact hfree g (hHcore hgH) hgQ hgP k hgN

end EFXExcessFour

#print axioms EFXExcessFour.original_cut_two_path_menu
#print axioms EFXExcessFour.disjoint_guard_cut_packing
