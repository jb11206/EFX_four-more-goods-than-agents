module

public import EFXExcessFour.InitialCut

/-!
# The original alternating cut and old singleton ownership

The strict pool bounds follow from an actual EFX reroute. They exclude the
origin and then every vertex of the old anchor path, one predecessor at a
time. This yields self-matching inside the cut, old target-region inclusion,
and the strict outside-old-good bounds of the manuscript's base cut lemma.
-/

@[expose] public section

namespace EFXExcessFour

def OriginalCutMember {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (q : Fin n)
    (vertices : List (Fin n)) (i : Fin n) : Prop :=
  InAlternatingCut v (priorityThreshold v X (profile.coreMaximum v) q)
    (originalCutRows q profile.c) profile.b
    (originalCutAllocation X profile.b q vertices {p, profile.y}) i

theorem original_cut_pool_bounds {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (i : Fin n) (hi : OriginalCutMember v X p profile q vertices i) :
    (∀ g ∈ ({profile.x, profile.alpha, profile.beta} : Finset Good),
      v i g < priorityThreshold v X (profile.coreMaximum v) q i) ∧
    (∀ g ∈ ({profile.x, profile.alpha, profile.beta} : Finset Good),
      ∀ h ∈ ({profile.x, profile.alpha, profile.beta} : Finset Good),
      value v i {g, h} < priorityThreshold v X (profile.coreMaximum v) q i) := by
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  have hnonneg := positive_nonnegative v hv
  have hsub : ({profile.x, profile.alpha, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> simp [ThreePairProfile.core]
  have hfree : ∀ g ∈ ({profile.x, profile.alpha, profile.beta} : Finset Good),
      Free (originalCutAllocation X profile.b q vertices {p, profile.y}) g := by
    intro g hg
    exact (original_cut_free_iff v X hXd p profile hb q vertices path g).mpr hg
  constructor
  · intro g hg
    exact anchored_cut_free_good_strict v X hmax (profile.coreMaximum v)
      (profile.coreMaximum_nonnegative v hnonneg) q (originalCutRows q profile.c) profile.b
      _ hM i hi g (hfree g hg)
  · intro g hg h hh
    exact anchored_cut_free_pair_strict v X hmax (profile.coreMaximum v)
      (profile.coreMaximum_nonnegative v hnonneg) q (originalCutRows q profile.c) profile.b
      _ hM i hi g h (hfree g hg) (hfree h hh)
      (fun j => profile.individual_le_coreMaximum v j g (hsub hg))
      (fun j => profile.individual_le_coreMaximum v j h (hsub hh))

/-- The intact origin pair would be an accepted adaptive sink. Excluding it
then excludes every later vertex of the anchor path by its true old good. -/
theorem original_cut_path_outside {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y}) :
    ∀ i, i ∈ vertices → ¬ OriginalCutMember v X p profile q vertices i := by
  classical
  let M := originalCutAllocation X profile.b q vertices {p, profile.y}
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  let U := OriginalCutMember v X p profile q vertices
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  have hcore := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hfloor : ∀ i, floor i ≤ value v i (X i) :=
    priorityThreshold_le_old v X (profile.coreMaximum v) q hcore
  have hbnot : profile.b ∉ vertices := by
    intro hmem
    exact profile.ab (source_reachable_eq profile.b hb (path.reaches_mem _ hmem))
  have hcnot : profile.c ∉ vertices := by
    intro hmem
    exact profile.ac (source_reachable_eq profile.c hc (path.reaches_mem _ hmem))
  have haoutside : ¬ U profile.a := by
    intro haU
    have hpair := (original_cut_pool_bounds v hv X hXd hXe hmax p profile hb hc
      q vertices path hactive profile.a haU).2 profile.x (by simp) profile.alpha (by simp)
    rw [← profile.bundle_a] at hpair
    exact (not_lt_of_ge (hfloor profile.a)) hpair
  have hbyindex : ∀ k (hk : k < vertices.length), ¬ U (vertices[k]) := by
    intro k
    induction k with
    | zero =>
        intro hk
        obtain ⟨tail, heq⟩ := path.starts_with
        simpa only [heq, List.getElem_cons_zero] using haoutside
    | succ k ih =>
        intro hk hcurrent
        have hkprev : k < vertices.length := by omega
        let current := vertices[k + 1]'hk
        let previous := vertices[k]'hkprev
        have hcurrentMem : current ∈ vertices := List.getElem_mem hk
        have hpreviousMem : previous ∈ vertices := List.getElem_mem hkprev
        have hcurrentA : current ≠ profile.a := fun heq => haoutside (heq ▸ hcurrent)
        have hcurrentB : current ≠ profile.b := fun heq => hbnot (heq ▸ hcurrentMem)
        have hcurrentC : current ≠ profile.c := fun heq => hcnot (heq ▸ hcurrentMem)
        obtain ⟨g, hXcurrent⟩ := profile.singletons current hcurrentA hcurrentB hcurrentC
        have hsuccessor : vertices.formPerm previous = current :=
          List.formPerm_apply_lt_getElem vertices path.nodup k hk
        have hpreviousQ : previous ≠ q := by
          intro heq
          exact hcurrentA (hsuccessor.symm.trans
            ((congrArg vertices.formPerm heq).trans path.formPerm_finish))
        have hpreviousB : previous ≠ profile.b := fun heq => hbnot (heq ▸ hpreviousMem)
        have hpreviousC : previous ≠ profile.c := fun heq => hcnot (heq ▸ hpreviousMem)
        have hpreviousRow : previous ∈ originalCutRows q profile.c :=
          (mem_originalCutRows q profile.c previous).mpr ⟨hpreviousQ, hpreviousC⟩
        have hMprevious : M previous = {g} := by
          change originalCutAllocation X profile.b q vertices {p, profile.y} previous = {g}
          rw [originalCutAllocation_other X profile.b q vertices _ previous
            hpreviousQ hpreviousB, hsuccessor, hXcurrent]
        have hvalue : floor current ≤ v current g := by
          simpa only [hXcurrent, value_singleton] using hfloor current
        have hpreviousU : U previous := alternating_cut_owner_closed v floor
          (originalCutRows q profile.c) profile.b M hM.matching hcurrent
          hpreviousRow g hMprevious hvalue
        exact ih hkprev hpreviousU
  intro i hi
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hi
  exact heq ▸ hbyindex k hk

/-- Inside the original cut every nonvacant row retains its own original
singleton, rather than a symbolic utility surrogate. -/
theorem original_cut_self_matching {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (i : Fin n) (hi : OriginalCutMember v X p profile q vertices i)
    (hib : i ≠ profile.b) :
    originalCutAllocation X profile.b q vertices {p, profile.y} i = X i := by
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  have hirow := alternating_cut_mem_rows v _ _ _ _ hM.matching hi
  have hiq := ((mem_originalCutRows q profile.c i).mp hirow).1
  have hnot : i ∉ vertices := fun hmem =>
    original_cut_path_outside v hv X hXd hXe hmax p profile hb hc q vertices path hactive i hmem hi
  rw [originalCutAllocation_other X profile.b q vertices _ i hiq hib,
    List.formPerm_apply_of_notMem hnot]

/-- Every old target-source descendant belongs to the original threshold
cut. Old paths avoid the anchor path because the anchor has no b ancestry. -/
theorem target_region_subset_original_cut {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotb : ¬ Relation.ReflTransGen (Envy v X) profile.b q)
    {i : Fin n} (hi : Relation.ReflTransGen (Envy v X) profile.b i) :
    OriginalCutMember v X p profile q vertices i := by
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  have hcore := profile.coreMaximum_le_old v hv hXd hXe hmax
  induction hi with
  | refl => exact Relation.ReflTransGen.refl
  | @tail j k previous edge ih =>
      have hreach := previous.tail edge
      have hka : k ≠ profile.a := fun heq => ha j (heq ▸ edge)
      have hkb : k ≠ profile.b := fun heq => hb j (heq ▸ edge)
      have hkc : k ≠ profile.c := fun heq => hc j (heq ▸ edge)
      have hkq : k ≠ q := fun heq => hnotb (heq ▸ hreach)
      have hknot : k ∉ vertices := by
        intro hmem
        obtain ⟨suffix, hsuffix⟩ := path.suffix k hmem
        exact hnotb (hreach.trans hsuffix.reachable)
      obtain ⟨g, hXk⟩ := profile.singletons k hka hkb hkc
      have hMk : originalCutAllocation X profile.b q vertices {p, profile.y} k = {g} := by
        rw [originalCutAllocation_other X profile.b q vertices _ k hkq hkb,
          List.formPerm_apply_of_notMem hknot, hXk]
      have hvalue : priorityThreshold v X (profile.coreMaximum v) q j ≤ v j g := by
        have hedge : value v j (X j) < v j g := by
          simpa only [Envy, hXk, value_singleton] using edge
        exact (priorityThreshold_le_old v X _ q hcore j).trans hedge.le
      exact alternating_cut_owner_closed v _ _ _ _ hM.matching ih
        ((mem_originalCutRows q profile.c k).mpr ⟨hkq, hkc⟩) g hMk hvalue

/-- An old singleton outside the cut has its original matching owner outside
the cut as well, including when the singleton lies on the shifted path. -/
theorem outside_old_good_original_owner {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (t : Fin n) (hta : t ≠ profile.a) (htb : t ≠ profile.b) (htc : t ≠ profile.c)
    (htoutside : ¬ OriginalCutMember v X p profile q vertices t) :
    let owner := vertices.formPerm.symm t
    owner ∈ originalCutRows q profile.c ∧
      ¬ OriginalCutMember v X p profile q vertices owner ∧
      originalCutAllocation X profile.b q vertices {p, profile.y} owner = X t := by
  classical
  let perm := vertices.formPerm
  obtain ⟨hrow, _hnotb, hphysical⟩ := original_cut_old_good_owner v X p profile hb hc
    q vertices path t hta htb htc
  refine ⟨hrow, ?_, hphysical⟩
  by_cases htpath : t ∈ vertices
  · have hownerpath : perm.symm t ∈ vertices := by
      by_contra hnot
      have hfix : perm (perm.symm t) = perm.symm t := List.formPerm_apply_of_notMem hnot
      have heq : t = perm.symm t := (perm.apply_symm_apply t).symm.trans hfix
      exact hnot (heq ▸ htpath)
    exact original_cut_path_outside v hv X hXd hXe hmax p profile hb hc
      q vertices path hactive _ hownerpath
  · have howner : perm.symm t = t := by
      apply perm.injective
      rw [Equiv.apply_symm_apply]
      exact (List.formPerm_apply_of_notMem htpath).symm
    exact howner.symm ▸ htoutside

/-- Every cut row values an outside old singleton strictly below its
threshold, using its actual original matching owner. -/
theorem outside_old_good_cut_bound {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (t : Fin n) (hta : t ≠ profile.a) (htb : t ≠ profile.b) (htc : t ≠ profile.c)
    (htoutside : ¬ OriginalCutMember v X p profile q vertices t)
    (g : Good) (hXt : X t = {g}) (i : Fin n)
    (hi : OriginalCutMember v X p profile q vertices i) :
    v i g < priorityThreshold v X (profile.coreMaximum v) q i := by
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  obtain ⟨hrow, houtside, hphysical⟩ := outside_old_good_original_owner
    v hv X hXd hXe hmax p profile hb hc q vertices path hactive t hta htb htc htoutside
  exact outside_matching_good_strict v _ _ _ _ hM.matching hi hrow houtside g
    (hphysical.trans hXt)

/-- No old strict-envy edge exits the cut toward a nonsource outside it. -/
theorem original_cut_old_successor_closed {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (i : Fin n) (hi : OriginalCutMember v X p profile q vertices i)
    (t : Fin n) (hta : t ≠ profile.a) (htb : t ≠ profile.b) (htc : t ≠ profile.c)
    (hedge : Envy v X i t) : OriginalCutMember v X p profile q vertices t := by
  by_contra htoutside
  obtain ⟨g, hXt⟩ := profile.singletons t hta htb htc
  have hbound := outside_old_good_cut_bound v hv X hXd hXe hmax p profile hb hc
    q vertices path hactive t hta htb htc htoutside g hXt i hi
  have henvy : value v i (X i) < v i g := by
    simpa only [Envy, hXt, value_singleton] using hedge
  have hfloor := priorityThreshold_le_old v X (profile.coreMaximum v) q
    (profile.coreMaximum_le_old v hv hXd hXe hmax) i
  exact (not_lt_of_ge hfloor) (henvy.trans hbound)

/-- Every old nonsource ancestor of an outside endpoint stays outside the
same original cut. All comparisons and ownership remain those of X. -/
theorem original_cut_ancestor_outside {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (start finish : Fin n) (hpath : Relation.ReflTransGen (Envy v X) start finish)
    (houtside : ¬ OriginalCutMember v X p profile q vertices finish) :
    ¬ OriginalCutMember v X p profile q vertices start := by
  intro hstart
  apply houtside
  clear houtside
  induction hpath with
  | refl => exact hstart
  | @tail j k previous edge ih =>
      have hka : k ≠ profile.a := fun heq => ha j (heq ▸ edge)
      have hkb : k ≠ profile.b := fun heq => hb j (heq ▸ edge)
      have hkc : k ≠ profile.c := fun heq => hc j (heq ▸ edge)
      exact original_cut_old_successor_closed v hv X hXd hXe hmax p profile hb hc
        q vertices path hactive j ih k hka hkb hkc edge

end EFXExcessFour

#print axioms EFXExcessFour.original_cut_pool_bounds
#print axioms EFXExcessFour.original_cut_path_outside
#print axioms EFXExcessFour.target_region_subset_original_cut
#print axioms EFXExcessFour.outside_old_good_cut_bound
#print axioms EFXExcessFour.original_cut_ancestor_outside
