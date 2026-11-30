module

public import EFXExcessFour.AlternatingCuts
public import EFXExcessFour.OpposingPaths

/-!+# The original physical matching for an anchored three-pair profile

The matching is built from the specified old source-to-anchor path. It moves
the old bundles by that path's permutation, removes the target source's old
pair, and installs the active pair at the anchor. Thus the single vacancy,
actual singleton ownership, and utility thresholds are constructed directly.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

/-- The actual maximum of the seven named physical core individuals. -/
def coreMaximum (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (i : Fin n) : ℝ :=
  max (v i p) (max (v i profile.x) (max (v i profile.alpha)
    (max (v i profile.y) (max (v i profile.beta) (max (v i profile.d) (v i profile.e))))))

theorem coreMaximum_le_iff (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (i : Fin n) (bound : ℝ) :
    profile.coreMaximum v i ≤ bound ↔ ∀ g ∈ profile.core, v i g ≤ bound := by
  simp [coreMaximum, core, max_le_iff]

theorem individual_le_coreMaximum (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (i : Fin n) (g : Good) (hg : g ∈ profile.core) :
    v i g ≤ profile.coreMaximum v i :=
  ((profile.coreMaximum_le_iff v i _).mp le_rfl) g hg

theorem coreMaximum_nonnegative (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Nonnegative v) (i : Fin n) :
    0 ≤ profile.coreMaximum v i :=
  (hv i p).trans (profile.individual_le_coreMaximum v i p (by simp [core]))

theorem coreMaximum_le_old (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (i : Fin n) : profile.coreMaximum v i ≤ value v i (X i) := by
  exact (profile.coreMaximum_le_iff v i _).mpr
    (profile.core_individual_bound v hv hXd hXe hmax i)

theorem pair_safe_at_coreMaximum (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (g h : Good) (hg : g ∈ profile.core) (hh : h ∈ profile.core) :
    DeletionSafe v (profile.coreMaximum v) {g, h} :=
  pair_safe v _ g h (profile.coreMaximum_nonnegative v hv)
    (fun i => profile.individual_le_coreMaximum v i g hg)
    (fun i => profile.individual_le_coreMaximum v i h hh)

end ThreePairProfile

def originalCutRows {n : ℕ} (anchor fixed : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ≠ anchor ∧ i ≠ fixed)

theorem mem_originalCutRows {n : ℕ} (anchor fixed i : Fin n) :
    i ∈ originalCutRows anchor fixed ↔ i ≠ anchor ∧ i ≠ fixed := by
  simp [originalCutRows]

/-- The target-source vacancy is created before installing the active pair,
so its physical target good is never allocated twice. -/
def originalCutAllocation {n : ℕ} {Good : Type*}
    (X : Allocation (Fin n) Good) (vacant anchor : Fin n)
    (vertices : List (Fin n)) (Q : Finset Good) : Allocation (Fin n) Good :=
  Function.update (Function.update (fun i => X (vertices.formPerm i)) vacant ∅) anchor Q

theorem originalCutAllocation_anchor {n : ℕ} {Good : Type*}
    (X : Allocation (Fin n) Good) (vacant anchor : Fin n)
    (vertices : List (Fin n)) (Q : Finset Good) :
    originalCutAllocation X vacant anchor vertices Q anchor = Q := by
  simp [originalCutAllocation]

theorem originalCutAllocation_vacancy {n : ℕ} {Good : Type*}
    (X : Allocation (Fin n) Good) (vacant anchor : Fin n)
    (vertices : List (Fin n)) (Q : Finset Good) (hne : vacant ≠ anchor) :
    originalCutAllocation X vacant anchor vertices Q vacant = ∅ := by
  simp [originalCutAllocation, hne]

theorem originalCutAllocation_other {n : ℕ} {Good : Type*}
    (X : Allocation (Fin n) Good) (vacant anchor : Fin n)
    (vertices : List (Fin n)) (Q : Finset Good)
    (i : Fin n) (hia : i ≠ anchor) (hiv : i ≠ vacant) :
    originalCutAllocation X vacant anchor vertices Q i = X (vertices.formPerm i) := by
  simp [originalCutAllocation, hia, hiv]

/-- Construct the anchored threshold matching from the actual old path.
No assertion about its alternating reachable set is a premise. -/
theorem original_cut_matching {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b)
    (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y}) :
    AnchoredThresholdMatching v X (profile.coreMaximum v) q
      (originalCutRows q profile.c) profile.b
      (originalCutAllocation X profile.b q vertices {p, profile.y}) := by
  classical
  let perm := vertices.formPerm
  let M := originalCutAllocation X profile.b q vertices {p, profile.y}
  let floor := priorityThreshold v X (profile.coreMaximum v) q
  have hnonneg := positive_nonnegative v hv
  have hcore := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hbnot : profile.b ∉ vertices := by
    intro hmem
    exact profile.ab (source_reachable_eq profile.b hb (path.reaches_mem _ hmem))
  have hcnot : profile.c ∉ vertices := by
    intro hmem
    exact profile.ac (source_reachable_eq profile.c hc (path.reaches_mem _ hmem))
  have hqb : q ≠ profile.b := fun heq => hbnot (heq ▸ path.finish_mem)
  have hqc : q ≠ profile.c := fun heq => hcnot (heq ▸ path.finish_mem)
  have hpermq : perm q = profile.a := path.formPerm_finish
  have hpermb : perm profile.b = profile.b := List.formPerm_apply_of_notMem hbnot
  have hpermc : perm profile.c = profile.c := List.formPerm_apply_of_notMem hcnot
  have hMq : M q = {p, profile.y} := originalCutAllocation_anchor X profile.b q vertices _
  have hMb : M profile.b = ∅ := originalCutAllocation_vacancy X profile.b q vertices _ hqb.symm
  have hmother : ∀ i, i ≠ q → i ≠ profile.b → M i = X (perm i) :=
    fun i hiq hib => originalCutAllocation_other X profile.b q vertices _ i hiq hib
  have hMc : M profile.c = X profile.c := by
    rw [hmother profile.c hqc.symm profile.bc.symm, hpermc]
  have hMd : DisjointBundles M := by
    have hremoved : DisjointBundles (Function.update (fun i => X (perm i)) profile.b ∅) := by
      apply disjoint_update _ (permute_disjoint X hXd perm) profile.b ∅
      intro i _hi
      exact Finset.disjoint_empty_left _
    apply disjoint_update _ hremoved q {p, profile.y}
    intro i hiq
    by_cases hib : i = profile.b
    · subst i
      simp
    · rw [Function.update_of_ne hib]
      apply Finset.disjoint_left.mpr
      intro g hg hgi
      rcases Finset.mem_insert.mp hg with hgp | hgy
      · exact profile.free (perm i) (hgp ▸ hgi)
      · have hgy' : g = profile.y := Finset.mem_singleton.mp hgy
        have hne : perm i ≠ profile.b := by
          intro heq
          exact hib (perm.injective (heq.trans hpermb.symm))
        exact Finset.disjoint_left.mp (hXd hne) (hgy' ▸ hgi)
          (by simp [profile.bundle_b])
  have hsingle : ∀ i, i ∈ originalCutRows q profile.c → i ≠ profile.b →
      ∃ g, M i = {g} := by
    intro i hi hib
    obtain ⟨hiq, hic⟩ := (mem_originalCutRows q profile.c i).mp hi
    have hpa : perm i ≠ profile.a := by
      intro heq
      exact hiq (perm.injective (heq.trans hpermq.symm))
    have hpb : perm i ≠ profile.b := by
      intro heq
      exact hib (perm.injective (heq.trans hpermb.symm))
    have hpc : perm i ≠ profile.c := by
      intro heq
      exact hic (perm.injective (heq.trans hpermc.symm))
    obtain ⟨g, hg⟩ := profile.singletons (perm i) hpa hpb hpc
    exact ⟨g, (hmother i hiq hib).trans hg⟩
  have hmatching : ThresholdMatching v floor (originalCutRows q profile.c) profile.b M := by
    refine ⟨(mem_originalCutRows q profile.c profile.b).mpr ⟨hqb.symm, profile.bc⟩,
      hMb, hMd, hsingle, ?_⟩
    intro i hi hib
    obtain ⟨hiq, _hic⟩ := (mem_originalCutRows q profile.c i).mp hi
    have hfloor : floor i ≤ value v i (X i) :=
      priorityThreshold_le_old v X (profile.coreMaximum v) q hcore i
    rw [hmother i hiq hib]
    by_cases himem : i ∈ vertices
    · exact hfloor.trans (path.edge_to_successor i himem hiq).le
    · simpa only [perm, List.formPerm_apply_of_notMem himem] using hfloor
  change AnchoredThresholdMatching v X (profile.coreMaximum v) q
    (originalCutRows q profile.c) profile.b M
  refine ⟨hmatching, hcore, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i = q ∨ i = profile.c := by
      by_contra hne
      push Not at hne
      exact hi ((mem_originalCutRows q profile.c i).mpr hne)
    rcases hi' with rfl | rfl
    · rw [hMq]
      exact (hcore _).trans hactive.le
    · rw [hMc]
      exact hcore profile.c
  · intro i hi hiq
    have hic : i = profile.c := by
      by_contra hne
      exact hi ((mem_originalCutRows q profile.c i).mpr ⟨ne_of_lt hiq, hne⟩)
    subst i
    rw [hMc]
  · simp [originalCutRows]
  · simpa only [hMq] using hactive
  · intro i
    by_cases hiq : i = q
    · subst i
      rw [hMq]
      exact profile.pair_safe_at_coreMaximum v hnonneg p profile.y
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · by_cases hib : i = profile.b
      · subst i
        rw [hMb]
        intro j g hg
        exact (Finset.notMem_empty g hg).elim
      · by_cases hic : i = profile.c
        · subst i
          rw [hMc, profile.bundle_c]
          exact profile.pair_safe_at_coreMaximum v hnonneg profile.d profile.e
            (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
        · obtain ⟨g, hg⟩ := hsingle i
            ((mem_originalCutRows q profile.c i).mpr ⟨hiq, hic⟩) hib
          rw [hg]
          exact singleton_safe v _ (profile.coreMaximum_nonnegative v hnonneg) g

/-- The entire free pool of the constructed matching consists of the two
released origin goods and the unused target good. -/
theorem original_cut_free_iff {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices) (g : Good) :
    Free (originalCutAllocation X profile.b q vertices {p, profile.y}) g ↔
      g ∈ ({profile.x, profile.alpha, profile.beta} : Finset Good) := by
  classical
  let perm := vertices.formPerm
  let M := originalCutAllocation X profile.b q vertices {p, profile.y}
  have hbnot : profile.b ∉ vertices := by
    intro hmem
    exact profile.ab (source_reachable_eq profile.b hb (path.reaches_mem _ hmem))
  have hqb : q ≠ profile.b := fun heq => hbnot (heq ▸ path.finish_mem)
  have hpermq : perm q = profile.a := path.formPerm_finish
  have hpermb : perm profile.b = profile.b := List.formPerm_apply_of_notMem hbnot
  have hMq : M q = {p, profile.y} := originalCutAllocation_anchor X profile.b q vertices _
  have hMb : M profile.b = ∅ := originalCutAllocation_vacancy X profile.b q vertices _ hqb.symm
  have hmother : ∀ i, i ≠ q → i ≠ profile.b → M i = X (perm i) :=
    fun i hiq hib => originalCutAllocation_other X profile.b q vertices _ i hiq hib
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbetaB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  change Free M g ↔ g ∈ ({profile.x, profile.alpha, profile.beta} : Finset Good)
  constructor
  · intro hg
    by_cases hga : g ∈ X profile.a
    · have hga' : g = profile.x ∨ g = profile.alpha := by
        simpa [profile.bundle_a] using hga
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hga' with hx | halpha
      · exact Or.inl hx
      · exact Or.inr (Or.inl halpha)
    · by_cases hgb : g ∈ X profile.b
      · have hgb' : g = profile.y ∨ g = profile.beta := by
          simpa [profile.bundle_b] using hgb
        rcases hgb' with heq | heq
        · exact (hg q (by rw [hMq]; simp [heq])).elim
        · simp [heq]
      · have hfree : Free X g := by
          intro j hgj
          by_cases hja : j = profile.a
          · exact hga (hja ▸ hgj)
          by_cases hjb : j = profile.b
          · exact hgb (hjb ▸ hgj)
          have hiq : perm.symm j ≠ q := by
            intro heq
            have hval := congrArg perm heq
            exact hja (by simpa only [Equiv.apply_symm_apply, hpermq] using hval)
          have hib : perm.symm j ≠ profile.b := by
            intro heq
            have hval := congrArg perm heq
            exact hjb (by simpa only [Equiv.apply_symm_apply, hpermb] using hval)
          apply hg (perm.symm j)
          rw [hmother _ hiq hib, Equiv.apply_symm_apply]
          exact hgj
        have heq := (profile.free_iff g).mp hfree
        exact (hg q (by rw [hMq]; simp [heq])).elim
  · intro hg
    have hcases : g ∈ X profile.a ∨ g = profile.beta := by
      simpa [profile.bundle_a, or_assoc] using hg
    intro i hgi
    by_cases hiq : i = q
    · subst i
      rw [hMq] at hgi
      rcases Finset.mem_insert.mp hgi with hgp | hgy
      · rcases hcases with hga | hgb
        · exact profile.free profile.a (hgp ▸ hga)
        · have hgbmem : g ∈ X profile.b := hgb.symm ▸ hbetaB
          exact profile.free profile.b (hgp ▸ hgbmem)
      · have hgy' : g = profile.y := Finset.mem_singleton.mp hgy
        rcases hcases with hga | hgb
        · exact Finset.disjoint_left.mp (hXd profile.ab) (hgy' ▸ hga) hyB
        · exact profile.pair_b_ne (hgy'.symm.trans hgb)
    · by_cases hib : i = profile.b
      · subst i
        rw [hMb] at hgi
        exact Finset.notMem_empty g hgi
      · rw [hmother i hiq hib] at hgi
        rcases hcases with hga | hgb
        · have hne : perm i ≠ profile.a :=
            fun heq => hiq (perm.injective (heq.trans hpermq.symm))
          exact Finset.disjoint_left.mp (hXd hne) hgi hga
        · have hne : perm i ≠ profile.b :=
            fun heq => hib (perm.injective (heq.trans hpermb.symm))
          exact Finset.disjoint_left.mp (hXd hne) hgi (hgb.symm ▸ hbetaB)

/-- Each old nonsource bundle has the exact matching owner given by the
inverse old-path permutation. In particular its physical good is retained. -/
theorem original_cut_old_good_owner {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (t : Fin n) (hta : t ≠ profile.a) (htb : t ≠ profile.b) (htc : t ≠ profile.c) :
    let owner := vertices.formPerm.symm t
    owner ∈ originalCutRows q profile.c ∧ owner ≠ profile.b ∧
      originalCutAllocation X profile.b q vertices {p, profile.y} owner = X t := by
  classical
  let perm := vertices.formPerm
  have hbnot : profile.b ∉ vertices := by
    intro hmem
    exact profile.ab (source_reachable_eq profile.b hb (path.reaches_mem _ hmem))
  have hcnot : profile.c ∉ vertices := by
    intro hmem
    exact profile.ac (source_reachable_eq profile.c hc (path.reaches_mem _ hmem))
  have hpq : perm q = profile.a := path.formPerm_finish
  have hpb : perm profile.b = profile.b := List.formPerm_apply_of_notMem hbnot
  have hpc : perm profile.c = profile.c := List.formPerm_apply_of_notMem hcnot
  have hoq : perm.symm t ≠ q := by
    intro heq
    have hval := congrArg perm heq
    exact hta (by simpa only [Equiv.apply_symm_apply, hpq] using hval)
  have hob : perm.symm t ≠ profile.b := by
    intro heq
    have hval := congrArg perm heq
    exact htb (by simpa only [Equiv.apply_symm_apply, hpb] using hval)
  have hoc : perm.symm t ≠ profile.c := by
    intro heq
    have hval := congrArg perm heq
    exact htc (by simpa only [Equiv.apply_symm_apply, hpc] using hval)
  refine ⟨(mem_originalCutRows q profile.c _).mpr ⟨hoq, hoc⟩, hob, ?_⟩
  rw [originalCutAllocation_other X profile.b q vertices _ _ hoq hob]
  exact congrArg X (perm.apply_symm_apply t)

end EFXExcessFour

#print axioms EFXExcessFour.original_cut_matching
#print axioms EFXExcessFour.original_cut_free_iff
#print axioms EFXExcessFour.original_cut_old_good_owner
