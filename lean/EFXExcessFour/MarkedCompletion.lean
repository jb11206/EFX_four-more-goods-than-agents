module

public import EFXExcessFour.DeadSpokes
public import EFXExcessFour.MarkedMenus

/-!
# Closing the marked-edge configurations

The common-head and sole-mark cases instantiate complete physical fork
and asymmetric menus from their actual graph witnesses.
-/

@[expose] public section

namespace EFXExcessFour

theorem ThreePairProfile.forkTriple_eq_insert
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.forkTriple = insert profile.beta (X profile.a) := by
  ext g
  simp only [ThreePairProfile.forkTriple, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert]
  exact or_comm

/-- An old unenvied pair and its two tolerated cross deletions make the
physical enlarged triple deletion-safe. -/
theorem source_cross_triple_safe
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hxBeta : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i))
    (hAlphaBeta : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i)) :
    DeletionSafe v (fun i => value v i (X i)) (insert profile.beta (X profile.a)) := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hab := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  rw [profile.bundle_a]
  apply triple_safe v (fun i => value v i (X i)) profile.beta profile.x profile.alpha
    hxb.symm hab.symm profile.pair_a_ne
  · intro i
    simpa only [Finset.pair_comm profile.beta profile.x] using hxBeta i
  · intro i
    simpa only [Finset.pair_comm profile.beta profile.alpha] using hAlphaBeta i
  · intro i
    simpa only [← profile.bundle_a] using le_of_not_gt (ha i)

/-- Common-head marks with named opposing active goods supply either a
complete ordinary fork or the complete asymmetric menu. -/
theorem common_head_named_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (haMark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hbMark : MarkedSourceEdge v X p profile profile.b profile.c)
    (xi zeta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hzeta : Relation.ReflTransGen (Envy v X) profile.a zeta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hzetaGain : value v zeta (X zeta) < value v zeta {p, profile.y}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have haSource := hSources profile.a (by simp)
  have hbSource := hSources profile.b (by simp)
  have hcSource := hSources profile.c (by simp)
  have hcDead := markedSourceEdge_same_head_dead v hv X hXd hXe hmax p profile hSources
    profile.a profile.b profile.c (by simp) (by simp) (by simp) profile.ab haMark hbMark
  obtain ⟨hAlpha, hBeta⟩ := common_head_cross_bounds v hv X hXd hXe hmax p profile hSources
    haMark hbMark xi zeta hxi hzeta hxiGain hzetaGain
  have hnotAxi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨xi, profile.x, hpath, by simp [profile.bundle_a], hxiGain⟩
  have hnotBzeta : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b (by simp)
      ⟨zeta, profile.y, hpath, by simp [profile.bundle_b], hzetaGain⟩
  have hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi := by
    intro hpath
    exact hcDead xi hpath ⟨profile.x, by simp [ThreePairProfile.allocatedCore], hxiGain⟩
  have hnotCzeta : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta := by
    intro hpath
    exact hcDead zeta hpath ⟨profile.y, by simp [ThreePairProfile.allocatedCore], hzetaGain⟩
  have hxiB : xi ≠ profile.b := preferred_pool_pair_not_b v hv X hXd hXe hmax p profile xi hxiGain
    (hBeta xi (Or.inl hxi) profile.x (by simp [profile.bundle_a]))
  have hzetaA : zeta ≠ profile.a := preferred_pool_pair_not_b v hv X hXd hXe hmax p
    profile.swapAB zeta hzetaGain (hAlpha zeta (Or.inl hzeta) profile.y (by simp [profile.bundle_b]))
  have hxiA : xi ≠ profile.a := by
    intro heq
    subst xi
    exact hnotAxi Relation.ReflTransGen.refl
  have hxiC : xi ≠ profile.c := by
    intro heq
    subst xi
    exact hnotCxi Relation.ReflTransGen.refl
  have hzetaB : zeta ≠ profile.b := by
    intro heq
    subst zeta
    exact hnotBzeta Relation.ReflTransGen.refl
  have hzetaC : zeta ≠ profile.c := by
    intro heq
    subst zeta
    exact hnotCzeta Relation.ReflTransGen.refl
  have hxiSingleton := profile.singletons xi hxiA hxiB hxiC
  have hzetaSingleton := profile.singletons zeta hzetaA hzetaB hzetaC
  have hAlphaBeta := cross_bounds_alpha_beta v hv X hXd hXe hmax p profile hAlpha
    (fun i hi => hBeta i (Or.inl hi))
  rcases cross_bounds_force_unpreferred_cross v hv X hXd hXe hmax p profile hcSource
    hAlpha hBeta with hFirst | hSecond
  · have hsafe : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple := by
      rw [profile.forkTriple_eq_insert]
      exact source_cross_triple_safe v X hXd p profile haSource hFirst hAlphaBeta
    let cfg : ForkConfiguration v X p profile := {
      xi := xi, zeta := zeta, source_a := haSource, source_b := hbSource,
      xi_singleton := hxiSingleton, zeta_singleton := hzetaSingleton,
      reach_b_xi := hxi, reach_a_zeta := hzeta,
      not_a_xi := hnotAxi, not_c_xi := hnotCxi,
      not_b_zeta := hnotBzeta, not_c_zeta := hnotCzeta,
      gain_q := hxiGain, gain_p := hzetaGain, safe_triple := hsafe,
      cross_observer := by
        rintro ⟨i, hi⟩
        have hex := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile hAlpha i
          profile.y (by simp [profile.bundle_b]) hi
        exact ⟨i, hex.1, hex.2.1, hi⟩ }
    exact fork_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg
  · have hSecond' : ∀ i, value v i {profile.y, profile.alpha} ≤ value v i (X i) := by
      intro i
      simpa only [Finset.pair_comm profile.y profile.alpha] using hSecond i
    have hAlphaBeta' : ∀ i, value v i {profile.beta, profile.alpha} ≤ value v i (X i) := by
      intro i
      simpa only [Finset.pair_comm profile.beta profile.alpha] using hAlphaBeta i
    have hsafe := source_cross_triple_safe v X hXd p profile.swapAB hbSource hSecond' hAlphaBeta'
    let cfg : AsymmetricMenuConfiguration v X p profile := {
      xi := xi, zeta := zeta, source_a := haSource, source_b := hbSource, source_c := hcSource,
      xi_singleton := hxiSingleton, zeta_singleton := hzetaSingleton,
      reach_b_xi := hxi, reach_a_zeta := hzeta,
      not_a_xi := hnotAxi, not_c_xi := hnotCxi,
      not_b_zeta := hnotBzeta, not_c_zeta := hnotCzeta,
      gain_q := hxiGain, gain_p := hzetaGain,
      alpha_regional := hAlpha, beta_regional := fun i hi => hBeta i (Or.inl hi),
      safe_triple := hsafe }
    exact asymmetric_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg

/-- Opposing active goods are obtained from the actual incoming edges and
then named within their existing physical pairs. -/
theorem common_head_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (haMark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hbMark : MarkedSourceEdge v X p profile profile.b profile.c) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hcDead := markedSourceEdge_same_head_dead v hv X hXd hXe hmax p profile hSources
    profile.a profile.b profile.c (by simp) (by simp) (by simp) profile.ab haMark hbMark
  obtain ⟨xi, g, hxi, hg, hxiGain⟩ :=
    marked_ac_forces_ba v hv X hXd hXe hmax p profile hSources haMark
  obtain ⟨zeta, h, hzeta, hh, hzetaGain⟩ :=
    marked_ac_dead_forces_ab v hv X hXd hXe hmax p profile hSources hcDead
  obtain ⟨q, hqa, hqb, hqc, hqx, hqy, hcore, howners⟩ :=
    profile.exists_named_first_two_goods g h hg hh
  have hSourcesQ : ∀ s ∈ q.pairOwners, ∀ i, ¬ Envy v X i s := by
    intro s hs
    apply hSources s
    simpa only [howners] using hs
  have haMarkQ : MarkedSourceEdge v X p q q.a q.c := by
    rw [hqa, hqc]
    exact markedSourceEdge_of_same_core v X p profile q hcore haMark
  have hbMarkQ : MarkedSourceEdge v X p q q.b q.c := by
    rw [hqb, hqc]
    exact markedSourceEdge_of_same_core v X p profile q hcore hbMark
  exact common_head_named_completion v hv hgeneric X hXd hXe hmax p q hSourcesQ
    haMarkQ hbMarkQ xi zeta (by simpa only [hqb] using hxi)
    (by simpa only [hqa] using hzeta) (by simpa only [hqx] using hxiGain)
    (by simpa only [hqy] using hzetaGain)

/-- The common-head completion is independent of how the three physical
source pairs were originally named. -/
theorem markedSourceEdge_common_head_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (r s t : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (ht : t ∈ profile.pairOwners) (hrs : r ≠ s)
    (hrtMark : MarkedSourceEdge v X p profile r t)
    (hstMark : MarkedSourceEdge v X p profile s t) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hrt : r ≠ t := by
    intro heq
    rw [← heq] at hrtMark
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hrtMark)
  have hst : s ≠ t := by
    intro heq
    rw [← heq] at hstMark
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile s hs
      (markedSourceEdge_sourceEdge v X p profile hstMark)
  obtain ⟨q, hqa, hqb, hcore, howners⟩ := profile.exists_relabel_two r s hr hs hrs
  have htq : t ∈ q.pairOwners := by simpa only [howners] using ht
  have htc : t = q.c := by
    rcases (q.mem_pairOwners t).mp htq with hta | htb | htc
    · exact False.elim (hrt (hta.trans hqa).symm)
    · exact False.elim (hst (htb.trans hqb).symm)
    · exact htc
  have haMark : MarkedSourceEdge v X p q q.a q.c := by
    rw [hqa, ← htc]
    exact markedSourceEdge_of_same_core v X p profile q hcore hrtMark
  have hbMark : MarkedSourceEdge v X p q q.b q.c := by
    rw [hqb, ← htc]
    exact markedSourceEdge_of_same_core v X p profile q hcore hstMark
  have hSourcesQ : ∀ u ∈ q.pairOwners, ∀ i, ¬ Envy v X i u := by
    intro u hu
    apply hSources u
    simpa only [howners] using hu
  exact common_head_completion v hv hgeneric X hXd hXe hmax p q hSourcesQ haMark hbMark

/-- Two marks in a putative counterexample are the same ordered edge. -/
theorem markedSourceEdge_unique
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (r s u t : Fin n) (hr : r ∈ profile.pairOwners) (hs : s ∈ profile.pairOwners)
    (hu : u ∈ profile.pairOwners) (ht : t ∈ profile.pairOwners)
    (hrsMark : MarkedSourceEdge v X p profile r s)
    (hutMark : MarkedSourceEdge v X p profile u t) : r = u ∧ s = t := by
  by_cases hru : r = u
  · subst u
    exact ⟨rfl, markedSourceEdge_same_tail v hv X hXd hXe hmax p profile hSources
      r s t hr hs ht hrsMark hutMark⟩
  have hrs : r ≠ s := by
    intro heq
    rw [← heq] at hrsMark
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile r hr
      (markedSourceEdge_sourceEdge v X p profile hrsMark)
  have hsu : s ≠ u := by
    intro heq
    subst u
    exact markedSourceEdge_no_successive v hv X hXd hXe hmax p profile hSources
      r s t hr hs ht hrsMark hutMark
  have htr : t ≠ r := by
    intro heq
    subst t
    exact markedSourceEdge_no_successive v hv X hXd hXe hmax p profile hSources
      u r s hu hr hs hutMark hrsMark
  have htu : t ≠ u := by
    intro heq
    subst t
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile u hu
      (markedSourceEdge_sourceEdge v X p profile hutMark)
  have hts : t = s := by
    rcases profile.three_distinct_cover r s u hr hs hu hrs hru hsu t ht with h | h | h
    · exact False.elim (htr h)
    · exact h
    · exact False.elim (htu h)
  subst t
  exact False.elim (hnone (markedSourceEdge_common_head_completion v hv hgeneric X hXd hXe
    hmax p profile hSources r u s hr hu hs hru hrsMark hutMark))

end EFXExcessFour

#print axioms EFXExcessFour.common_head_named_completion
#print axioms EFXExcessFour.markedSourceEdge_unique
