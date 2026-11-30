module

public import EFXExcessFour.EarlyDead

/-!
# Three old cross bounds in a dead source region

The active endpoints need not initially be nonsources or exclusive.
Source return, deadness, and physical two-path exchanges supply those
facts and the globally safe fork triple before the full fork is invoked.
-/

@[expose] public section

namespace EFXExcessFour

theorem dead_third_safe_cross_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcDead : DeadSource v X p profile profile.c)
    (hResidual : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i))
    (hCross : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i))
    (hThird : ∀ i, Relation.ReflTransGen (Envy v X) profile.c i →
      value v i {profile.alpha, profile.y} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨hnotCxi, hnotCzeta, hxiSingle, hzetaSingle⟩ :=
    dead_opposing_endpoint_facts v hv X hXd hXe hmax p profile pre hcDead
  have hTriple := profile.forkTriple_safe_of_cross_bounds v X hXd p pre.source_a hCross hResidual
  have hobserver :
      (∃ i, value v i (X i) < value v i {profile.alpha, profile.y}) →
      ∃ i, Relation.ReflTransGen (Envy v X) profile.b i ∧
        ¬ Relation.ReflTransGen (Envy v X) profile.a i ∧
        value v i (X i) < value v i {profile.alpha, profile.y} := by
    rintro ⟨i, hgain⟩
    have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
      intro hiA
      exact not_lt_of_ge (opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre
        i hiA profile.y (by simp [profile.bundle_b])) hgain
    have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c i :=
      fun hiC => not_lt_of_ge (hThird i hiC) hgain
    have hiB : Relation.ReflTransGen (Envy v X) profile.b i := by
      rcases profile.region_cover v hv X hXd hXe hmax p i with hiA | hiB | hiC
      · exact (hnotA hiA).elim
      · exact hiB
      · exact (hnotC hiC).elim
    exact ⟨i, hiB, hnotA, hgain⟩
  let cfg : ForkConfiguration v X p profile := {
    xi := pre.xi, zeta := pre.zeta,
    source_a := pre.source_a, source_b := pre.source_b,
    xi_singleton := hxiSingle, zeta_singleton := hzetaSingle,
    reach_b_xi := pre.reach_b_xi, reach_a_zeta := pre.reach_a_zeta,
    not_a_xi := pre.not_a_xi, not_c_xi := hnotCxi,
    not_b_zeta := pre.not_b_zeta, not_c_zeta := hnotCzeta,
    gain_q := pre.gain_q, gain_p := pre.gain_p,
    safe_triple := hTriple, cross_observer := hobserver }
  exact fork_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg

theorem dead_third_three_cross_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (pre : OpposingPoolPairs v X p profile)
    (hcDead : DeadSource v X p profile profile.c)
    (hThird : ∀ i, Relation.ReflTransGen (Envy v X) profile.c i →
      value v i {profile.alpha, profile.beta} ≤ value v i (X i) ∧
      value v i {profile.x, profile.beta} ≤ value v i (X i) ∧
      value v i {profile.alpha, profile.y} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hResidual : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i) := by
    intro i
    rcases profile.region_cover v hv X hXd hXe hmax p i with hiA | hiB | hiC
    · exact opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre i hiA profile.beta hbB
    · simpa only [Finset.pair_comm profile.beta profile.alpha] using
        opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre i hiB profile.alpha haA
    · exact (hThird i hiC).1
  have hNotBoth : ¬ ((∃ i, value v i (X i) < value v i {profile.x, profile.beta}) ∧
      (∃ j, value v j (X j) < value v j {profile.alpha, profile.y})) := by
    rintro ⟨⟨i, hgainD⟩, ⟨j, hgainE⟩⟩
    have hnotBi : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
      intro hiB
      have hb := opposing_pool_beta_region_bound v hv X hXd hXe hmax p profile pre i hiB profile.x hxA
      exact not_lt_of_ge (by simpa only [Finset.pair_comm profile.beta profile.x] using hb) hgainD
    have hnotCi : ¬ Relation.ReflTransGen (Envy v X) profile.c i :=
      fun hiC => not_lt_of_ge (hThird i hiC).2.1 hgainD
    have hnotAj : ¬ Relation.ReflTransGen (Envy v X) profile.a j := by
      intro hjA
      exact not_lt_of_ge (opposing_pool_alpha_region_bound v hv X hXd hXe hmax p profile pre
        j hjA profile.y hyB) hgainE
    have hnotCj : ¬ Relation.ReflTransGen (Envy v X) profile.c j :=
      fun hjC => not_lt_of_ge (hThird j hjC).2.2 hgainE
    have hiA : Relation.ReflTransGen (Envy v X) profile.a i := by
      rcases profile.region_cover v hv X hXd hXe hmax p i with h | h | h
      · exact h
      · exact (hnotBi h).elim
      · exact (hnotCi h).elim
    have hjB : Relation.ReflTransGen (Envy v X) profile.b j := by
      rcases profile.region_cover v hv X hXd hXe hmax p j with h | h | h
      · exact (hnotAj h).elim
      · exact h
      · exact (hnotCj h).elim
    obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hiA
    obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) hjB
    have hstock : ({profile.x, profile.beta} : Finset Good) ∪ {profile.alpha, profile.y} ⊆
        X profile.a ∪ X profile.b ∪ {p} := by
      intro g hg
      apply Finset.mem_union_left
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with (h | h) | (h | h)
      · exact Finset.mem_union_left _ (h.symm ▸ hxA)
      · exact Finset.mem_union_right _ (h.symm ▸ hbB)
      · exact Finset.mem_union_left _ (h.symm ▸ haA)
      · exact Finset.mem_union_right _ (h.symm ▸ hyB)
    exact two_path_safe_improvement v X hXd hXe hmax p profile.free profile.a profile.b
      i j left right pa pb (simple_paths_disjoint_of_unreachable pa pb hnotAj)
      {profile.x, profile.beta} {profile.alpha, profile.y} profile.cross_pairs_disjoint hstock
      (profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
        (profile.pair_a_subset_core hxA) (profile.pair_b_subset_core hbB))
      (profile.core_pair_safe v hv hXd hXe hmax profile.alpha profile.y
        (profile.pair_a_subset_core haA) (profile.pair_b_subset_core hyB)) hgainD hgainE.le
  by_cases hD : ∃ i, value v i (X i) < value v i {profile.x, profile.beta}
  · have hOther : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i) := by
      intro i
      exact le_of_not_gt (fun h => hNotBoth ⟨hD, ⟨i, h⟩⟩)
    have hcDead' : DeadSource v X p profile.swapAB profile.swapAB.c := by
      change DeadSource v X p profile.swapAB profile.c
      simpa only [DeadSource, CoreActive, profile.allocatedCore_swapAB] using hcDead
    refine dead_third_safe_cross_completion v hv hgeneric X hXd hXe hmax p profile.swapAB
      pre.swapAB hcDead' ?_ ?_ ?_
    · intro i
      change value v i {profile.beta, profile.alpha} ≤ value v i (X i)
      simpa only [Finset.pair_comm profile.beta profile.alpha] using hResidual i
    · intro i
      change value v i {profile.y, profile.alpha} ≤ value v i (X i)
      simpa only [Finset.pair_comm profile.y profile.alpha] using hOther i
    · intro i hiC
      change value v i {profile.beta, profile.x} ≤ value v i (X i)
      simpa only [Finset.pair_comm profile.beta profile.x] using (hThird i hiC).2.1
  · exact dead_third_safe_cross_completion v hv hgeneric X hXd hXe hmax p profile pre hcDead
      hResidual (fun i => le_of_not_gt (fun h => hD ⟨i, h⟩)) (fun i hi => (hThird i hi).2.2)

/-- The manuscript's A/C orientation: x,alpha are a₁,a₀ and d,e are
c₁,c₀. Only the three specified b-region cross bounds are assumed. -/
theorem dead_region_three_cross_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (r t : Fin n)
    (hr : Relation.ReflTransGen (Envy v X) profile.a r)
    (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hgainR : value v r (X r) < value v r {p, profile.d})
    (hgainT : value v t (X t) < value v t {p, profile.x})
    (hCross : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      value v i {profile.alpha, profile.e} ≤ value v i (X i) ∧
      value v i {profile.x, profile.e} ≤ value v i (X i) ∧
      value v i {profile.alpha, profile.d} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t := by
    intro hAt
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨t, profile.x, hAt, by simp [profile.bundle_a], hgainT⟩
  have hnotCr : ¬ Relation.ReflTransGen (Envy v X) profile.c r := by
    intro hCr
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
      ⟨r, profile.d, hCr, by simp [profile.bundle_c], hgainR⟩
  let pre : OpposingPoolPairs v X p profile.swapBC := {
    xi := t, zeta := r, source_a := haSource, source_b := hcSource,
    reach_b_xi := ht, reach_a_zeta := hr,
    not_a_xi := hnotAt, not_b_zeta := hnotCr,
    gain_q := hgainT, gain_p := hgainR }
  have hDead : DeadSource v X p profile.swapBC profile.swapBC.c := by
    change DeadSource v X p profile.swapBC profile.b
    simpa only [DeadSource, CoreActive, profile.allocatedCore_swapBC] using hbDead
  exact dead_third_three_cross_completion v hv hgeneric X hXd hXe hmax p profile.swapBC pre hDead hCross

/-- Uniform old safety of every A/C cross in the dead b region supplies
the three required crosses after actual incoming targets are chosen. -/
theorem dead_target_all_crosses_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hbDead : DeadSource v X p profile profile.b)
    (hCross : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ∀ g ∈ X profile.a, ∀ h ∈ X profile.c, value v i {g, h} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hDead : DeadSource v X p profile.swapBC profile.swapBC.c := by
    change DeadSource v X p profile.swapBC profile.b
    simpa only [DeadSource, CoreActive, profile.allocatedCore_swapBC] using hbDead
  obtain ⟨hCA, hAC⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p profile.swapBC
    haSource hcSource hDead
  obtain ⟨t, g, ht, hgA, _, hgainT⟩ := source_edge_best_target v X p profile.free
    profile.c profile.a hCA
  obtain ⟨r, h, hr, hhC, _, hgainR⟩ := source_edge_best_target v X p profile.free
    profile.a profile.c hAC
  obtain ⟨named, hna, hnb, hnc, hnx, hny, hcore, _⟩ :=
    profile.swapBC.exists_named_first_two_goods g h hgA hhC
  change named.a = profile.a at hna
  change named.b = profile.c at hnb
  change named.c = profile.b at hnc
  have hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t := by
    intro hAt
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨t, g, hAt, hgA, hgainT⟩
  have hnotCr : ¬ Relation.ReflTransGen (Envy v X) profile.c r := by
    intro hCr
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
      ⟨r, h, hCr, hhC, hgainR⟩
  let pre : OpposingPoolPairs v X p named := {
    xi := t, zeta := r,
    source_a := by simpa only [hna] using haSource,
    source_b := by simpa only [hnb] using hcSource,
    reach_b_xi := by simpa only [hnb] using ht,
    reach_a_zeta := by simpa only [hna] using hr,
    not_a_xi := by simpa only [hna] using hnotAt,
    not_b_zeta := by simpa only [hnb] using hnotCr,
    gain_q := by simpa only [hnx] using hgainT,
    gain_p := by simpa only [hny] using hgainR }
  have hDeadNamed : DeadSource v X p named named.c := by
    change DeadSource v X p profile.swapBC profile.b at hDead
    simpa only [DeadSource, CoreActive, hcore, hnc] using hDead
  apply dead_third_three_cross_completion v hv hgeneric X hXd hXe hmax p named pre hDeadNamed
  intro i hi
  have hiB : Relation.ReflTransGen (Envy v X) profile.b i := by simpa only [hnc] using hi
  have hx : named.x ∈ X profile.a := by rw [← hna, named.bundle_a]; simp
  have halpha : named.alpha ∈ X profile.a := by rw [← hna, named.bundle_a]; simp
  have hy : named.y ∈ X profile.c := by rw [← hnb, named.bundle_b]; simp
  have hbeta : named.beta ∈ X profile.c := by rw [← hnb, named.bundle_b]; simp
  exact ⟨hCross i hiB named.alpha halpha named.beta hbeta,
    hCross i hiB named.x hx named.beta hbeta, hCross i hiB named.alpha halpha named.y hy⟩

end EFXExcessFour

#print axioms EFXExcessFour.dead_region_three_cross_completion
#print axioms EFXExcessFour.dead_target_all_crosses_completion
