module

public import EFXExcessFour.MarkedCompletion

/-!
# A marked edge cannot point into a dead source

The ordinary regional comparisons and the protected third-region
exchange force one of two actual safe triples. The corresponding full
fork or asymmetric menu completes the allocation.
-/

@[expose] public section

namespace EFXExcessFour

/-- The asymmetric regional bounds still exclude simultaneous preferred
crosses. A third-region observer is handled by the protected marked path. -/
theorem marked_crosses_unpreferred
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i))
    (hBeta : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ¬ Relation.ReflTransGen (Envy v X) profile.a i →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i)) :
    (∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)) ∨
      (∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i)) := by
  classical
  by_cases hD : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)
  · exact Or.inl hD
  · right
    by_contra hH
    obtain ⟨r, hr⟩ := not_forall.mp hD
    obtain ⟨s, hs⟩ := not_forall.mp hH
    have hDgain := lt_of_not_ge hr
    have hHgain := lt_of_not_ge hs
    have hx : profile.x ∈ X profile.a := by simp [profile.bundle_a]
    have hy : profile.y ∈ X profile.b := by simp [profile.bundle_b]
    have ha : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
    have hb : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
    have hsex := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile hAlpha
      s profile.y hy hHgain
    have hDsub : ({profile.x, profile.beta} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        exact Finset.mem_union_left _ hx
      · subst g
        exact Finset.mem_union_right _ hb
    have hHsub : ({profile.alpha, profile.y} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        exact Finset.mem_union_left _ ha
      · subst g
        exact Finset.mem_union_right _ hy
    have hDcard : ({profile.x, profile.beta} : Finset Good).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le profile.x ({profile.beta} : Finset Good)
    have hHcard : ({profile.alpha, profile.y} : Finset Good).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le profile.alpha ({profile.y} : Finset Good)
    have hDH : Disjoint ({profile.x, profile.beta} : Finset Good) {profile.alpha, profile.y} := by
      apply Finset.disjoint_left.mpr
      intro g hgD hgH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgD hgH
      rcases hgD with hgx | hgb
      · subst g
        rcases hgH with hxa | hxy
        · exact profile.pair_a_ne hxa
        · exact Finset.disjoint_left.mp (hXd profile.ab) hx (hxy.symm ▸ hy)
      · subst g
        rcases hgH with hba | hby
        · exact Finset.disjoint_left.mp (hXd profile.ab) (hba.symm ▸ ha) hb
        · exact profile.pair_b_ne hby.symm
    by_cases hrA : Relation.ReflTransGen (Envy v X) profile.a r
    · exact opposing_disjoint_core_pairs_exclusion v hv X hXd hXe hmax p profile hcSource
        r s hrA hsex.1 hsex.2.1 {profile.x, profile.beta} {profile.alpha, profile.y}
        hDsub hHsub hDcard hHcard hDH hDgain hHgain
    · have hrC : Relation.ReflTransGen (Envy v X) profile.c r := by
        rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile r with h | h | h
        · exact False.elim (hrA h)
        · have hbound := hBeta r h hrA profile.x hx
          have hbound' : value v r {profile.x, profile.beta} ≤ value v r (X r) := by
            simpa only [Finset.pair_comm profile.x profile.beta] using hbound
          exact False.elim ((not_lt_of_ge hbound') hDgain)
        · exact h
      have hcore : ∀ D : Finset Good, D ⊆ X profile.a ∪ X profile.b → D ⊆ profile.core := by
        intro D hsub g hg
        rcases Finset.mem_union.mp (hsub hg) with hg | hg
        · exact profile.pair_a_subset_core hg
        · exact profile.pair_b_subset_core hg
      have hdisjC : ∀ D : Finset Good, D ⊆ X profile.a ∪ X profile.b → Disjoint (X profile.c) D := by
        intro D hsub
        apply Finset.disjoint_left.mpr
        intro g hgC hgD
        rcases Finset.mem_union.mp (hsub hgD) with hgA | hgB
        · exact Finset.disjoint_left.mp (hXd profile.ac) hgA hgC
        · exact Finset.disjoint_left.mp (hXd profile.bc) hgB hgC
      exact marked_c_pair_exchange_contradiction v hv X hXd hXe hmax p profile haSource hmark
        s r hsex.1 hrC hsex.2.1 (Or.inl hsex.2.2) {profile.alpha, profile.y} {profile.x, profile.beta}
        hHcard hDcard (hcore _ hHsub) (hcore _ hDsub) (hdisjC _ hHsub) (hdisjC _ hDsub)
        hDH.symm hHgain hDgain

/-- The two regional families force an actual globally safe crossed
triple, including when beta bounds only hold outside the a-region. -/
theorem marked_cross_triple_alternative
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i))
    (hBeta : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ¬ Relation.ReflTransGen (Envy v X) profile.a i →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i)) :
    DeletionSafe v (fun i => value v i (X i)) profile.forkTriple ∨
      DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b)) := by
  have hAlphaBeta : ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i) := by
    intro i
    by_cases hiA : Relation.ReflTransGen (Envy v X) profile.a i
    · exact hAlpha i (Or.inl hiA) profile.beta (by simp [profile.bundle_b])
    · rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hi | hi | hi
      · exact False.elim (hiA hi)
      · have hbound := hBeta i hi hiA profile.alpha (by simp [profile.bundle_a])
        simpa only [Finset.pair_comm profile.alpha profile.beta] using hbound
      · exact hAlpha i (Or.inr hi) profile.beta (by simp [profile.bundle_b])
  rcases marked_crosses_unpreferred v hv X hXd hXe hmax p profile haSource hcSource hmark
    hAlpha hBeta with hFirst | hSecond
  · left
    rw [profile.forkTriple_eq_insert]
    exact source_cross_triple_safe v X hXd p profile haSource hFirst hAlphaBeta
  · right
    have hSecond' : ∀ i, value v i {profile.y, profile.alpha} ≤ value v i (X i) := by
      intro i
      simpa only [Finset.pair_comm profile.y profile.alpha] using hSecond i
    have hAlphaBeta' : ∀ i, value v i {profile.beta, profile.alpha} ≤ value v i (X i) := by
      intro i
      simpa only [Finset.pair_comm profile.beta profile.alpha] using hAlphaBeta i
    exact source_cross_triple_safe v X hXd p profile.swapAB hbSource hSecond' hAlphaBeta'

/-- A marked edge into a dead source completes the allocation once its
two incoming active goods have been named within their physical pairs. -/
theorem marked_dead_named_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcDead : DeadSource v X p profile profile.c)
    (xi zeta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hzeta : Relation.ReflTransGen (Envy v X) profile.a zeta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hzetaGain : value v zeta (X zeta) < value v zeta {p, profile.y}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have haSource := hSources profile.a (by simp)
  have hbSource := hSources profile.b (by simp)
  have hcSource := hSources profile.c (by simp)
  have hAlpha := marked_dead_alpha_cross_bound v hv X hXd hXe hmax p profile
    haSource hcSource hmark hcDead xi hxi hxiGain
  have hBeta : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i) := by
    intro i hi z hz
    exact ordinary_alpha_cross_bound v hv X hXd hXe hmax p profile.swapAB hcSource
      zeta hzeta hzetaGain i hi z hz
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
  have hxiB : xi ≠ profile.b := preferred_pool_pair_not_b v hv X hXd hXe hmax p profile
    xi hxiGain (hBeta xi hxi profile.x (by simp [profile.bundle_a]))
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
  rcases marked_cross_triple_alternative v hv X hXd hXe hmax p profile haSource hbSource hcSource
    hmark hAlpha (fun i hi _ => hBeta i hi) with hsafe | hsafe
  · let cfg : ForkConfiguration v X p profile := {
      xi := xi, zeta := zeta, source_a := haSource, source_b := hbSource,
      xi_singleton := hxiSingleton, zeta_singleton := hzetaSingleton,
      reach_b_xi := hxi, reach_a_zeta := hzeta,
      not_a_xi := hnotAxi, not_c_xi := hnotCxi,
      not_b_zeta := hnotBzeta, not_c_zeta := hnotCzeta,
      gain_q := hxiGain, gain_p := hzetaGain, safe_triple := hsafe,
      cross_observer := by
        rintro ⟨i, hi⟩
        have hex := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile hAlpha
          i profile.y (by simp [profile.bundle_b]) hi
        exact ⟨i, hex.1, hex.2.1, hi⟩ }
    exact fork_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg
  · let cfg : AsymmetricMenuConfiguration v X p profile := {
      xi := xi, zeta := zeta, source_a := haSource, source_b := hbSource, source_c := hcSource,
      xi_singleton := hxiSingleton, zeta_singleton := hzetaSingleton,
      reach_b_xi := hxi, reach_a_zeta := hzeta,
      not_a_xi := hnotAxi, not_c_xi := hnotCxi,
      not_b_zeta := hnotBzeta, not_c_zeta := hnotCzeta,
      gain_q := hxiGain, gain_p := hzetaGain, alpha_regional := hAlpha,
      beta_regional := hBeta, safe_triple := hsafe }
    exact asymmetric_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg

/-- A physical marked a-to-c edge into a dead c-region yields a complete
EFX allocation. No opposing-edge or safe-triple premise is assumed. -/
theorem marked_dead_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcDead : DeadSource v X p profile profile.c) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨xi, g, hxi, hg, hxiGain⟩ :=
    marked_ac_forces_ba v hv X hXd hXe hmax p profile hSources hmark
  obtain ⟨zeta, h, hzeta, hh, hzetaGain⟩ :=
    marked_ac_dead_forces_ab v hv X hXd hXe hmax p profile hSources hcDead
  obtain ⟨q, hqa, hqb, hqc, hqx, hqy, hcore, howners⟩ :=
    profile.exists_named_first_two_goods g h hg hh
  have hSourcesQ : ∀ s ∈ q.pairOwners, ∀ i, ¬ Envy v X i s := by
    intro s hs
    apply hSources s
    simpa only [howners] using hs
  have hmarkQ : MarkedSourceEdge v X p q q.a q.c := by
    rw [hqa, hqc]
    exact markedSourceEdge_of_same_core v X p profile q hcore hmark
  have hdeadQ : DeadSource v X p q q.c := by
    unfold DeadSource CoreActive
    rw [hqc, hcore]
    exact hcDead
  exact marked_dead_named_completion v hv hgeneric X hXd hXe hmax p q hSourcesQ
    hmarkQ hdeadQ xi zeta (by simpa only [hqb] using hxi)
    (by simpa only [hqa] using hzeta) (by simpa only [hqx] using hxiGain)
    (by simpa only [hqy] using hzetaGain)

end EFXExcessFour

#print axioms EFXExcessFour.marked_dead_completion
