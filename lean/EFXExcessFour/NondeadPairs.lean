module

public import EFXExcessFour.NondeadPool

/-!
# The unique preferred core pair at a nondead anchor

An active target-region endpoint can receive the pool singleton. Its pool
dominance makes that exceptional row safe, while the earlier anchor would
improve if it preferred any pair of allocated core goods.
-/

@[expose] public section

namespace EFXExcessFour

theorem allocated_anchor_target_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactiveQ : value v q (X q) < value v q {p, profile.y})
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (j : Fin n) (hj : Relation.ReflTransGen (Envy v X) profile.c j)
    (hnotBj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hactiveW : CoreActive v X p profile w)
    (z : Good) (hzK : z ∈ profile.allocatedCore) (hzy : z ≠ profile.y) :
    value v q {profile.y, z} ≤ value v q (X q) := by
  classical
  by_contra hbad
  have hgain : value v q (X q) < value v q {profile.y, z} := lt_of_not_ge hbad
  obtain ⟨hbefore, hpool⟩ := active_target_region_pool_dominance v hv X hXd hXe hmax p profile
    haSource hcSource q hq hactiveQ hearliest j hj hnotBj hguard w hw hactiveW
  have hnonneg := positive_nonnegative v hv
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
      ⟨q, profile.y, hreturn, by simp [profile.bundle_b], hactiveQ⟩
  have hcover : ∀ g ∈ profile.core, v w g ≤ value v w {p} := by
    intro g hg
    have hc : g = p ∨ g ∈ profile.allocatedCore := by
      simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
        Finset.mem_insert, Finset.mem_singleton] using hg
    rw [value_singleton]
    rcases hc with hgp | hgK
    · subst g
      exact le_rfl
    · exact (hpool g hgK).le
  have hnotBz : z ∉ X profile.b := by
    intro hzB
    have hzBeta : z = profile.beta := by
      have hc : z = profile.y ∨ z = profile.beta := by simpa [profile.bundle_b] using hzB
      exact hc.resolve_left hzy
    have hBbound : value v q (X profile.b) ≤ value v q (X q) := le_of_not_gt (hbSource q)
    exact not_lt_of_ge hBbound (by simpa only [profile.bundle_b, hzBeta] using hgain)
  have hzCases : z ∈ X profile.a ∨ z ∈ X profile.c := by
    rw [profile.allocatedCore_eq_pair_union] at hzK
    rcases Finset.mem_union.mp hzK with hzAB | hzC
    · exact Or.inl ((Finset.mem_union.mp hzAB).resolve_right hnotBz)
    · exact Or.inr hzC
  let Q : Finset Good := {profile.y, z}
  have hyK : profile.y ∈ profile.allocatedCore := by simp [ThreePairProfile.allocatedCore]
  have hQK : Q ⊆ profile.core := by
    intro g hg
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgy | hgz
    · subst g
      simp [ThreePairProfile.core]
    · subst g
      have hz : z = p ∨ z ∈ profile.allocatedCore := Or.inr hzK
      simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
        Finset.mem_insert, Finset.mem_singleton] using hz
  have hQc : Q.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le profile.y ({z} : Finset Good)
  have hpK : ({p} : Finset Good) ⊆ profile.core := by simp [ThreePairProfile.core]
  have hpc : ({p} : Finset Good).card ≤ 2 := by simp
  have hQp : Disjoint Q ({p} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgp
    have heq := Finset.mem_singleton.mp hgp
    subst g
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hgQ
    exact hgQ.elim (profile.pool_ne_allocatedCore profile.y hyK)
      (profile.pool_ne_allocatedCore z hzK)
  have hpA : Disjoint ({p} : Finset Good) (X profile.a) := by
    simpa only [Finset.disjoint_singleton_left] using profile.free profile.a
  have hpC : Disjoint ({p} : Finset Good) (X profile.c) := by
    simpa only [Finset.disjoint_singleton_left] using profile.free profile.c
  rcases hzCases with hzA | hzC
  · have hQC : Disjoint Q (X profile.c) := by
      apply Finset.disjoint_left.mpr
      intro g hgQ hgC
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hgQ
      rcases hgQ with hgy | hgz
      · subst g
        exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hgC
      · subst g
        exact Finset.disjoint_left.mp (hXd profile.ac) hzA hgC
    exact active_two_path_exceptional_row_contradiction v hv X hXd hXe hmax p profile
      hcSource q w hq hw hnotBq hbefore Q {p} hQp hQC hpC hQK hpK hQc hpc hgain hcover
  · by_cases hCq : Relation.ReflTransGen (Envy v X) profile.c q
    · have hQA : Disjoint Q (X profile.a) := by
        apply Finset.disjoint_left.mpr
        intro g hgQ hgA
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hgQ
        rcases hgQ with hgy | hgz
        · subst g
          exact Finset.disjoint_left.mp (hXd profile.ab) hgA (by simp [profile.bundle_b])
        · subst g
          exact Finset.disjoint_left.mp (hXd profile.ac) hgA hzC
      let s := profile.swapAC
      have hcore : s.core = profile.core := profile.swapAC_core
      apply active_two_path_exceptional_row_contradiction v hv X hXd hXe hmax p s
        haSource q w hCq hw hnotBq hbefore Q {p} hQp hQA hpA
        (hQK.trans hcore.symm.le) (hpK.trans hcore.symm.le) hQc hpc hgain
      intro g hg
      exact hcover g (by simpa only [hcore] using hg)
    · let J : Finset Good := {profile.x, profile.beta}
      have hJK : J ⊆ profile.core := by
        intro g hg
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hg
        simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hJc : J.card ≤ 2 := by
        simpa only [Finset.card_singleton] using
          Finset.card_insert_le profile.x ({profile.beta} : Finset Good)
      have hQJ : Disjoint Q J := by
        apply Finset.disjoint_left.mpr
        intro g hgQ hgJ
        simp only [Q, J, Finset.mem_insert, Finset.mem_singleton] at hgQ hgJ
        rcases hgQ with hgy | hgz
        · subst g
          rcases hgJ with hyx | hyb
          · have hyA : profile.y ∈ X profile.a := by rw [hyx]; simp [profile.bundle_a]
            exact Finset.disjoint_left.mp (hXd profile.ab) hyA (by simp [profile.bundle_b])
          · exact profile.pair_b_ne hyb
        · subst g
          rcases hgJ with hzx | hzb
          · have hzA : z ∈ X profile.a := by rw [hzx]; simp [profile.bundle_a]
            exact Finset.disjoint_left.mp (hXd profile.ac) hzA hzC
          · have hzB : z ∈ X profile.b := by rw [hzb]; simp [profile.bundle_b]
            exact Finset.disjoint_left.mp (hXd profile.bc) hzB hzC
      have hpJ : Disjoint ({p} : Finset Good) J := by
        apply Finset.disjoint_left.mpr
        intro g hgp hgJ
        have heq := Finset.mem_singleton.mp hgp
        subst g
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hgJ
        exact hgJ.elim
          (profile.pool_ne_allocatedCore profile.x (by simp [ThreePairProfile.allocatedCore]))
          (profile.pool_ne_allocatedCore profile.beta (by simp [ThreePairProfile.allocatedCore]))
      have hsafeQ := profile.core_small_safe v hv hXd hXe hmax Q hQc hQK
      have hsafep := profile.core_small_safe v hv hXd hXe hmax {p} hpc hpK
      have hsafeJ := profile.core_small_safe v hv hXd hXe hmax J hJc hJK
      exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
        q w j hq hw hj (Or.inl hnotBq) (Or.inl hCq) (Or.inr hnotBj)
        Q {p} J hQp hQJ hpJ hQK hpK hJK hQc hpc hJc
        (accepts_three_of_old_floor v _ Q {p} J Q hsafeQ hsafep hsafeJ q hgain.le)
        (accepts_three_of_core_coverage v hnonneg w profile.core {p} Q {p} J
          hcover hQc hpc hJc hQK hpK hJK)
        (accepts_three_of_old_floor v _ Q {p} J J hsafeQ hsafep hsafeJ j hguard.le)
        q (fun _ => hgain.le) (fun h => (lt_asymm hbefore h).elim)
        (fun _ => hguard.le) (Or.inl ⟨rfl, hgain⟩)

/-- If all pairs through a favourite fit below a bound, every physical
subset of at most two goods does too. -/
theorem small_set_bound_of_favourite_pairs
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (K : Finset Good) (y : Good) (bound : ℝ)
    (hzero : 0 ≤ bound) (hindividual : ∀ g ∈ K, v i g ≤ bound)
    (hfavorite : ∀ g ∈ K, v i g ≤ v i y)
    (hpairs : ∀ z ∈ K, z ≠ y → value v i {y, z} ≤ bound)
    (D : Finset Good) (hDK : D ⊆ K) (hcard : D.card ≤ 2) :
    value v i D ≤ bound := by
  by_cases h0 : D.card = 0
  · rw [Finset.card_eq_zero.mp h0, value_empty]
    exact hzero
  by_cases h1 : D.card = 1
  · obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
    have hgK : g ∈ K := hDK (by simp [hg])
    simpa only [hg, value_singleton] using hindividual g hgK
  have h2 : D.card = 2 := by omega
  obtain ⟨a, b, hab, hD⟩ := Finset.card_eq_two.mp h2
  have haK : a ∈ K := hDK (by simp [hD])
  have hbK : b ∈ K := hDK (by simp [hD])
  by_cases hay : a = y
  · subst a
    simpa only [hD] using hpairs b hbK hab.symm
  by_cases hby : b = y
  · subst b
    simpa only [hD, Finset.pair_comm] using hpairs a haK hay
  have hAB : value v i D = v i a + v i b := by simp [hD, value, hab]
  have hYB : value v i {y, b} = v i y + v i b := by simp [value, Ne.symm hby]
  have hbound := hpairs b hbK hby
  rw [hAB]
  rw [hYB] at hbound
  linarith [hfavorite a haK]

theorem nondead_anchor_allocated_pairs_and_triples
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactiveQ : value v q (X q) < value v q {p, profile.y})
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hbeforeB : q < profile.b)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hj : Relation.ReflTransGen (Envy v X) profile.c j)
    (hnotBj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hactiveW : CoreActive v X p profile w) :
    (∀ D : Finset Good, D ⊆ profile.allocatedCore → D.card ≤ 2 →
      value v q D ≤ value v q (X q)) ∧
    (∀ g ∈ profile.allocatedCore, g ≠ profile.y → v q g < v q p) ∧
    (∀ T : Finset Good, T ⊆ profile.allocatedCore → T.card ≤ 3 →
      ∀ g ∈ T, value v q (T.erase g) ≤ value v q (X q)) := by
  have hnonneg := positive_nonnegative v hv
  have htargetPairs := allocated_anchor_target_pair_bound v hv X hXd hXe hmax p profile
    haSource hbSource hcSource q hq hactiveQ hearliest j hj hnotBj hguard w hw hactiveW
  have hfavorite := (single_active_target_value_consequences v hv X hXd hXe hmax p profile
    hbSource hcSource q hq hactiveQ hbeforeB hfavoriteB j hj hguard).1
  have hK : profile.allocatedCore ⊆ profile.core := by
    intro g hg
    have hc : g = p ∨ g ∈ profile.allocatedCore := Or.inr hg
    simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
      Finset.mem_insert, Finset.mem_singleton] using hc
  have hpairBound : ∀ D : Finset Good, D ⊆ profile.allocatedCore → D.card ≤ 2 →
      value v q D ≤ value v q (X q) := by
    apply small_set_bound_of_favourite_pairs v q profile.allocatedCore profile.y
      (value v q (X q)) (value_nonnegative v hnonneg q (X q))
      (fun g hg => profile.core_individual_bound v hv hXd hXe hmax q g (hK hg))
      _ htargetPairs
    intro g hg
    by_cases hgy : g = profile.y
    · subst g
      exact le_rfl
    · exact (hfavorite g hg hgy).le
  refine ⟨hpairBound, ?_, ?_⟩
  · intro g hg hgy
    have hyK : profile.y ∈ profile.allocatedCore := by simp [ThreePairProfile.allocatedCore]
    have hpy := profile.pool_ne_allocatedCore profile.y hyK
    have hQsum : value v q {p, profile.y} = v q p + v q profile.y := by simp [value, hpy]
    have hYsum : value v q {profile.y, g} = v q profile.y + v q g := by simp [value, hgy.symm]
    have hb := htargetPairs g hg hgy
    rw [hYsum] at hb
    rw [hQsum] at hactiveQ
    linarith
  · intro T hTK hTc g hg
    apply hpairBound (T.erase g) ((Finset.erase_subset g T).trans hTK)
    have hlt := Finset.card_erase_lt_of_mem hg
    omega

end EFXExcessFour

#print axioms EFXExcessFour.allocated_anchor_target_pair_bound
#print axioms EFXExcessFour.nondead_anchor_allocated_pairs_and_triples
