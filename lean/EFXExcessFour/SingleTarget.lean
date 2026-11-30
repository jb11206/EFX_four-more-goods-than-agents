module

public import EFXExcessFour.ForeignFavouriteCases
public import EFXExcessFour.ActiveGraph

/-!
# The anchor's single active allocated target

An actual complementary guard rules out a second active target in the
third pair. The target source's established favourite rules out its other
good, and a target in the origin pair is a forbidden old-source return.
-/

@[expose] public section

namespace EFXExcessFour

theorem active_third_target_excluded_by_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hbefore : q < profile.b)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hj : Relation.ReflTransGen (Envy v X) profile.c j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (g : Good) (hgC : g ∈ X profile.c)
    (hactive : value v q (X q) < value v q {p, g}) : False := by
  have hnotCq : ¬ Relation.ReflTransGen (Envy v X) profile.c q := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.c
      profile.d profile.e profile.pair_c_ne profile.bundle_c ⟨q, g, hreturn, hgC, hactive⟩
  let T := profile.forkTriple
  let Q : Finset Good := {p, g}
  obtain ⟨hToldQ, hTC, _⟩ := profile.fork_disjoint hXd
  have hTc : T.card ≤ 3 := profile.complementary_foreign_geometry.2.2.2.2.1.le
  have hTK : T ⊆ profile.core := by
    intro z hz
    rw [← profile.fork_partition]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have hQK : Q ⊆ profile.core := by
    intro z hz
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzp | hzg
    · subst z
      simp [ThreePairProfile.core]
    · subst z
      exact profile.pair_c_subset_core hgC
  have hQc : Q.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le p ({g} : Finset Good)
  have hQT : Disjoint Q T := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzT
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzg
    · subst z
      exact Finset.disjoint_left.mp hToldQ hzT (by simp)
    · subst z
      exact Finset.disjoint_left.mp hTC hzT hgC
  have hyT : profile.y ∉ T := by
    intro hy
    exact Finset.disjoint_left.mp hToldQ hy (by simp)
  have hyQ : profile.y ∉ Q := by
    intro hy
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hyp | hyg
    · have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
      exact profile.free profile.b
        (Eq.mp (congrArg (fun z : Good => z ∈ X profile.b) hyp) hyB)
    · have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
      exact Finset.disjoint_left.mp (hXd profile.bc) hyB (hyg.symm ▸ hgC)
  have haBeta : profile.alpha ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have hdel : T.erase profile.alpha = {profile.x, profile.beta} := by
    ext z
    simp only [T, ThreePairProfile.forkTriple, profile.bundle_a,
      Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hza, (hzx | hzAlpha) | hzBeta⟩
      · exact Or.inl hzx
      · exact (hza hzAlpha).elim
      · exact Or.inr hzBeta
    · rintro (hzx | hzBeta)
      · refine ⟨?_, Or.inl (Or.inl hzx)⟩
        intro hza
        exact profile.pair_a_ne (hzx.symm.trans hza)
      · refine ⟨?_, Or.inr hzBeta⟩
        intro hza
        exact haBeta (hza.symm.trans hzBeta)
  let s := profile.swapBC
  have hK : s.core = profile.core := profile.core_swapBC_eq
  apply foreign_guard_region_exclusion v hv X hXd hXe hmax p s hbSource q hq hnotCq
    Q T profile.y (hQK.trans hK.symm.le) (hTK.trans hK.symm.le) _ hQc hTc hQT hyQ hyT
    hactive hbefore _ j hj profile.alpha _ _
  · rw [hK]
    simp [ThreePairProfile.core]
  · intro z hz
    exact hfavorite z (by simpa only [hK] using hz)
  · change profile.alpha ∈ X profile.a ∪ {profile.beta}
    simp [profile.bundle_a]
  · simpa only [hdel] using hguard

theorem single_active_allocated_target
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hbefore : q < profile.b)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hj : Relation.ReflTransGen (Envy v X) profile.c j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) :
    ∀ g ∈ profile.allocatedCore, g ≠ profile.y → value v q {p, g} ≤ value v q (X q) := by
  intro g hg hgy
  apply le_of_not_gt
  intro hactive
  rw [profile.allocatedCore_eq_pair_union] at hg
  rcases Finset.mem_union.mp hg with hgAB | hgC
  · rcases Finset.mem_union.mp hgAB with hgA | hgB
    · exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.a
        profile.x profile.alpha profile.pair_a_ne profile.bundle_a ⟨q, g, hq, hgA, hactive⟩
    · have hgBeta : g = profile.beta := by
        have hcases : g = profile.y ∨ g = profile.beta := by simpa [profile.bundle_b] using hgB
        exact hcases.resolve_left hgy
      subst g
      let s := profile.swapWithinB
      have hK : s.core = profile.core := by
        calc
          s.core = X s.a ∪ X s.b ∪ X s.c ∪ {p} := s.core_eq_old_pairs
          _ = profile.core := profile.core_eq_old_pairs.symm
      have hfavoriteS : ∀ z ∈ s.core, v s.b z ≤ v s.b profile.y := by
        intro z hz
        exact hfavorite z (by simpa only [hK] using hz)
      exact target_favourite_excludes_origin_residual v hv X hXd hXe hmax p s hbSource hcSource
        q hq hactive hbefore profile.y hfavoriteS (by simp [s, ThreePairProfile.swapWithinB,
          ThreePairProfile.swapAB, ThreePairProfile.swapWithinA])
  · exact active_third_target_excluded_by_guard v hv X hXd hXe hmax p profile
      hbSource q hq hbefore hfavorite j hj hguard g hgC hactive

/-- The unique active target is the anchor's strict allocated-core favourite,
and its pool good exceeds the unused good of the target source's old pair. -/
theorem single_active_target_value_consequences
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hbefore : q < profile.b)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hj : Relation.ReflTransGen (Envy v X) profile.c j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) :
    (∀ g ∈ profile.allocatedCore, g ≠ profile.y → v q g < v q profile.y) ∧
      v q profile.beta < v q p := by
  have hsingle := single_active_allocated_target v hv X hXd hXe hmax p profile
    hbSource hcSource q hq hbefore hfavorite j hj hguard
  have hy : profile.y ∈ profile.allocatedCore := by simp [ThreePairProfile.allocatedCore]
  have hpy := profile.pool_ne_allocatedCore profile.y hy
  have hYsum : value v q {p, profile.y} = v q p + v q profile.y := by simp [value, hpy]
  constructor
  · intro g hg hgy
    have hpg := profile.pool_ne_allocatedCore g hg
    have hGsum : value v q {p, g} = v q p + v q g := by simp [value, hpg]
    have hbound := hsingle g hg hgy
    rw [hGsum] at hbound
    rw [hYsum] at hactive
    linarith
  · have hBbound := le_of_not_gt (hbSource q)
    have hBsum : value v q (X profile.b) = v q profile.y + v q profile.beta := by
      simp [profile.bundle_b, value, profile.pair_b_ne]
    change value v q (X profile.b) ≤ value v q (X q) at hBbound
    rw [hBsum] at hBbound
    rw [hYsum] at hactive
    linarith

end EFXExcessFour

#print axioms EFXExcessFour.single_active_allocated_target
#print axioms EFXExcessFour.single_active_target_value_consequences
