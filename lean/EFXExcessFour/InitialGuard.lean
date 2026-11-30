module

public import EFXExcessFour.SingleTarget

/-!
# Deriving the initial complementary guard

The target's normalized favourite gives the source-row comparisons. If the
third region had no old deletion guard, the concrete foreign-menu completion
with its unchanged complementary pair would complete the allocation.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 1000000 in
theorem initial_complementary_deletion_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hbefore : q < profile.b)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ j, Relation.ReflTransGen (Envy v X) profile.c j ∧
      ∃ ell ∈ profile.forkTriple, value v j (X j) < value v j (profile.forkTriple.erase ell) := by
  classical
  by_contra hnoguard
  let T := profile.forkTriple
  let Q : Finset Good := {p, profile.y}
  let F : Finset Good := {profile.y, p}
  have hFQ : F = Q := Finset.pair_comm profile.y p
  have hCbound : ∀ i, Relation.ReflTransGen (Envy v X) profile.c i →
      ∀ ell ∈ T, value v i (T.erase ell) ≤ value v i (X i) := by
    intro i hi ell hell
    apply le_of_not_gt
    intro hguard
    exact hnoguard ⟨i, hi, ell, hell, hguard⟩
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hTQ, hTC, hQC⟩ := profile.fork_disjoint hXd
  have hTcard : T.card = 3 := profile.complementary_foreign_geometry.2.2.2.2.1
  have hCcard : (X profile.c).card = 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hAsub : X profile.a ⊆ T := Finset.subset_union_left
  have hQK : Q ⊆ profile.core := by simp [Q, ThreePairProfile.core]
  have hFK : F ⊆ profile.core := by simpa only [hFQ] using hQK
  have hQc : Q.card ≤ 2 := profile.fork_pair_card.le
  have hFc : F.card ≤ 2 := by simpa only [hFQ] using hQc
  have hpartition : T ∪ X profile.c ∪ F = profile.core := by
    rw [hFQ]
    calc
      T ∪ X profile.c ∪ Q = T ∪ Q ∪ X profile.c := by
        ext g
        simp only [Finset.mem_union]
        tauto
      _ = profile.core := profile.fork_partition
  have hDcard : ∀ ell ∈ T, (T.erase ell).card = 2 := by
    intro ell hell
    rw [Finset.card_erase_of_mem hell, hTcard]
  have htailB : ∀ ell ∈ T, value v profile.b (T.erase ell) ≤ value v profile.b F := by
    intro ell hell
    have hbound := target_residual_pair_lt_favourite v hv X hXd hXe hmax p profile
      hbSource hcSource q hq hactive hbefore profile.y hfavorite (T.erase ell)
      (Finset.erase_subset ell T) (hDcard ell hell).le
    exact hbound.le.trans (individual_le_pair_left v hnonneg profile.b profile.y p)
  have hcoreA : ∀ g ∈ profile.core, v profile.a g ≤ value v profile.a T := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans
      (value_mono v hnonneg profile.a hAsub)
  have hcoreF : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b F := by
    intro g hg
    exact (hfavorite g hg).trans (individual_le_pair_left v hnonneg profile.b profile.y p)
  have haccA : AcceptsThree v profile.a T T (X profile.c) F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.a T T (X profile.c) F
      hCcard.le hFc profile.pair_c_subset_core hFK
      (fun ell _ => value_mono v hnonneg profile.a (Finset.erase_subset ell T)) hcoreA
  have haccC : AcceptsThree v profile.c (X profile.c) T (X profile.c) F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.c (X profile.c) T (X profile.c) F
      hCcard.le hFc profile.pair_c_subset_core hFK (hCbound profile.c Relation.ReflTransGen.refl)
      (profile.core_individual_bound v hv hXd hXe hmax profile.c)
  have haccF : AcceptsThree v profile.b F T (X profile.c) F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.b F T (X profile.c) F
      hCcard.le hFc profile.pair_c_subset_core hFK htailB hcoreF
  let s := profile.swapBC
  have hK : s.core = profile.core := profile.core_swapBC_eq
  have hfavoriteS : ∀ g ∈ s.core, v s.c g ≤ v s.c profile.y := by
    intro g hg
    exact hfavorite g (by simpa only [hK] using hg)
  have hguardExclusive : ∀ i, i ≠ s.a → i ≠ s.b → i ≠ s.c →
      ∀ ell ∈ T, value v i (X i) < value v i (T.erase ell) →
      (¬ Relation.ReflTransGen (Envy v X) s.b i) ∧
      (¬ Relation.ReflTransGen (Envy v X) s.c i) := by
    intro i _ _ _ ell hell hguard
    constructor
    · intro hCi
      exact (not_lt_of_ge (hCbound i hCi ell hell)) hguard
    · intro hBi
      have hDold : T.erase ell ⊆ X profile.b ∪ X profile.a := by
        intro g hg
        have hgT := Finset.erase_subset ell T hg
        rcases Finset.mem_union.mp hgT with hgA | hgBeta
        · exact Finset.mem_union_right _ hgA
        · have hgb := Finset.mem_singleton.mp hgBeta
          subst g
          exact Finset.mem_union_left _ (by simp [profile.bundle_b])
      have hyNot : profile.y ∉ T.erase ell := by
        intro hyD
        exact Finset.disjoint_left.mp hTQ (Finset.erase_subset ell T hyD) (by simp)
      have hbound := regional_residual_pair_bound v hv X hXd hXe hmax p profile.swapAB hcSource
        q hq profile.y (by simp [ThreePairProfile.swapAB, profile.bundle_b])
        hactive i hBi (T.erase ell) hDold (hDcard ell hell).le hyNot
      exact (not_lt_of_ge hbound) hguard
  apply hnone
  apply foreign_favourite_menu_completion v hv X hXd hXe hmax p s
    haSource hcSource hbSource q hq T Q (X profile.c) (X profile.c) profile.y p
    hAsub hTcard hCcard (hpartition.trans hK.symm) hTC _ _
    (hQK.trans hK.symm.le) (profile.pair_c_subset_core.trans hK.symm.le)
    hQc hCcard.le hTQ hTC hQC hactive le_rfl le_rfl hbefore hfavoriteS
    haccA haccC haccF hguardExclusive
  · change Disjoint T F
    rw [hFQ]
    exact hTQ
  · change Disjoint (X profile.c) F
    rw [hFQ]
    exact hQC.symm

/-- The initial third-region guard prefers a pair consisting of one actual
origin good and the unused target-source good, and it is not target-reached. -/
theorem initial_complementary_guard_pair
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hbefore : q < profile.b)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ j, Relation.ReflTransGen (Envy v X) profile.c j ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.b j ∧
      ∃ z ∈ X profile.a, value v j (X j) < value v j {z, profile.beta} := by
  obtain ⟨j, hj, ell, hell, hguard⟩ := initial_complementary_deletion_guard v hv X hXd hXe hmax
    p profile haSource hbSource hcSource q hq hactive hbefore hfavorite hnone
  let D := profile.forkTriple.erase ell
  have hDT : D ⊆ profile.forkTriple := Finset.erase_subset ell profile.forkTriple
  have hTcard := profile.complementary_foreign_geometry.2.2.2.2.1
  have hDcard : D.card = 2 := by
    dsimp only [D]
    rw [Finset.card_erase_of_mem hell, hTcard]
  have hbetaD : profile.beta ∈ D := by
    by_contra hnot
    have hDA : D ⊆ X profile.a := by
      intro g hg
      rcases Finset.mem_union.mp (hDT hg) with hgA | hgBeta
      · exact hgA
      · exact (hnot ((Finset.mem_singleton.mp hgBeta) ▸ hg)).elim
    have hmono := value_mono v (positive_nonnegative v hv) j hDA
    have hAold := le_of_not_gt (haSource j)
    exact (not_lt_of_ge (hmono.trans hAold)) hguard
  have hnotBj : ¬ Relation.ReflTransGen (Envy v X) profile.b j := by
    intro hBj
    have hDold : D ⊆ X profile.b ∪ X profile.a := by
      intro g hg
      rcases Finset.mem_union.mp (hDT hg) with hgA | hgBeta
      · exact Finset.mem_union_right _ hgA
      · have hgb := Finset.mem_singleton.mp hgBeta
        subst g
        exact Finset.mem_union_left _ (by simp [profile.bundle_b])
    have hyD : profile.y ∉ D := by
      intro hy
      exact Finset.disjoint_left.mp (profile.fork_disjoint hXd).1 (hDT hy) (by simp)
    have hbound := regional_residual_pair_bound v hv X hXd hXe hmax p profile.swapAB hcSource
      q hq profile.y (by simp [ThreePairProfile.swapAB, profile.bundle_b]) hactive
      j hBj D hDold hDcard.le hyD
    exact (not_lt_of_ge hbound) hguard
  have hotherA : ∀ z, z ∈ D → z ≠ profile.beta → z ∈ X profile.a := by
    intro z hz hzb
    rcases Finset.mem_union.mp (hDT hz) with hzA | hzBeta
    · exact hzA
    · exact (hzb (Finset.mem_singleton.mp hzBeta)).elim
  obtain ⟨r, s, hrs, hD⟩ := Finset.card_eq_two.mp hDcard
  have hbCases : profile.beta = r ∨ profile.beta = s := by simpa only [hD,
    Finset.mem_insert, Finset.mem_singleton] using hbetaD
  refine ⟨j, hj, hnotBj, ?_⟩
  rcases hbCases with hbr | hbs
  · subst r
    refine ⟨s, hotherA s (by simp [hD]) hrs.symm, ?_⟩
    change value v j (X j) < value v j D at hguard
    rw [hD] at hguard
    simpa only [Finset.pair_comm] using hguard
  · subst s
    refine ⟨r, hotherA r (by simp [hD]) hrs, ?_⟩
    change value v j (X j) < value v j D at hguard
    simpa only [hD] using hguard

/-- Genericity lets the two origin goods be named so that the guard's
strictly preferred member is the good paired with beta. Both physical
label choices are exhibited, for subsequent relabeling of the profile. -/
theorem initial_complementary_guard_orientation
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hbefore : q < profile.b)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ j, Relation.ReflTransGen (Envy v X) profile.c j ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.b j ∧
      ((value v j (X j) < value v j {profile.x, profile.beta} ∧ v j profile.alpha < v j profile.x) ∨
       (value v j (X j) < value v j {profile.alpha, profile.beta} ∧ v j profile.x < v j profile.alpha)) := by
  obtain ⟨j, hj, hnotBj, z, hz, hguard⟩ := initial_complementary_guard_pair v hv X hXd hXe hmax
    p profile haSource hbSource hcSource q hq hactive hbefore hfavorite hnone
  have hxBeta : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have haBeta : profile.alpha ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have hzCases : z = profile.x ∨ z = profile.alpha := by simpa [profile.bundle_a] using hz
  have hxSum : value v j {profile.x, profile.beta} = v j profile.x + v j profile.beta := by
    simp [value, hxBeta]
  have haSum : value v j {profile.alpha, profile.beta} = v j profile.alpha + v j profile.beta := by
    simp [value, haBeta]
  refine ⟨j, hj, hnotBj, ?_⟩
  rcases lt_or_gt_of_ne (generic_individual_values_ne v hgeneric j profile.x profile.alpha
    profile.pair_a_ne) with hxa | hax
  · apply Or.inr
    refine ⟨?_, hxa⟩
    rcases hzCases with hzx | hza
    · subst z
      rw [hxSum] at hguard
      rw [haSum]
      linarith
    · subst z
      exact hguard
  · apply Or.inl
    refine ⟨?_, hax⟩
    rcases hzCases with hzx | hza
    · subst z
      exact hguard
    · subst z
      rw [haSum] at hguard
      rw [hxSum]
      linarith

end EFXExcessFour

#print axioms EFXExcessFour.initial_complementary_deletion_guard
#print axioms EFXExcessFour.initial_complementary_guard_orientation
