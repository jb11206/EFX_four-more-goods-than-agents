module

public import EFXExcessFour.TwoSupportedFinal
public import EFXExcessFour.ForeignFavouriteCases

/-!
# Old safety of the complementary triple under the source priority gate

The initial support is actual source or nonsource data. Every putative
second deletion guard supplies the second support, so the completed
two-pair theorem excludes it. Swapping the two goods of C handles the
other mixed deletion without changing the original allocation or sources.
-/

@[expose] public section

namespace EFXExcessFour

/-- The initial J transition is available before any second guard has
been selected. Its endpoint is either genuinely nonsource or actually c
with the explicit priority comparison needed by the source exchange. -/
theorem initial_guard_pair_transition
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n)
    (hsupport : (∃ w, Envy v X w j) ∨
      (j = profile.c ∧ (profile.a < profile.b ∨ profile.c < profile.b)))
    (hnotaj : ¬ Relation.ReflTransGen (Envy v X) profile.a j)
    (hnotbj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hpreferred : value v j (X j) < value v j {profile.x, profile.beta})
    (H : Finset Good) (hHcore : H ⊆ profile.core) (hHcard : H.card = 2)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H)
    (hJH : Disjoint ({profile.x, profile.beta} : Finset Good) H) :
    (∀ i, OriginalCutMember v X p profile q vertices i →
      value v i H < priorityThreshold v X (profile.coreMaximum v) q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k → value v k H ≤ value v k (X k)) := by
  obtain ⟨hJcore, hJcard, _hIcore, _hIcard, hQJ, _hQI, _hJI⟩ := profile.two_supported_geometry
  rcases hsupport with hNonsource | ⟨hSource, hpriority⟩
  · have hjOutside := original_pool_preferrer_outside v hv X hXd hXe hmax p profile hb hc
      q vertices path hactive {profile.x, profile.beta}
      (by intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢; tauto)
      hJcard j hpreferred
    exact supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
      q vertices path hactive hnotbq hqb hfavourite j hNonsource hnotaj hnotbj hjOutside
      {profile.x, profile.beta} H hJcore hHcore hJcard hHcard hQJ hQH hJH hpreferred
  · subst j
    exact source_supported_pair_transition v hv X hXd hXe hmax p profile ha hb hc
      q vertices path hactive hnotbq hfavourite hpriority
      {profile.x, profile.beta} H hJcore hHcore hJcard hHcard hQJ hQH hJH hpreferred

theorem supported_alphaD_old_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hsupport : (∃ w, Envy v X w j) ∨ j = profile.c)
    (hnotaj : ¬ Relation.ReflTransGen (Envy v X) profile.a j)
    (hnotbj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hpreferred : value v j (X j) < value v j {profile.x, profile.beta})
    (hpriority : profile.a < profile.b ∨ profile.c < profile.b) (k : Fin n) :
    value v k {profile.alpha, profile.d} ≤ value v k (X k) := by
  have hfirst : (∃ w, Envy v X w j) ∨
      (j = profile.c ∧ (profile.a < profile.b ∨ profile.c < profile.b)) :=
    hsupport.elim Or.inl (fun h => Or.inr ⟨h, hpriority⟩)
  obtain ⟨_hJcore, _hJcard, hIcore, hIcard, _hQJ, hQI, hJI⟩ := profile.two_supported_geometry
  have htransition := initial_guard_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
    q vertices path hactive hnotbq hqb hfavourite j hfirst hnotaj hnotbj hpreferred
    {profile.alpha, profile.d} hIcore hIcard hQI hJI
  by_contra hbad
  have hsecond : value v k (X k) < value v k {profile.alpha, profile.d} := lt_of_not_ge hbad
  have hka : k ≠ profile.a := by
    intro heq
    subst k
    exact (not_lt_of_ge (htransition.2 profile.a (Or.inl Relation.ReflTransGen.refl))) hsecond
  have hkb : k ≠ profile.b := by
    intro heq
    subst k
    exact (not_lt_of_ge (htransition.2 profile.b (Or.inr Relation.ReflTransGen.refl))) hsecond
  have hsecondSupport : (∃ w, Envy v X w k) ∨
      (k = profile.c ∧ (profile.a < profile.b ∨ profile.c < profile.b)) := by
    by_cases hkc : k = profile.c
    · exact Or.inr ⟨hkc, hpriority⟩
    · obtain ⟨z, hz⟩ := profile.singletons k hka hkb hkc
      exact Or.inl (singleton_has_envier v hv X hXd hXe hmax p profile.free k z hz)
  let cfg : TwoSupportedConfiguration v X p profile := {
    q := q
    vertices := vertices
    anchor_path := path
    anchor_gain := hactive
    anchor_not_b := hnotbq
    anchor_before_b := hqb
    target_favourite := hfavourite
    j := j
    first_support := hfirst
    first_not_a := hnotaj
    first_not_b := hnotbj
    first_preference := hpreferred
    t := k
    second_support := hsecondSupport
    second_preference := hsecond }
  exact two_supported_pairs_impossible v hv X hXd hXe hmax hnone p profile ha hb hc cfg

/-- Both mixed deletions of C plus alpha are old-unpreferred, including
at source c itself; the old C deletion is covered by source nonenvy. -/
theorem supported_complement_old_safe
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hsupport : (∃ w, Envy v X w j) ∨ j = profile.c)
    (hnotaj : ¬ Relation.ReflTransGen (Envy v X) profile.a j)
    (hnotbj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hpreferred : value v j (X j) < value v j {profile.x, profile.beta})
    (hpriority : profile.a < profile.b ∨ profile.c < profile.b) :
    DeletionSafe v (fun i => value v i (X i)) {profile.alpha, profile.d, profile.e} := by
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hαD : profile.alpha ≠ profile.d := by tauto
  have hαE : profile.alpha ≠ profile.e := by tauto
  have hswapFavourite : ∀ g ∈ profile.swapWithinC.core,
      v profile.swapWithinC.b g ≤ v profile.swapWithinC.b profile.swapWithinC.y := by
    intro g hg
    rw [profile.core_swapWithinC_eq] at hg
    exact hfavourite g hg
  intro i
  have hD := supported_alphaD_old_bound v hv X hXd hXe hmax hnone p profile ha hb hc
    q vertices path hactive hnotbq hqb hfavourite j hsupport hnotaj hnotbj hpreferred hpriority i
  have hE := supported_alphaD_old_bound v hv X hXd hXe hmax hnone p profile.swapWithinC ha hb hc
    q vertices path hactive hnotbq hqb hswapFavourite j hsupport hnotaj hnotbj hpreferred hpriority i
  change value v i {profile.alpha, profile.e} ≤ value v i (X i) at hE
  have hC : value v i {profile.d, profile.e} ≤ value v i (X i) := by
    rw [← profile.bundle_c]
    exact le_of_not_gt (hc i)
  exact triple_deletion_bound_at_observer v i profile.alpha profile.d profile.e _
    hαD hαE profile.pair_c_ne hD hE hC

end EFXExcessFour

#print axioms EFXExcessFour.initial_guard_pair_transition
#print axioms EFXExcessFour.supported_alphaD_old_bound
#print axioms EFXExcessFour.supported_complement_old_safe
