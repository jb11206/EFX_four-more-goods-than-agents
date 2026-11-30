module

public import EFXExcessFour.SupportedCuts

/-!
# Accepted cut pairs exclude old guards of a disjoint triple

The triple's cut and a/b regional bounds force any remaining old guard to
be a genuine nonsource with exclusive c ancestry. Its actual private-entry
transition then contradicts the accepted disjoint cut pair. This proves
old safety at every row except the third source.
-/

@[expose] public section

namespace EFXExcessFour

theorem cut_triple_old_safe_except_third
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
    (T R : Finset Good) (hTcore : T ⊆ profile.core) (hRcore : R ⊆ profile.core)
    (hTcard : T.card = 3) (hRcard : R.card = 2)
    (hQT : Disjoint ({p, profile.y} : Finset Good) T)
    (hQR : Disjoint ({p, profile.y} : Finset Good) R) (hTR : Disjoint T R)
    (hcut : ∀ i, OriginalCutMember v X p profile q vertices i →
      ∀ g ∈ T, value v i (T.erase g) < priorityThreshold v X (profile.coreMaximum v) q i)
    (hregions : ∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k →
      ∀ g ∈ T, value v k (T.erase g) ≤ value v k (X k))
    (sink : Fin n) (hsink : OriginalCutMember v X p profile q vertices sink)
    (haccepted : priorityThreshold v X (profile.coreMaximum v) q sink ≤ value v sink R) :
    ∀ k, k ≠ profile.c → ∀ g ∈ T, value v k (T.erase g) ≤ value v k (X k) := by
  classical
  intro k hkc g hg
  by_contra hbad
  have hpref : value v k (X k) < value v k (T.erase g) := lt_of_not_ge hbad
  have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a k := by
    intro h
    exact (not_lt_of_ge (hregions k (Or.inl h) g hg)) hpref
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b k := by
    intro h
    exact (not_lt_of_ge (hregions k (Or.inr h) g hg)) hpref
  have hka : k ≠ profile.a := by
    intro h
    subst k
    exact hnotA Relation.ReflTransGen.refl
  have hkb : k ≠ profile.b := by
    intro h
    subst k
    exact hnotB Relation.ReflTransGen.refl
  obtain ⟨z, hz⟩ := profile.singletons k hka hkb hkc
  have hIn := singleton_has_envier v hv X hXd hXe hmax p profile.free k z hz
  have houtside : ¬ OriginalCutMember v X p profile q vertices k := by
    intro hk
    have hbound := (hcut k hk g hg).le.trans (priorityThreshold_le_old v X
      (profile.coreMaximum v) q (profile.coreMaximum_le_old v hv hXd hXe hmax) k)
    exact (not_lt_of_ge hbound) hpref
  have hpairCard : (T.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, hTcard]
  have hpairSub : T.erase g ⊆ T := Finset.erase_subset g T
  have htransition := supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
    q vertices path hactive hnotbq hqb hfavourite k hIn hnotA hnotB houtside
    (T.erase g) R (hpairSub.trans hTcore) hRcore hpairCard hRcard
    (hQT.mono_right hpairSub) hQR (hTR.mono_left hpairSub) hpref
  exact (not_lt_of_ge haccepted) (htransition.1 sink hsink)

/-- The same old-safety conclusion follows from an actual preferred
disjoint pair in the a/b region, using the regional half of the supported
transition instead of its cut half. -/
theorem regional_pair_triple_old_safe_except_third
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
    (T R : Finset Good) (hTcore : T ⊆ profile.core) (hRcore : R ⊆ profile.core)
    (hTcard : T.card = 3) (hRcard : R.card = 2)
    (hQT : Disjoint ({p, profile.y} : Finset Good) T)
    (hQR : Disjoint ({p, profile.y} : Finset Good) R) (hTR : Disjoint T R)
    (hcut : ∀ i, OriginalCutMember v X p profile q vertices i →
      ∀ g ∈ T, value v i (T.erase g) < priorityThreshold v X (profile.coreMaximum v) q i)
    (hregions : ∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k →
      ∀ g ∈ T, value v k (T.erase g) ≤ value v k (X k))
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w ∨
      Relation.ReflTransGen (Envy v X) profile.b w)
    (hpreferredR : value v w (X w) < value v w R) :
    ∀ k, k ≠ profile.c → ∀ g ∈ T, value v k (T.erase g) ≤ value v k (X k) := by
  classical
  intro k hkc g hg
  by_contra hbad
  have hpref : value v k (X k) < value v k (T.erase g) := lt_of_not_ge hbad
  have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a k := by
    intro h
    exact (not_lt_of_ge (hregions k (Or.inl h) g hg)) hpref
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b k := by
    intro h
    exact (not_lt_of_ge (hregions k (Or.inr h) g hg)) hpref
  have hka : k ≠ profile.a := by
    intro h
    subst k
    exact hnotA Relation.ReflTransGen.refl
  have hkb : k ≠ profile.b := by
    intro h
    subst k
    exact hnotB Relation.ReflTransGen.refl
  obtain ⟨z, hz⟩ := profile.singletons k hka hkb hkc
  have hIn := singleton_has_envier v hv X hXd hXe hmax p profile.free k z hz
  have houtside : ¬ OriginalCutMember v X p profile q vertices k := by
    intro hk
    have hbound := (hcut k hk g hg).le.trans (priorityThreshold_le_old v X
      (profile.coreMaximum v) q (profile.coreMaximum_le_old v hv hXd hXe hmax) k)
    exact (not_lt_of_ge hbound) hpref
  have hpairCard : (T.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, hTcard]
  have hpairSub : T.erase g ⊆ T := Finset.erase_subset g T
  have htransition := supported_pair_transition v hv X hXd hXe hmax hnone p profile ha hb hc
    q vertices path hactive hnotbq hqb hfavourite k hIn hnotA hnotB houtside
    (T.erase g) R (hpairSub.trans hTcore) hRcore hpairCard hRcard
    (hQT.mono_right hpairSub) hQR (hTR.mono_left hpairSub) hpref
  exact (not_lt_of_ge (htransition.2 w hw)) hpreferredR

end EFXExcessFour

#print axioms EFXExcessFour.cut_triple_old_safe_except_third
#print axioms EFXExcessFour.regional_pair_triple_old_safe_except_third
