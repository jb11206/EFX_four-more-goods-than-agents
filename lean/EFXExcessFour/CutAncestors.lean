module

public import EFXExcessFour.SharedOriginCut

/-!
# Preferred guards and the original ownership of their ancestors' goods

An old preferrer of a cut-bounded pair is outside the original cut. Old
ancestor closure then bounds its ancestors' actual old singleton goods.
In particular this proves the private-entry bound at the target source,
without assuming unchanged ownership on another source path.
-/

@[expose] public section

namespace EFXExcessFour

theorem original_pool_preferrer_outside
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (P : Finset Good) (hP : P ⊆ {profile.x, profile.alpha, profile.beta})
    (hPcard : P.card = 2) (j : Fin n)
    (hpref : value v j (X j) < value v j P) :
    ¬ OriginalCutMember v X p profile q vertices j := by
  intro hj
  obtain ⟨g, h, _hne, hpair⟩ := Finset.card_eq_two.mp hPcard
  subst P
  have hbound := (original_cut_pool_bounds v hv X hXd hXe hmax p profile hb hc
    q vertices path hactive j hj).2 g (hP (by simp)) h (hP (by simp))
  have hfloor := priorityThreshold_le_old v X (profile.coreMaximum v) q
    (profile.coreMaximum_le_old v hv hXd hXe hmax) j
  exact (not_lt_of_ge hfloor) (hpref.trans hbound)

/-- A pair from either three-good pool excludes its old preferrer from
the same original cut; the second pool is justified by the origin switch. -/
theorem shared_pool_preferrer_outside
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a q left)
    (pc : SimpleDirectedPath (Envy v X) profile.c q right)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (P : Finset Good) (hP : P ⊆ {profile.x, profile.alpha, profile.beta} ∨
      P ⊆ {profile.d, profile.e, profile.beta})
    (hPcard : P.card = 2) (j : Fin n)
    (hpref : value v j (X j) < value v j P) :
    ¬ OriginalCutMember v X p profile q left j := by
  rcases hP with hfirst | hsecond
  · exact original_pool_preferrer_outside v hv X hXd hXe hmax p profile hb hc
      q left pa hactive P hfirst hPcard j hpref
  · intro hj
    obtain ⟨g, h, _hne, hpair⟩ := Finset.card_eq_two.mp hPcard
    subst P
    have hbound := (shared_cut_second_pool_bounds v hv X hXd hXe hmax p profile
      ha hb hc q left right pa pc hactive j hj).2
        g (hsecond (by simp)) h (hsecond (by simp))
    have hfloor := priorityThreshold_le_old v X (profile.coreMaximum v) q
      (profile.coreMaximum_le_old v hv hXd hXe hmax) j
    exact (not_lt_of_ge hfloor) (hpref.trans hbound)

/-- A guard's old ancestors are excluded before any new assignment is
performed. Their singleton bounds therefore use original matching owners. -/
theorem original_guard_ancestor_cut_bound
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (j : Fin n) (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (entry : Fin n) (g : Good) (hentry : X entry = {g})
    (hancestor : Relation.ReflTransGen (Envy v X) entry j)
    (i : Fin n) (hi : OriginalCutMember v X p profile q vertices i) :
    v i g < priorityThreshold v X (profile.coreMaximum v) q i := by
  have hxβ : profile.x ≠ profile.beta := by
    have hd := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hd
    tauto
  have hjoutside := original_pool_preferrer_outside v hv X hXd hXe hmax p profile
    hb hc q vertices path hactive {profile.x, profile.beta}
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      (by simp [hxβ]) j hguard
  have hentryOutside := original_cut_ancestor_outside v hv X hXd hXe hmax p profile
    ha hb hc q vertices path hactive entry j hancestor hjoutside
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry g hentry
  exact outside_old_good_cut_bound v hv X hXd hXe hmax p profile hb hc
    q vertices path hactive entry hea heb hec hentryOutside g hentry i hi

/-- This contains the manuscript's private-c-entry-low conclusion. Only
the entry's physical old singleton and its path to the preferred guard are
needed: the stronger privacy inequalities are not assumed for this bound. -/
theorem original_guard_ancestor_good_low_at_target
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (entry : Fin n) (g : Good) (hentry : X entry = {g})
    (hancestor : Relation.ReflTransGen (Envy v X) entry j) :
    v profile.b g < v profile.b profile.y := by
  have hbU : OriginalCutMember v X p profile q vertices profile.b :=
    Relation.ReflTransGen.refl
  have hbound := original_guard_ancestor_cut_bound v hv X hXd hXe hmax p profile
    ha hb hc q vertices path hactive j hguard entry g hentry hancestor profile.b hbU
  have hmaximum : profile.coreMaximum v profile.b ≤ v profile.b profile.y :=
    (profile.coreMaximum_le_iff v profile.b _).mpr hfavourite
  have hthreshold : priorityThreshold v X (profile.coreMaximum v) q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge hqb.le]
  rw [hthreshold] at hbound
  exact hbound.trans_le hmaximum

end EFXExcessFour

#print axioms EFXExcessFour.shared_pool_preferrer_outside
#print axioms EFXExcessFour.original_guard_ancestor_good_low_at_target
