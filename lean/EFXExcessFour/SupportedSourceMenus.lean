module

public import EFXExcessFour.SupportedPrivateCompletion
public import EFXExcessFour.CutCompletion

/-!
# Source menus with a cut-safe triple

The source rows pass their actual deletion comparisons. If old nonsource
rows all pass too, the source menu is complete EFX. Otherwise a real old
singleton guard is obtained. The cut excludes its b ancestry, and absence
of a ancestry supplies a private c entry and a complete four-pair escape.
Thus any surviving guard is genuinely a-reached and not b-reached.
-/

@[expose] public section

namespace EFXExcessFour

theorem supported_source_menu_or_origin_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (A T : Finset Good) (hAcard : A.card = 2) (hTcard : T.card = 3)
    (hQA : Disjoint ({p, profile.y} : Finset Good) A)
    (hQT : Disjoint ({p, profile.y} : Finset Good) T) (hAT : Disjoint A T)
    (hpartition : A ∪ {p, profile.y} ∪ T = profile.core)
    (hAnonlosing : value v profile.a (X profile.a) ≤ value v profile.a A)
    (haccA : AcceptsThree v profile.a A A {p, profile.y} T)
    (haccB : AcceptsThree v profile.b {p, profile.y} A {p, profile.y} T)
    (haccC : AcceptsThree v profile.c T A {p, profile.y} T)
    (hcut : ∀ i, OriginalCutMember v X p profile q vertices i →
      ∀ g ∈ T, value v i (T.erase g) < priorityThreshold v X (profile.coreMaximum v) q i) :
    (∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) ∨
      ∃ t, (∃ w, Envy v X w t) ∧
        Relation.ReflTransGen (Envy v X) profile.a t ∧
        (¬ Relation.ReflTransGen (Envy v X) profile.b t) ∧
        ∃ g ∈ T, value v t (X t) < value v t (T.erase g) := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hAK : A ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hTK : T ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_right
  have hAsafe := profile.two_good_subset_safe_coreMaximum v hnonneg A hAK hAcard
  have hQsafe := profile.pair_safe_at_coreMaximum v hnonneg p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  by_cases hsafe : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      ∀ g ∈ T, value v i (T.erase g) ≤ value v i (X i)
  · left
    apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile A {p, profile.y} T
      hQA.symm hAT hQT hpartition haccA haccB haccC
    intro i hia hib hic S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact (hAsafe i g hg).trans (hcoreOld i)
    · exact (hQsafe i g hg).trans (hcoreOld i)
    · exact hsafe i hia hib hic g hg
  · push Not at hsafe
    obtain ⟨t, hta, htb, htc, g, hg, hpref⟩ := hsafe
    obtain ⟨z, htz⟩ := profile.singletons t hta htb htc
    have htIn := singleton_has_envier v hv X hXd hXe hmax p profile.free t z htz
    have htOutside : ¬ OriginalCutMember v X p profile q vertices t := by
      intro ht
      have hbound := (hcut t ht g hg).le.trans
        (priorityThreshold_le_old v X (profile.coreMaximum v) q hcoreOld t)
      exact (not_lt_of_ge hbound) hpref
    have hnotbt : ¬ Relation.ReflTransGen (Envy v X) profile.b t := by
      intro h
      exact htOutside (target_region_subset_original_cut v hv X hXd hXe hmax p profile
        ha hb hc q vertices path hactive hnotbq h)
    by_cases hat : Relation.ReflTransGen (Envy v X) profile.a t
    · exact Or.inr ⟨t, htIn, hat, hnotbt, g, hg, hpref⟩
    · left
      have hPsub : T.erase g ⊆ T := Finset.erase_subset g T
      have hPcard : (T.erase g).card = 2 := by
        rw [Finset.card_erase_of_mem hg, hTcard]
      exact supported_guard_direct_origin_completion v hv X hXd hXe hmax p profile ha hb hc
        q vertices path hactive hqb hfavourite t htIn hat hnotbt htOutside
        (T.erase g) A (hPsub.trans hTK) hAK hPcard hAcard
        (hQT.mono_right hPsub) hQA (hAT.symm.mono_left hPsub) hpref hAnonlosing

end EFXExcessFour

#print axioms EFXExcessFour.supported_source_menu_or_origin_guard
