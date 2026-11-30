module

public import EFXExcessFour.CutCompletion

/-!
# Actual acceptance of the pair/triple guard menu

Rejecting both possible origin assignments forces the remaining pair's
individual y above the whole pair and the whole triple. This is derived
from the actual deletion tests, not from a preselected favourite.
-/

@[expose] public section

namespace EFXExcessFour

theorem rejected_pair_triple_menu_dominance
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (x beta p y : Good) (T : Finset Good)
    (hbeta : v i beta ≤ value v i T) (hp : v i p ≤ value v i T)
    (hrejectPair : ¬ AcceptsThree v i {x, beta} {x, beta} {p, y} T)
    (hrejectTriple : ¬ AcceptsThree v i T {x, beta} {p, y} T) :
    max (value v i {x, beta}) (value v i T) < v i y := by
  have hselfT : ∀ g ∈ T, value v i (T.erase g) ≤ value v i T :=
    fun g _ => value_mono v hv i (Finset.erase_subset g T)
  have hselfJ : ∀ g ∈ ({x, beta} : Finset Good),
      value v i (({x, beta} : Finset Good).erase g) ≤ value v i {x, beta} :=
    fun g _ => value_mono v hv i (Finset.erase_subset g {x, beta})
  have hJaccept : value v i T ≤ value v i {x, beta} → v i y ≤ value v i {x, beta} →
      AcceptsThree v i {x, beta} {x, beta} {p, y} T := by
    intro hTJ hyJ S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact hselfJ g hg
    · exact pair_deletion_bound_at_observer v i p y _ (value_nonnegative v hv i {x, beta})
        (hp.trans hTJ) hyJ g hg
    · exact (hselfT g hg).trans hTJ
  have hTmax : value v i T < max (v i x) (v i y) := by
    by_contra hbad
    have hbound := le_of_not_gt hbad
    apply hrejectTriple
    intro S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact pair_deletion_bound_at_observer v i x beta _ (value_nonnegative v hv i T)
        ((le_max_left _ _).trans hbound) hbeta g hg
    · exact pair_deletion_bound_at_observer v i p y _ (value_nonnegative v hv i T)
        hp ((le_max_right _ _).trans hbound) g hg
    · exact hselfT g hg
  have hxy : v i x < v i y := by
    by_contra hbad
    have hyx := le_of_not_gt hbad
    have hTx : value v i T < v i x := by simpa only [max_eq_left hyx] using hTmax
    have hxJ := individual_le_pair_left v hv i x beta
    exact hrejectPair (hJaccept (hTx.le.trans hxJ) (hyx.trans hxJ))
  have hTy : value v i T < v i y := by simpa only [max_eq_right hxy.le] using hTmax
  have hJy : value v i {x, beta} < v i y := by
    by_contra hbad
    have hyJ := le_of_not_gt hbad
    exact hrejectPair (hJaccept (hTy.le.trans hyJ) hyJ)
  exact max_lt_iff.mpr ⟨hJy, hTy⟩

/-- Source pool-bottom and beta below alpha supply the two individual
tests needed by the abstract menu dichotomy. The resulting y is the
actual maximum over all seven core goods. -/
theorem rejected_guard_menu_global_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbeta : v profile.a profile.beta < v profile.a profile.alpha)
    (hrejectPair : ¬ AcceptsThree v profile.a {profile.x, profile.beta}
      {profile.x, profile.beta} {p, profile.y} {profile.alpha, profile.d, profile.e})
    (hrejectTriple : ¬ AcceptsThree v profile.a {profile.alpha, profile.d, profile.e}
      {profile.x, profile.beta} {p, profile.y} {profile.alpha, profile.d, profile.e}) :
    profile.coreMaximum v profile.a = v profile.a profile.y ∧
      max (value v profile.a {profile.x, profile.beta})
        (value v profile.a {profile.alpha, profile.d, profile.e}) < v profile.a profile.y := by
  let J : Finset Good := {profile.x, profile.beta}
  let T : Finset Good := {profile.alpha, profile.d, profile.e}
  have hnonneg := positive_nonnegative v hv
  have hαT : v profile.a profile.alpha ≤ value v profile.a T := by
    simpa only [value_singleton] using value_mono v hnonneg profile.a
      (show ({profile.alpha} : Finset Good) ⊆ T by simp [T])
  have hpα := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.a
    profile.x profile.alpha profile.pair_a_ne profile.bundle_a
  have hdominant := rejected_pair_triple_menu_dominance v hnonneg profile.a profile.x
    profile.beta p profile.y T (hbeta.le.trans hαT) (hpα.trans hαT) hrejectPair hrejectTriple
  have hJy : value v profile.a J < v profile.a profile.y := (max_lt_iff.mp hdominant).1
  have hTy : value v profile.a T < v profile.a profile.y := (max_lt_iff.mp hdominant).2
  have hJindividual : ∀ g ∈ J, v profile.a g ≤ v profile.a profile.y := by
    intro g hg
    have h := value_mono v hnonneg profile.a (Finset.singleton_subset_iff.mpr hg)
    rw [value_singleton] at h
    exact h.trans hJy.le
  have hTindividual : ∀ g ∈ T, v profile.a g ≤ v profile.a profile.y := by
    intro g hg
    have h := value_mono v hnonneg profile.a (Finset.singleton_subset_iff.mpr hg)
    rw [value_singleton] at h
    exact h.trans hTy.le
  have hcoreY : profile.coreMaximum v profile.a ≤ v profile.a profile.y := by
    apply (profile.coreMaximum_le_iff v profile.a _).mpr
    intro g hg
    have hcases : g = p ∨ g = profile.y ∨ g ∈ J ∨ g ∈ T := by
      simp only [J, T, ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      tauto
    rcases hcases with rfl | rfl | hJ | hT
    · exact (hpα.trans hαT).trans hTy.le
    · exact le_rfl
    · exact hJindividual g hJ
    · exact hTindividual g hT
  exact ⟨le_antisymm hcoreY
    (profile.individual_le_coreMaximum v profile.a profile.y (by simp [ThreePairProfile.core])),
    hdominant⟩

end EFXExcessFour

#print axioms EFXExcessFour.rejected_pair_triple_menu_dominance
#print axioms EFXExcessFour.rejected_guard_menu_global_favourite
