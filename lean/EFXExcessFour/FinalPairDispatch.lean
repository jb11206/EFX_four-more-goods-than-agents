module

public import EFXExcessFour.FinalTwoPaths
public import EFXExcessFour.SharedCRegionBounds
public import EFXExcessFour.SharedOppositePaths

/-!
# Exhausting the two final physical pair labels

The r-side labels are derived from the original two cuts and the proved
old residual triple bounds. The h-side labels follow from the separately
proved two supported e-pair exclusions and source-region bounds. Retention
of the original maximizing pair identifies which final endpoint carries
its best-pair certificate before the two-path contradiction is applied.
-/

@[expose] public section

namespace EFXExcessFour

theorem two_elements_of_five_cases
    {Good : Type*} [DecidableEq Good]
    (x a y b e : Good) (P : Finset Good)
    (hP : P ⊆ {x, a, y, b, e}) (hcard : P.card = 2) :
    P = {x, a} ∨ P = {x, y} ∨ P = {x, b} ∨ P = {x, e} ∨
      P = {a, y} ∨ P = {a, b} ∨ P = {a, e} ∨ P = {y, b} ∨ P = {y, e} ∨ P = {b, e} := by
  obtain ⟨g, h, hgh, rfl⟩ := Finset.card_eq_two.mp hcard
  have hg := hP (show g ∈ ({g, h} : Finset Good) by simp)
  have hh := hP (show h ∈ ({g, h} : Finset Good) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg hh
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact (hgh rfl).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl (Finset.pair_comm _ _)
  · exact (hgh rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inl (Finset.pair_comm _ _))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))))
  · exact (hgh rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _))))))))
  · exact (hgh rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Finset.pair_comm _ _))))))))))
  · exact (hgh rfl).elim

/-- The two allowed r-side pairs are obtained from all ten physical
two-good subsets. In particular beta+e uses the actual shared-q cut. -/
theorem final_r_preferred_pair_labels
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hcq : Relation.ReflTransGen (Envy v X) profile.c data.q)
    (i : Fin n) (hi : data.RSupported i)
    (P : Finset Good) (hP : P ⊆ data.matchingCore) (hcard : P.card = 2)
    (hgain : value v i (X i) < value v i P) :
    P = {profile.x, profile.y} ∨ P = {profile.x, profile.e} := by
  have hiCut := data.r_descendant_in_cut hv hXd hXe hmax hnone i hi
  have hthreshold := priorityThreshold_le_old v X (profile.coreMaximum v) data.q
    (profile.coreMaximum_le_old v hv hXd hXe hmax) i
  have hfirst := (original_cut_pool_bounds v hv X hXd hXe hmax p profile
    data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q i hiCut).2
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hcq
  have hsecond := (shared_cut_second_pool_bounds v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices right
    data.anchorPath pc data.gain_q i hiCut).2
  have hA : value v i {profile.x, profile.alpha} ≤ value v i (X i) := by
    rw [← profile.bundle_a]
    exact le_of_not_gt (data.source_a i)
  have hB : value v i {profile.y, profile.beta} ≤ value v i (X i) := by
    rw [← profile.bundle_b]
    exact le_of_not_gt (data.source_b i)
  have hlabels := two_elements_of_five_cases profile.x profile.alpha profile.y profile.beta profile.e
    P (by simpa only [data.matchingCore_eq] using hP) hcard
  rcases hlabels with h | h | h | h | h | h | h | h | h | h
  · rw [h] at hgain
    exact (not_lt_of_ge hA hgain).elim
  · exact Or.inl h
  · rw [h] at hgain
    exact (not_lt_of_ge ((hfirst profile.x (by simp) profile.beta (by simp)).le.trans hthreshold) hgain).elim
  · exact Or.inr h
  · rw [h] at hgain
    exact (not_lt_of_ge (shared_r_alpha_y_bound v hv X hXd hXe hmax p profile data hnone i hi) hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge ((hfirst profile.alpha (by simp) profile.beta (by simp)).le.trans hthreshold) hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge (shared_r_alpha_e_bound v hv X hXd hXe hmax p profile data hnone i hi) hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge hB hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge (shared_r_y_e_bound v hv X hXd hXe hmax p profile data hnone i hi) hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge ((hsecond profile.beta (by simp) profile.e (by simp)).le.trans hthreshold) hgain).elim

/-- The h-label consequence from its two remaining e-pair exclusions and
the full c-region no-switch bound. A and B are excluded by actual old
source nonenvy; alpha+e has its separately proved regional bound. -/
theorem final_h_preferred_pair_labels
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hHye : ∀ k, Relation.ReflTransGen (Envy v X) data.entryH k →
      value v k {profile.y, profile.e} ≤ value v k (X k))
    (hHbe : ∀ k, Relation.ReflTransGen (Envy v X) data.entryH k →
      value v k {profile.beta, profile.e} ≤ value v k (X k))
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) data.entryH i)
    (P : Finset Good) (hP : P ⊆ data.matchingCore) (hcard : P.card = 2)
    (hgain : value v i (X i) < value v i P) :
    P = {profile.x, profile.y} ∨ P = {profile.x, profile.beta} ∨
      P = {profile.alpha, profile.y} ∨ P = {profile.alpha, profile.beta} := by
  have hiC := data.h_supported_c_reached i hi
  have hA : value v i {profile.x, profile.alpha} ≤ value v i (X i) := by
    rw [← profile.bundle_a]
    exact le_of_not_gt (data.source_a i)
  have hB : value v i {profile.y, profile.beta} ≤ value v i (X i) := by
    rw [← profile.bundle_b]
    exact le_of_not_gt (data.source_b i)
  have hlabels := two_elements_of_five_cases profile.x profile.alpha profile.y profile.beta profile.e
    P (by simpa only [data.matchingCore_eq] using hP) hcard
  rcases hlabels with h | h | h | h | h | h | h | h | h | h
  · rw [h] at hgain
    exact (not_lt_of_ge hA hgain).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [h] at hgain
    exact (not_lt_of_ge (shared_c_x_e_bound v hv X hXd hXe hmax p profile data i hiC) hgain).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · rw [h] at hgain
    exact (not_lt_of_ge (shared_c_alpha_e_bound v hv X hXd hXe hmax p profile data i hiC) hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge hB hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge (hHye i hi) hgain).elim
  · rw [h] at hgain
    exact (not_lt_of_ge (hHbe i hi) hgain).elim

set_option maxHeartbeats 1000000 in
/-- Dispatch the two actual endpoints after capture and path splicing.
The original maximizing pair is physically retained at one of them; its
old c ancestry rules out the r endpoint when that endpoint holds x+e. -/
theorem final_two_pair_dispatch
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hcq : Relation.ReflTransGen (Envy v X) profile.c data.q)
    (hHye : ∀ k, Relation.ReflTransGen (Envy v X) data.entryH k →
      value v k {profile.y, profile.e} ≤ value v k (X k))
    (hHbe : ∀ k, Relation.ReflTransGen (Envy v X) data.entryH k →
      value v k {profile.beta, profile.e} ≤ value v k (X k))
    (i j : Fin n) (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) data.entryR i left)
    (ph : SimpleDirectedPath (Envy v X) data.entryH j right)
    (hpaths : ∀ k, k ∈ left → k ∈ right → False)
    (R H : Finset Good) (hR : R ⊆ data.matchingCore) (hH : H ⊆ data.matchingCore)
    (hRc : R.card = 2) (hHc : H.card = 2) (hdisjoint : Disjoint R H)
    (hgainR : value v i (X i) < value v i R) (hgainH : value v j (X j) < value v j H)
    (original : Fin n) (P : Finset Good)
    (hOriginalSupport : Relation.ReflTransGen (Envy v X) data.entryH original)
    (hretained : (original = i ∧ P = R) ∨ (original = j ∧ P = H))
    (hbefore : profile.b < original) (hbest : BestPairWithin v original data.matchingCore P) : False := by
  have hRlabels := final_r_preferred_pair_labels v hv X hXd hXe hmax p profile data hnone hcq
    i pr.reachable R hR hRc hgainR
  have hHlabels := final_h_preferred_pair_labels v hv X hXd hXe hmax p profile data hHye hHbe
    j ph.reachable H hH hHc hgainH
  rcases hRlabels with hRxy | hRxe
  · have hHab : H = {profile.alpha, profile.beta} := by
      rcases hHlabels with hxy | hxb | hay | hab
      · exact (Finset.disjoint_left.mp hdisjoint
          (show profile.x ∈ R by rw [hRxy]; simp)
          (show profile.x ∈ H by rw [hxy]; simp)).elim
      · exact (Finset.disjoint_left.mp hdisjoint
          (show profile.x ∈ R by rw [hRxy]; simp)
          (show profile.x ∈ H by rw [hxb]; simp)).elim
      · exact (Finset.disjoint_left.mp hdisjoint
          (show profile.y ∈ R by rw [hRxy]; simp)
          (show profile.y ∈ H by rw [hay]; simp)).elim
      · exact hab
    apply hnone
    exact final_two_paths_xy_completion v hv X hXd hXe hmax p profile data hnone
      i j left right pr ph hpaths (by simpa only [hRxy] using hgainR)
      (by simpa only [hHab] using hgainH)
  · have hOriginalNe : original ≠ i := by
      intro heq
      have hC : Relation.ReflTransGen (Envy v X) profile.c i := by
        rw [← heq]
        exact data.h_supported_c_reached original hOriginalSupport
      exact not_lt_of_ge (shared_c_x_e_bound v hv X hXd hXe hmax p profile data i hC)
        (by simpa only [hRxe] using hgainR)
    obtain ⟨hOriginalJ, hPH⟩ : original = j ∧ P = H := by
      rcases hretained with h | h
      · exact (hOriginalNe h.1).elim
      · exact h
    have hHshape : H = {profile.alpha, profile.y} ∨ H = {profile.alpha, profile.beta} := by
      rcases hHlabels with hxy | hxb | hay | hab
      · exact (Finset.disjoint_left.mp hdisjoint
          (show profile.x ∈ R by rw [hRxe]; simp)
          (show profile.x ∈ H by rw [hxy]; simp)).elim
      · exact (Finset.disjoint_left.mp hdisjoint
          (show profile.x ∈ R by rw [hRxe]; simp)
          (show profile.x ∈ H by rw [hxb]; simp)).elim
      · exact Or.inl hay
      · exact Or.inr hab
    exact final_two_paths_contradiction v hv X hXd hXe hmax p profile data hnone
      i j left right pr ph hpaths (by simpa only [hOriginalJ] using hbefore)
      (by simpa only [hRxe] using hgainR) H hHshape
      (by simpa only [hOriginalJ, hPH] using hbest)

end EFXExcessFour

#print axioms EFXExcessFour.final_r_preferred_pair_labels
#print axioms EFXExcessFour.final_h_preferred_pair_labels
#print axioms EFXExcessFour.final_two_pair_dispatch
