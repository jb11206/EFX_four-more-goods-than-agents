module

public import EFXExcessFour.SharedHolderTests

/-! The chosen larger C target bounds every residual pair at its fixed holder. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_holder_complement_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hrank : v data.s profile.e ≤ v data.s profile.d)
    (D : Finset Good) (hD : D ⊆ {profile.x, profile.alpha, profile.y, profile.beta, profile.e})
    (hcard : D.card = 2) : value v data.s D < value v data.s {p, profile.d} := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨_, hmaxP, hCold⟩ := shared_holder_pool_maximum v hv X hXd hXe hmax p profile data hnone
  obtain ⟨hy, ha, hx, _⟩ := shared_holder_target_dominance v hv X hXd hXe hmax p profile data hnone
  have hdP : v data.s profile.d < v data.s p := by
    have hdC := individual_le_pair_left v hnonneg data.s profile.d profile.e
    rw [profile.bundle_c] at hCold
    exact hdC.trans_lt hCold
  have hsCut := data.s_in_cut hv hXd hXe hmax hnone
  have hthreshold := (data.later_threshold hv hXd hXe hmax data.s hsCut
    (data.q_lt_s hv hXd hXe hmax hnone)).1
  have hbP : v data.s profile.beta < v data.s p := by
    have h := (original_cut_pool_bounds v hv X hXd hXe hmax p profile data.source_b data.source_c
      data.q data.anchorVertices data.anchorPath data.gain_q data.s hsCut).1 profile.beta (by simp)
    change v data.s profile.beta < data.threshold data.s at h
    simpa only [hthreshold, hmaxP] using h
  have hother (g : Good) (hg : g ∈ ({profile.x, profile.alpha, profile.y, profile.beta, profile.e} : Finset Good))
      (hgb : g ≠ profile.beta) : v data.s g ≤ v data.s profile.d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | h | rfl
    · exact hx.le
    · exact ha.le
    · exact hy.le
    · exact (hgb h).elim
    · exact hrank
  have hpd := profile.pool_pair_value v data.s profile.c profile.d (by simp [profile.bundle_c])
  obtain ⟨g, h, hgh, hpair⟩ := Finset.card_eq_two.mp hcard
  rw [hpair] at hD ⊢
  have hgD := hD (show g ∈ ({g, h} : Finset Good) by simp)
  have hhD := hD (show h ∈ ({g, h} : Finset Good) by simp)
  have hvalue : value v data.s {g, h} = v data.s g + v data.s h := by simp [value, hgh]
  rw [hpd, hvalue]
  by_cases hgb : g = profile.beta
  · subst g
    exact add_lt_add_of_lt_of_le hbP (hother h hhD hgh.symm)
  · by_cases hhb : h = profile.beta
    · subst h
      have hbound := add_lt_add_of_le_of_lt (hother g hgD hgb) hbP
      linarith
    · have hgBound := hother g hgD hgb
      have hhBound := hother h hhD hhb
      linarith

theorem shared_holder_residual_triple_deletions
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hrank : v data.s profile.e ≤ v data.s profile.d) :
    ∀ g ∈ ({profile.alpha, profile.y, profile.e} : Finset Good),
      value v data.s (({profile.alpha, profile.y, profile.e} : Finset Good).erase g) <
        value v data.s {p, profile.d} := by
  intro g hg
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hay : profile.alpha ≠ profile.y := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have hcard : ({profile.alpha, profile.y, profile.e} : Finset Good).card = 3 := by
    simp [hay, hae, hye]
  apply shared_holder_complement_pair_bound v hv X hXd hXe hmax p profile data hnone hrank
  · intro z hz
    have hzT := Finset.mem_of_mem_erase hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzT ⊢
    tauto
  · rw [Finset.card_erase_of_mem hg, hcard]

end EFXExcessFour

#print axioms EFXExcessFour.shared_holder_complement_pair_bound
#print axioms EFXExcessFour.shared_holder_residual_triple_deletions
