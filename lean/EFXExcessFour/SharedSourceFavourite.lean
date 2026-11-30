module

public import EFXExcessFour.SharedPriorities
public import EFXExcessFour.SharedCRegionBounds
public import EFXExcessFour.SharedOppositeTests
public import EFXExcessFour.SourceCutPacking

/-! A favourite at d strengthens the same original alternating cut. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_d_favourite_four_good_cut
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hfavourite : v profile.c profile.d = profile.coreMaximum v profile.c)
    (i : Fin n) (hi : data.InCut i) (D : Finset Good)
    (hD : D ⊆ {profile.x, profile.alpha, profile.beta, profile.e}) (hcard : D.card ≤ 2) :
    value v i D < data.threshold i := by
  apply lt_of_not_ge
  intro haccepted
  have hnonneg := positive_nonnegative v hv
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hDcore : D ⊆ profile.core := by
    intro g hg
    have hmem := hD hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    tauto
  have hQFour : Disjoint ({p, profile.y} : Finset Good)
      {profile.x, profile.alpha, profile.beta, profile.e} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hdFour : Disjoint ({profile.d} : Finset Good)
      {profile.x, profile.alpha, profile.beta, profile.e} := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hQd : Disjoint ({p, profile.y} : Finset Good) {profile.d} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_singleton]
    aesop
  have hsafeD : DeletionSafe v (profile.coreMaximum v) D := by
    intro k g hg
    exact deletion_bound_card_le_two v k D _ (profile.coreMaximum_nonnegative v hnonneg k)
      hcard (fun f hf => profile.individual_le_coreMaximum v k f (hDcore hf)) g hg
  have hqc := data.q_before_b.trans (shared_source_priority v hv X hXd hXe hmax p profile data).2
  have hbound := original_cut_third_source_packing v hv X hXd hXe hmax p profile
    data.source_a data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q hqc
    {profile.d} D (by simp [ThreePairProfile.core]) hDcore hQd
    (hQFour.mono_right hD) (hdFour.mono_right hD)
    (singleton_safe v _ (profile.coreMaximum_nonnegative v hnonneg) profile.d)
    hsafeD i hi haccepted
  have hbad : profile.coreMaximum v profile.c < profile.coreMaximum v profile.c := by
    simpa only [value_singleton, hfavourite] using hbound
  exact lt_irrefl _ hbad

theorem shared_c_favourite_after_d_exclusion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hnotD : v profile.c profile.d ≠ profile.coreMaximum v profile.c) :
    (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.beta) ∨
      (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.e) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hxe : profile.x ≠ profile.e := by tauto
  have hae : profile.alpha ≠ profile.e := by tauto
  have hye : profile.y ≠ profile.e := by tauto
  have hde := profile.pair_c_ne
  have hxD : v profile.c profile.x ≤ v profile.c profile.d := by
    have h := shared_c_x_e_bound v hv X hXd hXe hmax p profile data profile.c Relation.ReflTransGen.refl
    simp only [profile.bundle_c] at h
    simp [value, hxe, hde] at h
    linarith
  have hthreshold : max (profile.coreMaximum v profile.c) (v profile.c data.r) ≤
      value v profile.c (X profile.c) := max_le
    (profile.coreMaximum_le_old v hv hXd hXe hmax profile.c)
    (data.private_r profile.c profile.ac.symm)
  have hyD : v profile.c profile.y < v profile.c profile.d := by
    have h := (shared_original_triple_source_test v hv X hXd hXe hmax p profile data hnone
      {profile.y, profile.e} (by intro g hg; exact Finset.mem_insert_of_mem hg)
      (by simp [hye])).trans_le hthreshold
    simp only [profile.bundle_c] at h
    simp [value, hye, hde] at h
    linarith
  have haD : v profile.c profile.alpha < v profile.c profile.d := by
    have h := (shared_original_triple_source_test v hv X hXd hXe hmax p profile data hnone
      {profile.alpha, profile.e} (by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
        tauto) (by simp [hae])).trans_le hthreshold
    simp only [profile.bundle_c] at h
    simp [value, hae, hde] at h
    linarith
  have hpD : v profile.c p ≤ v profile.c profile.d :=
    pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.c
      profile.e profile.d hde.symm (by simpa only [Finset.pair_comm] using profile.bundle_c)
  have hdMax := profile.individual_le_coreMaximum v profile.c profile.d (by simp [ThreePairProfile.core])
  have hdStrict : v profile.c profile.d < profile.coreMaximum v profile.c := lt_of_le_of_ne hdMax hnotD
  have hmax : profile.coreMaximum v profile.c = max (v profile.c profile.beta) (v profile.c profile.e) := by
    apply le_antisymm
    · by_contra hbad
      have hsmall := lt_of_not_ge hbad
      have hb := (le_max_left (v profile.c profile.beta) (v profile.c profile.e)).trans_lt hsmall
      have he := (le_max_right (v profile.c profile.beta) (v profile.c profile.e)).trans_lt hsmall
      have hself : profile.coreMaximum v profile.c < profile.coreMaximum v profile.c :=
        max_lt_iff.mpr ⟨hpD.trans_lt hdStrict, max_lt_iff.mpr ⟨hxD.trans_lt hdStrict,
          max_lt_iff.mpr ⟨haD.trans hdStrict, max_lt_iff.mpr ⟨hyD.trans hdStrict,
            max_lt_iff.mpr ⟨hb, max_lt_iff.mpr ⟨hdStrict, he⟩⟩⟩⟩⟩⟩
      exact lt_irrefl _ hself
    · exact max_le
        (profile.individual_le_coreMaximum v profile.c profile.beta (by simp [ThreePairProfile.core]))
        (profile.individual_le_coreMaximum v profile.c profile.e (by simp [ThreePairProfile.core]))
  by_cases hbe : v profile.c profile.e ≤ v profile.c profile.beta
  · left
    apply (profile.coreMaximum_le_iff v profile.c _).mp
    rw [hmax, max_eq_left hbe]
  · right
    apply (profile.coreMaximum_le_iff v profile.c _).mp
    rw [hmax, max_eq_right (le_of_not_ge hbe)]

end EFXExcessFour

#print axioms EFXExcessFour.shared_d_favourite_four_good_cut
#print axioms EFXExcessFour.shared_c_favourite_after_d_exclusion
