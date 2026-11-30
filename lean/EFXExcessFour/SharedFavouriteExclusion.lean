module

public import EFXExcessFour.SharedSupportedKernel
public import EFXExcessFour.SharedSourceFavourite
public import EFXExcessFour.SharedGuardClassification

/-!
# The third source's favourite after the supported-pair kernel

A favourite at d strengthens the actual original alternating cut to
four goods. The actual h-supported alpha/y guard then leaves x/beta/e
as a residual triple satisfying every premise of the proved matching
kernel. Thus d is excluded, and the prior source tests leave beta or e.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 600000 in
theorem shared_d_not_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    v profile.c profile.d ≠ profile.coreMaximum v profile.c := by
  intro hfavourite
  have hnonneg := positive_nonnegative v hv
  obtain ⟨t, ht, hgain⟩ := exists_shared_y_alpha_guard_of_y_e_bound
    v hv X hXd hXe hmax p profile data hnone
    (shared_h_y_e_bound v hv X hXd hXe hmax p profile data hnone)
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hxb : profile.x ≠ profile.beta := by tauto
  have hxe : profile.x ≠ profile.e := by tauto
  have hbe : profile.beta ≠ profile.e := by tauto
  have hI : ({profile.y, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hK : ({profile.x, profile.beta, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hJK : ({profile.x, profile.beta} : Finset Good) ⊆ {profile.x, profile.beta, profile.e} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hDI : Disjoint ({p, profile.d} : Finset Good) {profile.y, profile.alpha} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hDK : Disjoint ({p, profile.d} : Finset Good) {profile.x, profile.beta, profile.e} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hIK : Disjoint ({profile.y, profile.alpha} : Finset Good) {profile.x, profile.beta, profile.e} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hpartition : ({p, profile.d} : Finset Good) ∪ {profile.y, profile.alpha} ∪
      {profile.x, profile.beta, profile.e} = profile.core := by
    ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hattain : profile.coreMaximum v profile.c ≤
      max (value v profile.c {p, profile.d}) (v profile.c data.r) := by
    calc
      profile.coreMaximum v profile.c = v profile.c profile.d := hfavourite.symm
      _ ≤ value v profile.c {p, profile.d} := individual_le_pair_right v hnonneg profile.c p profile.d
      _ ≤ max (value v profile.c {p, profile.d}) (v profile.c data.r) := le_max_left _ _
  have hcut : ∀ i, data.InCut i → ∀ P ⊆ ({profile.x, profile.beta, profile.e} : Finset Good),
      P.card = 2 → value v i P < data.threshold i := by
    intro i hi P hP hcard
    apply shared_d_favourite_four_good_cut v hv X hXd hXe hmax p profile data hfavourite
      i hi P _ hcard.le
    intro g hg
    have hgK := hP hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgK ⊢
    tauto
  exact shared_supported_pair_kernel v hv X hXd hXe hmax p profile data hnone t ht
    {profile.y, profile.alpha} {profile.x, profile.beta, profile.e} hI Finset.card_le_two
    (by simp) hgain hK (by simp [hxb, hxe, hbe]) hJK hDI hDK hIK hpartition hattain hcut

/-- The final source-favourite conclusion uses the actual supported
kernel; it has no additional favourite, cut, or attainability premise. -/
theorem shared_c_favourite_beta_or_e
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.beta) ∨
      (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.e) :=
  shared_c_favourite_after_d_exclusion v hv X hXd hXe hmax p profile data hnone
    (shared_d_not_favourite v hv X hXd hXe hmax p profile data hnone)

end EFXExcessFour

#print axioms EFXExcessFour.shared_d_not_favourite
#print axioms EFXExcessFour.shared_c_favourite_beta_or_e
