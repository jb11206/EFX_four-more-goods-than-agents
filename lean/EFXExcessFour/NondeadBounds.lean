module

public import EFXExcessFour.NondeadPriority
public import EFXExcessFour.FiniteMenus

/-! Numerical bounds obtained from actual nondead marked pair exchanges. -/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def markedBottoms (profile : ThreePairProfile X p) : Finset Good :=
  {profile.alpha, profile.beta, profile.e}

theorem markedBottoms_subset_core (profile : ThreePairProfile X p) :
    profile.markedBottoms ⊆ profile.core := by
  intro g hg
  simp only [markedBottoms, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with hg | hg | hg <;> subst g <;> simp [core]

theorem markedBottoms_avoid (profile : ThreePairProfile X p) (g : Good)
    (hg : g ∈ profile.markedBottoms) : g ≠ p ∧ g ≠ profile.x ∧ g ≠ profile.y ∧ g ≠ profile.d := by
  simp only [markedBottoms, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with hg | hg | hg <;> subst g
  all_goals refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro heq
    have h := profile.distinct
    simp_all

theorem markedBottoms_card (profile : ThreePairProfile X p) : profile.markedBottoms.card = 3 := by
  have hab : profile.alpha ≠ profile.beta := by
    intro heq
    have h := profile.distinct
    simp [heq] at h
  have hae : profile.alpha ≠ profile.e := by
    intro heq
    have h := profile.distinct
    simp [heq] at h
  have hbe : profile.beta ≠ profile.e := by
    intro heq
    have h := profile.distinct
    simp [heq] at h
  simp [markedBottoms, hab, hae, hbe]

end ThreePairProfile

theorem marked_pairs_disjoint_of_ne {Good : Type*} [DecidableEq Good]
    (a b c d : Good) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset Good) {c, d} := by
  apply Finset.disjoint_left.mpr
  intro g hgA hgB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hgA hgB
  rcases hgA with hg | hg <;> subst g
  · exact hgB.elim hac had
  · exact hgB.elim hbc hbd

/-- Assign two distinct residual goods beside the two favourites, while
xi receives its improving pool pair. This forces the eta-pair below p. -/
theorem nondead_eta_bottom_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < data.eta)
    (g : Good) (hg : g ∈ profile.markedBottoms) :
    value v data.eta {profile.y, g} < v data.eta p := by
  classical
  by_contra hbad
  have hpPair : v data.eta p ≤ value v data.eta {profile.y, g} := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have herase : (profile.markedBottoms.erase g).card = 2 := by
    rw [Finset.card_erase_of_mem hg, profile.markedBottoms_card]
  obtain ⟨h, hhErase⟩ := Finset.card_pos.mp (show 0 < (profile.markedBottoms.erase g).card by omega)
  obtain ⟨hhg, hh⟩ := Finset.mem_erase.mp hhErase
  have hgAvoid := profile.markedBottoms_avoid g hg
  have hhAvoid := profile.markedBottoms_avoid h hh
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have hpd : p ≠ profile.d := fun heq => profile.free profile.c
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.c) heq.symm) hdC)
  have hpy : p ≠ profile.y := fun heq => profile.free profile.b
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.b) heq.symm) hyB)
  have hxd := goods_ne_of_distinct_bundles X hXd profile.ac hxA hdC
  have hxy := goods_ne_of_distinct_bundles X hXd profile.ab hxA hyB
  have hyd := goods_ne_of_distinct_bundles X hXd profile.bc hyB hdC
  have hAQ := marked_pairs_disjoint_of_ne profile.d h p profile.x hpd.symm hxd.symm
    hhAvoid.1 hhAvoid.2.1
  have hAR := marked_pairs_disjoint_of_ne profile.d h profile.y g hyd.symm hgAvoid.2.2.2.symm
    hhAvoid.2.2.1 hhg
  have hQR := marked_pairs_disjoint_of_ne p profile.x profile.y g hpy hgAvoid.1.symm
    hxy hgAvoid.2.1.symm
  have hAcore : ({profile.d, h} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · subst z
      exact profile.pair_c_subset_core hdC
    · subst z
      exact profile.markedBottoms_subset_core hh
  have hQcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> subst z <;> simp [ThreePairProfile.core]
  have hRcore : ({profile.y, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · subst z
      exact profile.pair_b_subset_core hyB
    · subst z
      exact profile.markedBottoms_subset_core hg
  have hstock : {profile.d, h} ∪ {p, profile.x} ∪ {profile.y, g} ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hAcore hQcore) hRcore
  have safe (D : Finset Good) (hcard : D.card ≤ 2) (hsub : D ⊆ profile.core) :
      DeletionSafe v (fun i => value v i (X i)) D := by
    intro i z hz
    exact deletion_bound_card_le_two v i D _ (value_nonnegative v hnonneg i (X i)) hcard
      (fun f hf => profile.core_individual_bound v hv hXd hXe hmax i f (hsub hf)) z hz
  have hwCover : ∀ z ∈ profile.core, v data.w z ≤ value v data.w {profile.d, h} := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile data.source_a
      data.path_a data.earlier data.earlier_mem data.earlier_lt profile.d data.favourite_w).2
    exact marked_endpoint_bundle_coverage v hnonneg profile.core data.w profile.d hcover
      {profile.d, h} (by simp)
  have hxiCover : ∀ z ∈ profile.core, v data.xi z ≤ value v data.xi {p, profile.x} := by
    intro z hz
    exact (profile.core_individual_bound v hv hXd hXe hmax data.xi z hz).trans data.gain_xi.le
  have hetaCover : ∀ z ∈ profile.core, v data.eta z ≤ value v data.eta {profile.y, g} := by
    intro z hz
    rw [profile.core_eq_insert_allocatedCore] at hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · subst z
      exact hpPair
    · exact (data.favourite_eta z hz).trans (individual_le_pair_left v hnonneg data.eta profile.y g)
  have ha := accepts_three_of_core_coverage v hnonneg data.w profile.core {profile.d, h}
    {profile.d, h} {p, profile.x} {profile.y, g} hwCover
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hAcore hQcore hRcore
  have hb := accepts_three_of_core_coverage v hnonneg data.xi profile.core {p, profile.x}
    {profile.d, h} {p, profile.x} {profile.y, g} hxiCover
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hAcore hQcore hRcore
  have hc := accepts_three_of_core_coverage v hnonneg data.eta profile.core {profile.y, g}
    {profile.d, h} {p, profile.x} {profile.y, g} hetaCover
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hAcore hQcore hRcore
  exact three_path_menu_marked_other_loss_contradiction v hnonneg X hXd hXe hmax p profile
    data.w data.xi data.eta data.earlier data.left data.middle data.right data.path_a data.path_b data.path_c
    data.disjoint_ab data.disjoint_ac data.disjoint_bc data.earlier_mem data.earlier_lt horder
    {profile.d, h} {p, profile.x} {profile.y, g} hAQ hAR hQR hstock
    (safe _ Finset.card_le_two hAcore) (safe _ Finset.card_le_two hQcore)
    (safe _ Finset.card_le_two hRcore) ha hb hc data.gain_xi

theorem nondead_eta_allocated_below_pool
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < data.eta) :
    ∀ g ∈ profile.allocatedCore, v data.eta g < v data.eta p := by
  have hbound := nondead_eta_bottom_pair_bound v hv X hXd hXe hmax p profile data horder
    profile.alpha (by simp [ThreePairProfile.markedBottoms])
  have hyPair := individual_le_pair_left v (positive_nonnegative v hv) data.eta profile.y profile.alpha
  intro g hg
  exact ((data.favourite_eta g hg).trans hyPair).trans_lt hbound

/-- Retain C and send xi its improving Q. Any disjoint pair at the
marked endpoint which covered d would yield a protected partial gain. -/
theorem nondead_marked_row_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (D : Finset Good) (hDcard : D.card ≤ 2) (hDcore : D ⊆ profile.core)
    (hDQ : Disjoint D ({p, profile.x} : Finset Good)) (hDC : Disjoint D (X profile.c)) :
    value v data.w D < v data.w profile.d := by
  by_contra hbad
  have hdD : v data.w profile.d ≤ value v data.w D := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have hQcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  have hQC : Disjoint ({p, profile.x} : Finset Good) (X profile.c) :=
    (asymmetric_menu_inventory X hXd p profile).2.2.1
  have hCcard : (X profile.c).card ≤ 2 := by rw [profile.bundle_c]; exact Finset.card_le_two
  have hstock : D ∪ {p, profile.x} ∪ X profile.c ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hDcore hQcore) profile.pair_c_subset_core
  have hsafeD := small_core_deletion_safe v hv X hXd hXe hmax p profile D hDcard hDcore
  have hsafeQ := small_core_deletion_safe v hv X hXd hXe hmax p profile {p, profile.x}
    Finset.card_le_two hQcore
  have hsafeC := old_bundle_safe v X hXe profile.c
  have hwCover : ∀ g ∈ profile.core, v data.w g ≤ value v data.w D := by
    have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile data.source_a
      data.path_a data.earlier data.earlier_mem data.earlier_lt profile.d data.favourite_w).2
    exact fun g hg => (hcover g hg).trans hdD
  have hxiCover : ∀ g ∈ profile.core, v data.xi g ≤ value v data.xi {p, profile.x} := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax data.xi g hg).trans data.gain_xi.le
  have ha := accepts_three_of_core_coverage v hnonneg data.w profile.core D D {p, profile.x}
    (X profile.c) hwCover hDcard Finset.card_le_two hCcard hDcore hQcore profile.pair_c_subset_core
  have hb := accepts_three_of_core_coverage v hnonneg data.xi profile.core {p, profile.x}
    D {p, profile.x} (X profile.c) hxiCover hDcard Finset.card_le_two hCcard
    hDcore hQcore profile.pair_c_subset_core
  have hc := accepts_three_of_core_coverage v hnonneg profile.c profile.core (X profile.c)
    D {p, profile.x} (X profile.c) (profile.core_individual_bound v hv hXd hXe hmax profile.c)
    hDcard Finset.card_le_two hCcard hDcore hQcore profile.pair_c_subset_core
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    data.w data.xi profile.c data.left data.middle [profile.c] data.path_a data.path_b
    (SimpleDirectedPath.single profile.c) data.disjoint_ab _ _
    D {p, profile.x} (X profile.c) hDQ hDC hQC hstock hsafeD hsafeQ hsafeC ha hb hc data.earlier
    (fun hlt => False.elim ((lt_asymm data.earlier_lt) hlt)) (fun _ => data.gain_xi.le)
    (fun _ => le_rfl) (Or.inr (Or.inr (Or.inr (Or.inl ⟨data.earlier_mem, ne_of_lt data.earlier_lt⟩))))
  · intro i hiA hiC
    have hic := List.mem_singleton.mp hiC
    subst i
    exact simple_path_avoids_unreachable data.path_a data.not_c_w hiA
  · intro i hiB hiC
    have hic := List.mem_singleton.mp hiC
    subst i
    exact simple_path_avoids_unreachable data.path_b data.not_c_xi hiB

theorem nondead_marked_whole_a_bound
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) :
    value v data.w (X profile.a) < v data.w profile.d :=
  marked_endpoint_replacement_bound v (positive_nonnegative v hv) X hXd hXe hmax p profile
    data.path_a data.earlier data.earlier_mem data.earlier_lt profile.d data.favourite_w
    (X profile.a) Finset.subset_union_left (old_bundle_safe v X hXe profile.a)

theorem nondead_marked_pool_x_bound
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) :
    value v data.w {p, profile.x} < v data.w profile.d := by
  have hsub : ({p, profile.x} : Finset Good) ⊆ X profile.a ∪ {p} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      simp
    · subst g
      exact Finset.mem_union_left _ (by simp [profile.bundle_a])
  exact marked_endpoint_replacement_bound v (positive_nonnegative v hv) X hXd hXe hmax p profile
    data.path_a data.earlier data.earlier_mem data.earlier_lt profile.d data.favourite_w
    {p, profile.x} hsub (profile.core_pair_safe v hv hXd hXe hmax p profile.x
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]))

/-- Both lower pairs used at the marked row are forced below d by their
own actual partial allocations. -/
theorem nondead_marked_lower_pairs
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) :
    value v data.w (X profile.b) < v data.w profile.d ∧
      value v data.w {profile.alpha, profile.beta} < v data.w profile.d := by
  obtain ⟨hTQ, hTC, _, _⟩ := asymmetric_menu_inventory X hXd p profile
  have hBsub : X profile.b ⊆ insert profile.alpha (X profile.b) := Finset.subset_insert _ _
  have hABsub : ({profile.alpha, profile.beta} : Finset Good) ⊆ insert profile.alpha (X profile.b) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact Finset.mem_insert_self _ _
    · subst g
      exact Finset.mem_insert_of_mem (by simp [profile.bundle_b])
  have hABcore : ({profile.alpha, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;> simp [ThreePairProfile.core]
  constructor
  · exact nondead_marked_row_pair_bound v hv X hXd hXe hmax p profile data (X profile.b)
      (by rw [profile.bundle_b]; exact Finset.card_le_two) profile.pair_b_subset_core
      (Disjoint.mono_left hBsub hTQ) (hXd profile.bc)
  · exact nondead_marked_row_pair_bound v hv X hXd hXe hmax p profile data
      {profile.alpha, profile.beta} Finset.card_le_two hABcore
      (Disjoint.mono_left hABsub hTQ) (Disjoint.mono_left hABsub hTC)

end EFXExcessFour

#print axioms EFXExcessFour.nondead_eta_bottom_pair_bound
#print axioms EFXExcessFour.nondead_marked_lower_pairs
