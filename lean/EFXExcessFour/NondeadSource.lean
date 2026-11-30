module

public import EFXExcessFour.NondeadExchanges

/-! The threshold at the actual c-source in the nondead marked case. -/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def markedResidual (profile : ThreePairProfile X p) : Finset Good :=
  insert profile.y profile.markedBottoms

theorem markedResidual_subset_core (profile : ThreePairProfile X p) :
    profile.markedResidual ⊆ profile.core := by
  intro g hg
  rcases Finset.mem_insert.mp hg with hg | hg
  · subst g
    simp [core]
  · exact profile.markedBottoms_subset_core hg

theorem markedResidual_avoid (profile : ThreePairProfile X p) (g : Good)
    (hg : g ∈ profile.markedResidual) : g ≠ p ∧ g ≠ profile.x ∧ g ≠ profile.d := by
  rcases Finset.mem_insert.mp hg with hg | hg
  · subst g
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro heq
      have h := profile.distinct
      simp_all
  · have h := profile.markedBottoms_avoid g hg
    exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem markedResidual_card (profile : ThreePairProfile X p) : profile.markedResidual.card = 4 := by
  have hyNot : profile.y ∉ profile.markedBottoms := by
    intro hy
    exact (profile.markedBottoms_avoid profile.y hy).2.2.1 rfl
  change (insert profile.y profile.markedBottoms).card = 4
  rw [Finset.card_insert_of_notMem hyNot, profile.markedBottoms_card]

theorem core_eq_marked_residual (profile : ThreePairProfile X p) :
    profile.core = {p, profile.x, profile.d} ∪ profile.markedResidual := by
  ext g
  simp only [core, markedResidual, markedBottoms, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

end ThreePairProfile

/-- A c-region e-spoke aimed at either A-good would combine with the
marked endpoint's improving p-d pair and retain B. -/
theorem nondead_c_e_a_spoke_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (z : Good) (hz : z ∈ X profile.a) :
    value v i {profile.e, z} ≤ value v i (X i) := by
  let q := profile.rotate.rotate
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hsub : ({profile.e, z} : Finset Good) ⊆ X q.a ∪ X q.b := by
    change ({profile.e, z} : Finset Good) ⊆ X profile.c ∪ X profile.a
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact Finset.mem_union_left _ heC
    · subst g
      exact Finset.mem_union_right _ hz
  have hdNot : profile.d ∉ ({profile.e, z} : Finset Good) := by
    intro hdD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdD
    rcases hdD with hde | hdz
    · exact profile.pair_c_ne hde
    · exact Finset.disjoint_left.mp (hXd profile.ac) (hdz.symm ▸ hz) hdC
  exact regional_residual_pair_bound v hv X hXd hXe hmax p q data.source_b data.w
    data.path_a.reachable profile.d hdC data.gain_w i hi {profile.e, z} hsub Finset.card_le_two hdNot

theorem nondead_c_x_le_d
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) : v profile.c profile.x ≤ v profile.c profile.d := by
  have hbound := nondead_c_e_a_spoke_bound v hv X hXd hXe hmax p profile data profile.c
    Relation.ReflTransGen.refl profile.x (by simp [profile.bundle_a])
  have hxe := goods_ne_of_distinct_bundles X hXd profile.ac
    (show profile.x ∈ X profile.a by simp [profile.bundle_a])
    (show profile.e ∈ X profile.c by simp [profile.bundle_c])
  have hEX : value v profile.c {profile.e, profile.x} = v profile.c profile.e + v profile.c profile.x := by
    simp [value, hxe.symm]
  have hC : value v profile.c (X profile.c) = v profile.c profile.d + v profile.c profile.e := by
    simp [profile.bundle_c, value, profile.pair_c_ne]
  rw [hEX, hC] at hbound
  linarith

/-- A best physical pair of residual goods cannot cover both x and d at
the actual c-source: xi is earlier and improves, while the marked path
protects its own favourite-containing row. -/
theorem nondead_c_best_pair_threshold
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < profile.c)
    (D : Finset Good) (hbest : BestPairWithin v profile.c profile.markedResidual D) :
    value v profile.c D < max (v profile.c profile.x) (v profile.c profile.d) := by
  classical
  by_contra hbad
  have hlarge := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have hex : ∃ g ∈ profile.markedResidual, g ∉ D := by
    by_contra hnone
    have hsub : profile.markedResidual ⊆ D := by
      intro g hg
      by_contra hgNot
      exact hnone ⟨g, hg, hgNot⟩
    have hc := Finset.card_le_card hsub
    rw [profile.markedResidual_card, hbest.2.1] at hc
    omega
  obtain ⟨g, hgL, hgNot⟩ := hex
  have hgAvoid := profile.markedResidual_avoid g hgL
  have hdNot : profile.d ∉ D := by
    intro hd
    exact (profile.markedResidual_avoid profile.d (hbest.1 hd)).2.2 rfl
  have hpNot : p ∉ D := by
    intro hp
    exact (profile.markedResidual_avoid p (hbest.1 hp)).1 rfl
  have hxNot : profile.x ∉ D := by
    intro hx
    exact (profile.markedResidual_avoid profile.x (hbest.1 hx)).2.1 rfl
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hpd : p ≠ profile.d := fun heq => profile.free profile.c
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.c) heq.symm) hdC)
  have hxd := goods_ne_of_distinct_bundles X hXd profile.ac hxA hdC
  have hAQ := marked_pairs_disjoint_of_ne profile.d g p profile.x hpd.symm hxd.symm
    hgAvoid.1 hgAvoid.2.1
  have hAD : Disjoint ({profile.d, g} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
    rcases hzA with hz | hz
    · subst z
      exact hdNot hzD
    · subst z
      exact hgNot hzD
  have hQD : Disjoint ({p, profile.x} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hz | hz
    · subst z
      exact hpNot hzD
    · subst z
      exact hxNot hzD
  have hAcore : ({profile.d, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · subst z
      exact profile.pair_c_subset_core hdC
    · subst z
      exact profile.markedResidual_subset_core hgL
  have hQcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> subst z <;> simp [ThreePairProfile.core]
  have hDcore := hbest.1.trans profile.markedResidual_subset_core
  have hstock : {profile.d, g} ∪ {p, profile.x} ∪ D ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hAcore hQcore) hDcore
  have hwCover := nondead_marked_bundle_covers_core v hv X hXd hXe hmax p profile data
    {profile.d, g} (individual_le_pair_left v hnonneg data.w profile.d g)
  have hxiCover : ∀ z ∈ profile.core, v data.xi z ≤ value v data.xi {p, profile.x} := by
    intro z hz
    exact (profile.core_individual_bound v hv hXd hXe hmax data.xi z hz).trans data.gain_xi.le
  have hcResidual := best_pair_covers_individuals v hnonneg profile.c profile.markedResidual D hbest
  have hpBottom := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
    profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c
  have hcCover : ∀ z ∈ profile.core, v profile.c z ≤ value v profile.c D := by
    intro z hz
    rw [profile.core_eq_marked_residual] at hz
    rcases Finset.mem_union.mp hz with hz | hz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · subst z
        exact hpBottom.trans (hcResidual profile.e (by simp [ThreePairProfile.markedResidual,
          ThreePairProfile.markedBottoms]))
      · subst z
        exact (le_max_left _ _).trans hlarge
      · subst z
        exact (le_max_right _ _).trans hlarge
    · exact hcResidual z hz
  have ha := accepts_three_of_core_coverage v hnonneg data.w profile.core {profile.d, g}
    {profile.d, g} {p, profile.x} D hwCover Finset.card_le_two Finset.card_le_two hbest.2.1.le
    hAcore hQcore hDcore
  have hb := accepts_three_of_core_coverage v hnonneg data.xi profile.core {p, profile.x}
    {profile.d, g} {p, profile.x} D hxiCover Finset.card_le_two Finset.card_le_two hbest.2.1.le
    hAcore hQcore hDcore
  have hc := accepts_three_of_core_coverage v hnonneg profile.c profile.core D
    {profile.d, g} {p, profile.x} D hcCover Finset.card_le_two Finset.card_le_two hbest.2.1.le
    hAcore hQcore hDcore
  apply three_path_menu_marked_other_loss_contradiction v hnonneg X hXd hXe hmax p profile
    data.w data.xi profile.c data.earlier data.left data.middle [profile.c] data.path_a data.path_b
    (SimpleDirectedPath.single profile.c) data.disjoint_ab _ _ data.earlier_mem data.earlier_lt horder
    {profile.d, g} {p, profile.x} D hAQ hAD hQD hstock
    (small_core_deletion_safe v hv X hXd hXe hmax p profile _ Finset.card_le_two hAcore)
    (small_core_deletion_safe v hv X hXd hXe hmax p profile _ Finset.card_le_two hQcore)
    (small_core_deletion_safe v hv X hXd hXe hmax p profile _ hbest.2.1.le hDcore)
    ha hb hc data.gain_xi
  · intro i hiA hiC
    have hic := List.mem_singleton.mp hiC
    subst i
    exact simple_path_avoids_unreachable data.path_a data.not_c_w hiA
  · intro i hiB hiC
    have hic := List.mem_singleton.mp hiC
    subst i
    exact simple_path_avoids_unreachable data.path_b data.not_c_xi hiB

structure NondeadSourceBounds
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) : Prop where
  residual_pairs : ∀ D : Finset Good, D ⊆ profile.markedResidual → D.card = 2 →
    value v profile.c D < v profile.c profile.d
  residual_items : ∀ g ∈ profile.markedResidual, v profile.c g < v profile.c profile.d
  x_le_d : v profile.c profile.x ≤ v profile.c profile.d
  pool_le_e : v profile.c p ≤ v profile.c profile.e
  core_covered : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d

/-- The source threshold bounds every residual pair, not merely one
chosen pair, and makes any d-containing c-row safe against core tails. -/
theorem nondead_source_bounds
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (horder : data.xi < profile.c) :
    NondeadSourceBounds v X p profile := by
  have hab : profile.alpha ≠ profile.beta := by
    intro heq
    have h := profile.distinct
    simp [heq] at h
  have hpairSub : ({profile.alpha, profile.beta} : Finset Good) ⊆ profile.markedResidual := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg <;> subst g <;>
      simp [ThreePairProfile.markedResidual, ThreePairProfile.markedBottoms]
  obtain ⟨D, hbest⟩ := exists_best_pair_within v profile.c profile.markedResidual
    ⟨{profile.alpha, profile.beta}, hpairSub, by simp [hab]⟩
  have hxd := nondead_c_x_le_d v hv X hXd hXe hmax p profile data
  have hD := nondead_c_best_pair_threshold v hv X hXd hXe hmax p profile data horder D hbest
  rw [max_eq_right hxd] at hD
  obtain ⟨hPairs, hItems⟩ := best_pair_strict_menu_bound v (positive_nonnegative v hv)
    profile.c profile.markedResidual D hbest (v profile.c profile.d) hD
  have hpBottom := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
    profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c
  refine ⟨hPairs, hItems, hxd, hpBottom, ?_⟩
  intro g hg
  rw [profile.core_eq_marked_residual] at hg
  rcases Finset.mem_union.mp hg with hg | hg
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg | hg
    · subst g
      exact hpBottom.trans (hItems profile.e (by simp [ThreePairProfile.markedResidual,
        ThreePairProfile.markedBottoms])).le
    · subst g
      exact hxd
    · subst g
      exact le_rfl
  · exact (hItems g hg).le

end EFXExcessFour

#print axioms EFXExcessFour.nondead_c_best_pair_threshold
#print axioms EFXExcessFour.nondead_source_bounds
