module

public import EFXExcessFour.NondeadBounds

/-! Reusable physical marked-row tests for the closing nondead cases. -/

@[expose] public section

namespace EFXExcessFour

theorem nondead_marked_bundle_covers_core
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile) (D : Finset Good)
    (hdD : v data.w profile.d ≤ value v data.w D) :
    ∀ g ∈ profile.core, v data.w g ≤ value v data.w D := by
  have hcover := (marked_endpoint_core_coverage v hv X hXd hXe hmax p profile data.source_a
    data.path_a data.earlier data.earlier_mem data.earlier_lt profile.d data.favourite_w).2
  exact fun g hg => (hcover g hg).trans hdD

/-- Keep the marked path, choose two other actual source paths, and give
all other endpoints nonlosing core pairs. The marked predecessor forces
an original-priority improvement even if the marked endpoint loses. -/
theorem nondead_marked_nonlosing_pairs_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (t i : Fin n)
    (ht : Relation.ReflTransGen (Envy v X) profile.b t)
    (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (htNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hBCsep : (¬ Relation.ReflTransGen (Envy v X) profile.c t) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.b i))
    (A B C : Finset Good)
    (hAcard : A.card ≤ 2) (hBcard : B.card ≤ 2) (hCcard : C.card ≤ 2)
    (hAcore : A ⊆ profile.core) (hBcore : B ⊆ profile.core) (hCcore : C ⊆ profile.core)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hwCover : ∀ g ∈ profile.core, v data.w g ≤ value v data.w A)
    (hBfloor : value v t (X t) ≤ value v t B)
    (hCfloor : value v i (X i) ≤ value v i C) : False := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) ht
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hi
  have hab := simple_paths_disjoint_of_unreachable data.path_a pb htNotA
  have hac : ∀ j, j ∈ data.left → j ∈ right → False := by
    intro j hjA hjC
    exact simple_paths_disjoint_of_unreachable pc data.path_a data.not_c_w j hjC hjA
  have hbc : ∀ j, j ∈ middle → j ∈ right → False := by
    rcases hBCsep with htNotC | hiNotB
    · exact fun j hjB hjC => simple_paths_disjoint_of_unreachable pc pb htNotC j hjC hjB
    · exact simple_paths_disjoint_of_unreachable pb pc hiNotB
  have hstock : A ∪ B ∪ C ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hAcore hBcore) hCcore
  have hsafeA := small_core_deletion_safe v hv X hXd hXe hmax p profile A hAcard hAcore
  have hsafeB := small_core_deletion_safe v hv X hXd hXe hmax p profile B hBcard hBcore
  have hsafeC := small_core_deletion_safe v hv X hXd hXe hmax p profile C hCcard hCcore
  have ha := accepts_three_of_core_coverage v hnonneg data.w profile.core A A B C hwCover
    hAcard hBcard hCcard hAcore hBcore hCcore
  have hb := accepts_three_of_old_floor v _ A B C B hsafeA hsafeB hsafeC t hBfloor
  have hc := accepts_three_of_old_floor v _ A B C C hsafeA hsafeB hsafeC i hCfloor
  exact three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    data.w t i data.left middle right data.path_a pb pc hab hac hbc A B C hAB hAC hBC hstock
    hsafeA hsafeB hsafeC ha hb hc data.earlier
    (fun hlt => False.elim ((lt_asymm data.earlier_lt) hlt)) (fun _ => hBfloor) (fun _ => hCfloor)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨data.earlier_mem, ne_of_lt data.earlier_lt⟩))))

/-- Rejection of C forces the x-beta deletion above the whole C-pair;
the other mixed deletion is already below d by its physical lower test. -/
theorem nondead_marked_x_beta_above_c
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data) :
    value v data.w (X profile.c) < value v data.w {profile.x, profile.beta} := by
  by_contra hbad
  have hXB := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  have hA := nondead_marked_whole_a_bound v hv X hXd hXe hmax p profile data
  have hAB := (nondead_marked_lower_pairs v hv X hXd hXe hmax p profile data).2
  have hdC : v data.w profile.d ≤ value v data.w (X profile.c) := by
    simpa only [value_singleton] using value_mono v hnonneg data.w
      (Finset.singleton_subset_iff.mpr (show profile.d ∈ X profile.c by simp [profile.bundle_c]))
  have hcover := nondead_marked_bundle_covers_core v hv X hXd hXe hmax p profile data (X profile.c) hdC
  exact menu.w_rejects_c (accepts_fork_menu_from_bounds v hnonneg X hXd p profile data.w
    (X profile.c) (hA.le.trans hdC) hXB (hAB.le.trans hdC)
    (hcover p (by simp [ThreePairProfile.core])) (hcover profile.y (by simp [ThreePairProfile.core]))
    (hcover profile.d (by simp [ThreePairProfile.core])) (hcover profile.e (by simp [ThreePairProfile.core])))

/-- The original menu and the lower tests already put the y-e pair below
d at the marked row; no additional numerical premise is needed. -/
theorem nondead_marked_y_e_below_d
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : NondeadMarkedData v X p profile)
    (menu : NondeadOriginalMenu v X p profile data) :
    value v data.w {profile.y, profile.e} < v data.w profile.d := by
  have hfirst := nondead_marked_x_beta_above_c v hv X hXd hXe hmax p profile data menu
  have hpx := nondead_marked_pool_x_bound v hv X hXd hXe hmax p profile data
  have hB := (nondead_marked_lower_pairs v hv X hXd hXe hmax p profile data).1
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hxb := goods_ne_of_distinct_bundles X hXd profile.ab hxA hbB
  have hye := goods_ne_of_distinct_bundles X hXd profile.bc hyB heC
  have hpxne : p ≠ profile.x := fun heq => profile.free profile.a
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.a) heq.symm) hxA)
  have hCsum : value v data.w (X profile.c) = v data.w profile.d + v data.w profile.e := by
    simp [profile.bundle_c, value, profile.pair_c_ne]
  have hXBsum : value v data.w {profile.x, profile.beta} = v data.w profile.x + v data.w profile.beta := by
    simp [value, hxb]
  have hPXsum : value v data.w {p, profile.x} = v data.w p + v data.w profile.x := by
    simp [value, hpxne]
  have hBsum : value v data.w (X profile.b) = v data.w profile.y + v data.w profile.beta := by
    simp [profile.bundle_b, value, profile.pair_b_ne]
  have hYEsum : value v data.w {profile.y, profile.e} = v data.w profile.y + v data.w profile.e := by
    simp [value, hye]
  rw [hCsum, hXBsum] at hfirst
  rw [hPXsum] at hpx
  rw [hBsum] at hB
  rw [hYEsum]
  linarith [hv data.w p]

end EFXExcessFour

#print axioms EFXExcessFour.nondead_marked_x_beta_above_c
#print axioms EFXExcessFour.nondead_marked_y_e_below_d
