module

public import EFXExcessFour.RegionalBounds
public import EFXExcessFour.FiniteMenus
public import EFXExcessFour.SourceDisplacements

/-!
# Normalizing an active target at its source

These exchanges use a specified active endpoint and the stated comparisons
with the displaced sources. No earliest-active conclusion is assumed here.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

theorem core_small_safe {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (D : Finset Good) (hDcard : D.card ≤ 2) (hDcore : D ⊆ profile.core) :
    DeletionSafe v (fun i => value v i (X i)) D := by
  intro i g hg
  exact deletion_bound_card_le_two v i D _
    (value_nonnegative v (positive_nonnegative v hv) i (X i)) hDcard
    (fun z hz => profile.core_individual_bound v hv hXd hXe hmax i z (hDcore hz)) g hg

end ThreePairProfile

/-- The target source's largest core individual cannot lie in the origin
pair or be the unused good of the target pair. Giving it that actual
singleton would protect its EFX row while the earlier active row improves.
-/
theorem target_favourite_excludes_origin_residual
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbefore : w < profile.b)
    (f : Good) (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b f) :
    f ∉ X profile.a ∪ {profile.beta} := by
  intro hforeign
  have hnonneg := positive_nonnegative v hv
  have hfOld : f ∈ X profile.a ∨ f ∈ X profile.b := by
    rcases Finset.mem_union.mp hforeign with hfA | hfBeta
    · exact Or.inl hfA
    · have hfb := Finset.mem_singleton.mp hfBeta
      subst f
      exact Or.inr (by simp [profile.bundle_b])
  have hfp : f ≠ p := by
    intro heq
    subst f
    rcases hfOld with hpa | hpb
    · exact profile.free profile.a hpa
    · exact profile.free profile.b hpb
  have hfy : f ≠ profile.y := by
    intro heq
    rcases Finset.mem_union.mp hforeign with hfA | hfBeta
    · exact goods_ne_of_distinct_bundles X hXd profile.ab hfA
        (by simp [profile.bundle_b]) heq
    · exact profile.pair_b_ne (heq.symm.trans (Finset.mem_singleton.mp hfBeta))
  have hfC : f ∉ X profile.c := by
    intro hfc
    rcases hfOld with hfa | hfb
    · exact Finset.disjoint_left.mp (hXd profile.ac) hfa hfc
    · exact Finset.disjoint_left.mp (hXd profile.bc) hfb hfc
  have hfCore : f ∈ profile.core := by
    rcases hfOld with hfa | hfb
    · exact profile.pair_a_subset_core hfa
    · exact profile.pair_b_subset_core hfb
  have hQcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    simp [ThreePairProfile.core]
  have hFcore : ({f} : Finset Good) ⊆ profile.core := Finset.singleton_subset_iff.mpr hfCore
  have hQF : Disjoint ({p, profile.y} : Finset Good) {f} := by
    apply Finset.disjoint_singleton_right.mpr
    simp [hfp, hfy]
  have hQC : Disjoint ({p, profile.y} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgy
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc)
        (by simp [profile.bundle_b]) hgC
  have hFC : Disjoint ({f} : Finset Good) (X profile.c) :=
    Finset.disjoint_singleton_left.mpr hfC
  have hstock : {p, profile.y} ∪ {f} ∪ X profile.c ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact hQcore hg
      · exact hFcore hg
    · exact profile.pair_c_subset_core hg
  have hcardQ : ({p, profile.y} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({profile.y} : Finset Good)
  have hcardF : ({f} : Finset Good).card ≤ 2 := by simp
  have hcardC : (X profile.c).card ≤ 2 := by
    simp [profile.bundle_c, profile.pair_c_ne]
  have hsafeQ := profile.core_small_safe v hv hXd hXe hmax {p, profile.y} hcardQ hQcore
  have hsafeF := profile.core_small_safe v hv hXd hXe hmax {f} hcardF hFcore
  have hsafeC := old_bundle_safe v X hXe profile.c
  have hcoverB : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b {f} := by
    intro g hg
    simpa only [value_singleton] using hfavorite g hg
  have haccB := accepts_three_of_core_coverage v hnonneg profile.b profile.core
    {f} {p, profile.y} {f} (X profile.c) hcoverB
    hcardQ hcardF hcardC hQcore hFcore profile.pair_c_subset_core
  have haccC := accepts_three_of_old_floor v _ {p, profile.y} {f} (X profile.c)
    (X profile.c) hsafeQ hsafeF hsafeC profile.c le_rfl
  apply one_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    hbSource hcSource w hw {p, profile.y} {f} (X profile.c)
    hQF hQC hFC hstock hsafeQ hsafeF hsafeC hactive haccB haccC
  · intro hreverse
    exact (lt_asymm hbefore hreverse).elim
  · intro _
    exact le_rfl

/-- A core favourite retained inside a new bundle covers every individual
deletion of any small core menu. -/
theorem accepts_core_menu_of_favourite
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (p : Good) (profile : ThreePairProfile X p)
    (i : Fin n) (f : Good) (D A B C : Finset Good)
    (hfavorite : ∀ g ∈ profile.core, v i g ≤ v i f) (hfD : f ∈ D)
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2) (hCc : C.card ≤ 2)
    (hAK : A ⊆ profile.core) (hBK : B ⊆ profile.core) (hCK : C ⊆ profile.core) :
    AcceptsThree v i D A B C := by
  have hfBound : v i f ≤ value v i D := by
    simpa only [value_singleton] using
      value_mono v hv i (Finset.singleton_subset_iff.mpr hfD)
  exact accepts_three_of_core_coverage v hv i profile.core D A B C
    (fun g hg => (hfavorite g hg).trans hfBound) hAc hBc hCc hAK hBK hCK

/-- A foreign favourite in the third pair excludes third-source ancestry
of the earlier active endpoint. The entire third pair is physically
transferred to the target source. -/
theorem target_favourite_excludes_third_region
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (w : Fin n) (hactive : value v w (X w) < value v w {p, profile.y})
    (hbefore : w < profile.b)
    (f : Good) (hfC : f ∈ X profile.c)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b f) :
    ¬ Relation.ReflTransGen (Envy v X) profile.c w := by
  intro hw
  obtain ⟨right, path⟩ := exists_simple_directed_path (Envy v X) hw
  have haR : profile.a ∉ right := by
    intro ha
    exact profile.ac.symm (source_reachable_eq profile.a haSource (path.reaches_mem _ ha))
  have hbR : profile.b ∉ right := by
    intro hb
    exact profile.bc.symm (source_reachable_eq profile.b hbSource (path.reaches_mem _ hb))
  have hnonneg := positive_nonnegative v hv
  have hQK : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    simp [ThreePairProfile.core]
  have hAc : (X profile.a).card ≤ 2 := by simp [profile.bundle_a, profile.pair_a_ne]
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hQc : ({p, profile.y} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({profile.y} : Finset Good)
  have hAQ : Disjoint (X profile.a) {p, profile.y} := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgy
    · subst g
      exact profile.free profile.a hgA
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ab) hgA (by simp [profile.bundle_b])
  have hCQ : Disjoint (X profile.c) {p, profile.y} := by
    apply Finset.disjoint_left.mpr
    intro g hgC hgQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgy
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hgC
  have hstock : X profile.a ∪ X profile.c ∪ {p, profile.y} ⊆ profile.core :=
    Finset.union_subset
      (Finset.union_subset profile.pair_a_subset_core profile.pair_c_subset_core) hQK
  have hsafeA := old_bundle_safe v X hXe profile.a
  have hsafeC := old_bundle_safe v X hXe profile.c
  have hsafeQ := profile.core_small_safe v hv hXd hXe hmax {p, profile.y} hQc hQK
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    profile.a profile.b w [profile.a] [profile.b] right
    (SimpleDirectedPath.single profile.a) (SimpleDirectedPath.single profile.b) path
    _ _ _ (X profile.a) (X profile.c) {p, profile.y}
    (hXd profile.ac) hAQ hCQ hstock hsafeA hsafeC hsafeQ
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeA hsafeC hsafeQ profile.a le_rfl)
    (accepts_core_menu_of_favourite v hnonneg X p profile profile.b f
      (X profile.c) (X profile.a) (X profile.c) {p, profile.y}
      hfavorite hfC hAc hCc hQc profile.pair_a_subset_core profile.pair_c_subset_core hQK)
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeA hsafeC hsafeQ w hactive.le)
    w (fun _ => le_rfl) (fun hreverse => (lt_asymm hbefore hreverse).elim)
    (fun _ => hactive.le) (Or.inr (Or.inr (Or.inl ⟨rfl, hactive⟩)))
  · intro z hzA hzB
    exact profile.ab ((List.mem_singleton.mp hzA).symm.trans (List.mem_singleton.mp hzB))
  · intro z hzA hzR
    exact haR ((List.mem_singleton.mp hzA) ▸ hzR)
  · intro z hzB hzR
    exact hbR ((List.mem_singleton.mp hzB) ▸ hzR)

/-- Every available residual pair is strictly below the target source's
core favourite. Otherwise that pair itself supplies a safe source row,
while the earlier active endpoint improves. -/
theorem target_residual_pair_lt_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbefore : w < profile.b)
    (f : Good) (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b f)
    (D : Finset Good) (hD : D ⊆ X profile.a ∪ {profile.beta}) (hDc : D.card ≤ 2) :
    value v profile.b D < v profile.b f := by
  by_contra hbad
  have hcover : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b D :=
    fun g hg => (hfavorite g hg).trans (le_of_not_gt hbad)
  have hnonneg := positive_nonnegative v hv
  have hDK : D ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp (hD hg) with hgA | hgBeta
    · exact profile.pair_a_subset_core hgA
    · have heq := Finset.mem_singleton.mp hgBeta
      subst g
      simp [ThreePairProfile.core]
  have hQK : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    simp [ThreePairProfile.core]
  have hQc : ({p, profile.y} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({profile.y} : Finset Good)
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hRDQ : Disjoint (X profile.a ∪ {profile.beta}) {p, profile.y} := by
    apply Finset.disjoint_left.mpr
    intro g hgR hgQ
    simp only [Finset.mem_union, Finset.mem_singleton] at hgR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgR with hgA | hgBeta
    · rcases hgQ with hgp | hgy
      · subst g
        exact profile.free profile.a hgA
      · subst g
        exact Finset.disjoint_left.mp (hXd profile.ab) hgA (by simp [profile.bundle_b])
    · subst g
      rcases hgQ with hbp | hby
      · exact profile.free profile.b (by simp [← hbp, profile.bundle_b])
      · exact profile.pair_b_ne hby.symm
  have hRDC : Disjoint (X profile.a ∪ {profile.beta}) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgR hgC
    rcases Finset.mem_union.mp hgR with hgA | hgBeta
    · exact Finset.disjoint_left.mp (hXd profile.ac) hgA hgC
    · have heq := Finset.mem_singleton.mp hgBeta
      subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hgC
  have hQC : Disjoint ({p, profile.y} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgy
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hgC
  have hstock : {p, profile.y} ∪ D ∪ X profile.c ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hQK hDK) profile.pair_c_subset_core
  have hsafeQ := profile.core_small_safe v hv hXd hXe hmax {p, profile.y} hQc hQK
  have hsafeD := profile.core_small_safe v hv hXd hXe hmax D hDc hDK
  have hsafeC := old_bundle_safe v X hXe profile.c
  apply one_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    hbSource hcSource w hw {p, profile.y} D (X profile.c)
    ((hRDQ.mono_left hD).symm) hQC (hRDC.mono_left hD) hstock hsafeQ hsafeD hsafeC
    hactive
    (accepts_three_of_core_coverage v hnonneg profile.b profile.core D
      {p, profile.y} D (X profile.c) hcover hQc hDc hCc hQK hDK profile.pair_c_subset_core)
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeQ hsafeD hsafeC profile.c le_rfl)
    (fun hreverse => (lt_asymm hbefore hreverse).elim) (fun _ => le_rfl)

/-- The best residual pair at the third source lies below the active
target good. The favourite at the target source is assigned as a singleton,
so it creates no nonzero deletion obligation for the third source. -/
theorem foreign_displacement_best_pair_threshold
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.d)
    (D : Finset Good)
    (hbest : BestPairWithin v profile.c (X profile.a ∪ {profile.beta, profile.e}) D) :
    value v profile.c D < v profile.c profile.y := by
  by_contra hbad
  have hnonneg := positive_nonnegative v hv
  have hSp : p ∉ X profile.a ∪ {profile.beta, profile.e} := by
    intro hpS
    rcases Finset.mem_union.mp hpS with hpA | hpBE
    · exact profile.free profile.a hpA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpBE
      rcases hpBE with hpb | hpe
      · exact profile.free profile.b (by simp [hpb, profile.bundle_b])
      · exact profile.free profile.c (by simp [hpe, profile.bundle_c])
  have hSy : profile.y ∉ X profile.a ∪ {profile.beta, profile.e} := by
    intro hyS
    rcases Finset.mem_union.mp hyS with hyA | hyBE
    · exact Finset.disjoint_left.mp (hXd profile.ab) hyA (by simp [profile.bundle_b])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hyBE
      rcases hyBE with hyb | hye
      · exact profile.pair_b_ne hyb
      · have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
        have hyC : profile.y ∈ X profile.c := by rw [hye]; simp [profile.bundle_c]
        exact Finset.disjoint_left.mp (hXd profile.bc) hyB hyC
  have hSd : profile.d ∉ X profile.a ∪ {profile.beta, profile.e} := by
    intro hdS
    rcases Finset.mem_union.mp hdS with hdA | hdBE
    · exact Finset.disjoint_left.mp (hXd profile.ac) hdA (by simp [profile.bundle_c])
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hdBE
      rcases hdBE with hdb | hde
      · have hdB : profile.d ∈ X profile.b := by rw [hdb]; simp [profile.bundle_b]
        have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
        exact Finset.disjoint_left.mp (hXd profile.bc) hdB hdC
      · exact profile.pair_c_ne hde
  have hdp : profile.d ≠ p := by
    intro heq
    exact profile.free profile.c (by simp [← heq, profile.bundle_c])
  have hdy : profile.d ≠ profile.y :=
    goods_ne_of_distinct_bundles X hXd profile.bc.symm
      (by simp [profile.bundle_c]) (by simp [profile.bundle_b])
  have hQd : Disjoint ({p, profile.y} : Finset Good) {profile.d} := by
    apply Finset.disjoint_singleton_right.mpr
    simp [hdp, hdy]
  have hQD : Disjoint ({p, profile.y} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ
    rcases hgQ with hgp | hgy
    · subst g
      exact hSp (hbest.1 hgD)
    · subst g
      exact hSy (hbest.1 hgD)
  have hdD : Disjoint ({profile.d} : Finset Good) D :=
    Finset.disjoint_singleton_left.mpr (fun hd => hSd (hbest.1 hd))
  have hSK : X profile.a ∪ {profile.beta, profile.e} ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgA | hgBE
    · exact profile.pair_a_subset_core hgA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hgBE
      simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
      tauto
  have hDK := hbest.1.trans hSK
  have hQK : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    simp [ThreePairProfile.core]
  have hdK : ({profile.d} : Finset Good) ⊆ profile.core := by
    simp [ThreePairProfile.core]
  have hstock : {p, profile.y} ∪ {profile.d} ∪ D ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hQK hdK) hDK
  have hQc : ({p, profile.y} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le p ({profile.y} : Finset Good)
  have hdc : ({profile.d} : Finset Good).card ≤ 2 := by simp
  have hDc : D.card ≤ 2 := hbest.2.1.le
  have hsafeQ := profile.core_small_safe v hv hXd hXe hmax {p, profile.y} hQc hQK
  have hsafed := profile.core_small_safe v hv hXd hXe hmax {profile.d} hdc hdK
  have hsafeD := profile.core_small_safe v hv hXd hXe hmax D hDc hDK
  have hcoverB : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b {profile.d} := by
    simpa only [value_singleton] using hfavorite
  have hpool : v profile.c p ≤ v profile.c profile.e :=
    pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
      profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c
  have heD : v profile.c profile.e ≤ value v profile.c D :=
    best_pair_covers_individuals v hnonneg profile.c _ D hbest profile.e (by simp)
  have hcoverQ : ∀ g ∈ ({p, profile.y} : Finset Good),
      v profile.c g ≤ value v profile.c D := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgp | hgy
    · subst g
      exact hpool.trans heD
    · subst g
      exact le_of_not_gt hbad
  have haccC : AcceptsThree v profile.c D {p, profile.y} {profile.d} D := by
    intro E hE g hg
    rcases hE with hEQ | hEd | hED
    · subst E
      exact deletion_bound_card_le_two v profile.c {p, profile.y} _
        (value_nonnegative v hnonneg profile.c D) hQc hcoverQ g hg
    · subst E
      exact singleton_safe v (fun i => value v i D)
        (fun i => value_nonnegative v hnonneg i D) profile.d profile.c g hg
    · subst E
      exact value_mono v hnonneg profile.c (Finset.erase_subset g D)
  apply one_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    hbSource hcSource w hw {p, profile.y} {profile.d} D hQd hQD hdD hstock
    hsafeQ hsafed hsafeD hactive
    (accepts_three_of_core_coverage v hnonneg profile.b profile.core {profile.d}
      {p, profile.y} {profile.d} D hcoverB hQc hdc hDc hQK hdK hDK) haccC
    (fun hreverse => (lt_asymm hbeforeB hreverse).elim)
    (fun hreverse => (lt_asymm hbeforeC hreverse).elim)

end EFXExcessFour

#print axioms EFXExcessFour.target_favourite_excludes_origin_residual
#print axioms EFXExcessFour.target_favourite_excludes_third_region
#print axioms EFXExcessFour.target_residual_pair_lt_favourite
#print axioms EFXExcessFour.foreign_displacement_best_pair_threshold
