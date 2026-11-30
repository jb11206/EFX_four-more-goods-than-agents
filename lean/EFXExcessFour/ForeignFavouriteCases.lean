module

public import EFXExcessFour.ForeignFavouritePaths
public import EFXExcessFour.ActiveGraph

/-!
# Instantiating the foreign-favourite menus

The two source configurations use the same physical guard completion,
with different nonlosing complementary pairs. The numerical and regional
premises below are derived from actual source displacements.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

theorem core_swapWithinC_eq (profile : ThreePairProfile X p) :
    profile.swapWithinC.core = profile.core := by
  ext g
  simp only [core, swapWithinC, swapBC, swapWithinB, swapAB, swapWithinA,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_plus_fresh_card (profile : ThreePairProfile X p)
    (g : Good) (hg : g ∉ X profile.a) : (X profile.a ∪ {g}).card = 3 := by
  have hd : Disjoint (X profile.a) {g} := Finset.disjoint_singleton_right.mpr hg
  rw [Finset.card_union_of_disjoint hd]
  simp [profile.bundle_a, profile.pair_a_ne]

set_option maxHeartbeats 400000 in
theorem complementary_foreign_geometry (profile : ThreePairProfile X p) :
    Disjoint profile.forkTriple {profile.y, profile.e} ∧
    Disjoint profile.forkTriple {profile.d, p} ∧
    Disjoint ({profile.y, profile.e} : Finset Good) {profile.d, p} ∧
    profile.forkTriple ∪ {profile.y, profile.e} ∪ {profile.d, p} = profile.core ∧
    profile.forkTriple.card = 3 ∧
    ({profile.y, profile.e} : Finset Good).card = 2 ∧
    profile.d ∉ profile.forkTriple ∧
    profile.d ∉ ({p, profile.y} : Finset Good) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [forkTriple, profile.bundle_a, Finset.disjoint_union_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [forkTriple, profile.bundle_a, Finset.disjoint_union_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · ext g
    clear hnames
    simp only [forkTriple, profile.bundle_a, core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · apply profile.pair_plus_fresh_card
    simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · have hye : profile.y ≠ profile.e := by aesop
    simp [hye]
  · simp only [forkTriple, profile.bundle_a, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop

end ThreePairProfile

/-- A triple uses its three explicit deletion inequalities. The remaining
two pair targets use individual core bounds against the actual assigned row. -/
theorem accepts_triple_and_core_pairs
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (p : Good) (profile : ThreePairProfile X p)
    (i : Fin n) (own T R F : Finset Good)
    (hRc : R.card ≤ 2) (hFc : F.card ≤ 2)
    (hRK : R ⊆ profile.core) (hFK : F ⊆ profile.core)
    (hT : ∀ g ∈ T, value v i (T.erase g) ≤ value v i own)
    (hcore : ∀ g ∈ profile.core, v i g ≤ value v i own) :
    AcceptsThree v i own T R F := by
  intro S hS g hg
  rcases hS with hST | hSR | hSF
  · subst S
    exact hT g hg
  · subst S
    exact deletion_bound_card_le_two v i R _ (value_nonnegative v hv i own)
      hRc (fun z hz => hcore z (hRK hz)) g hg
  · subst S
    exact deletion_bound_card_le_two v i F _ (value_nonnegative v hv i own)
      hFc (fun z hz => hcore z (hFK hz)) g hg

/-- The strict best-pair displacement test bounds every actual pair in the
four-good residual stock, and in particular each deletion of either triple. -/
theorem foreign_residual_all_pairs_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.d) :
    (∀ E, E ⊆ X profile.a ∪ {profile.beta, profile.e} → E.card = 2 →
      value v profile.c E < v profile.c profile.y) ∧
    (∀ g ∈ X profile.a ∪ {profile.beta, profile.e}, v profile.c g < v profile.c profile.y) := by
  obtain ⟨D, hbest⟩ := exists_best_pair_within v profile.c
    (X profile.a ∪ {profile.beta, profile.e})
    ⟨X profile.a, Finset.subset_union_left,
      by simp [profile.bundle_a, profile.pair_a_ne]⟩
  have hlt := foreign_displacement_best_pair_threshold v hv X hXd hXe hmax p profile
    hbSource hcSource w hw hactive hbeforeB hbeforeC hfavorite D hbest
  exact best_pair_strict_menu_bound v (positive_nonnegative v hv) profile.c _ D hbest _ hlt

set_option maxHeartbeats 1000000 in
/-- Complementary foreign favourites force a complete EFX allocation. All
source bounds, guard ancestry exclusions, private entries, and exchanges
are derived here from the specified original maximum and active endpoint. -/
theorem complementary_foreign_favourite_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.d)
    (hfavoriteC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.y) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  let T := profile.forkTriple
  let Q : Finset Good := {p, profile.y}
  let R : Finset Good := {profile.y, profile.e}
  let F : Finset Good := {profile.d, p}
  obtain ⟨hTR, hTF, hRF, hpartition, hTcard, hRcard, hdT, hdQ⟩ :=
    profile.complementary_foreign_geometry
  obtain ⟨hTQ, hTC, hQC⟩ := profile.fork_disjoint hXd
  have hAsub : X profile.a ⊆ T := Finset.subset_union_left
  have hTK : T ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hRK : R ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
  have hFK : F ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_right _ hg
  have hQK : Q ⊆ profile.core := by simp [Q, ThreePairProfile.core]
  have hQc : Q.card ≤ 2 := profile.fork_pair_card.le
  have hFc : F.card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({p} : Finset Good)
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hnotBw : ¬ Relation.ReflTransGen (Envy v X) profile.b w := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
      ⟨w, profile.y, hreturn, by simp [profile.bundle_b], hactive⟩
  have hnotCw : ¬ Relation.ReflTransGen (Envy v X) profile.c w :=
    target_favourite_excludes_third_region v hv X hXd hXe hmax p profile haSource hbSource
      w hactive hbeforeB profile.d (by simp [profile.bundle_c]) hfavoriteB
  have hpairC := (foreign_residual_all_pairs_bound v hv X hXd hXe hmax p profile
    hbSource hcSource w hw hactive hbeforeB hbeforeC hfavoriteB).1
  have hRfloor : value v profile.c (X profile.c) ≤ value v profile.c R := by
    have hdy := hfavoriteC profile.d (by simp [ThreePairProfile.core])
    have hye : profile.y ≠ profile.e := Finset.card_pair_eq_two_iff.mp hRcard
    have h1 : value v profile.c (X profile.c) = v profile.c profile.d + v profile.c profile.e := by
      simp [profile.bundle_c, value, profile.pair_c_ne]
    have h2 : value v profile.c R = v profile.c profile.y + v profile.c profile.e := by
      simp [R, value, hye]
    rw [h1, h2]
    linarith
  have hDcard : ∀ ell ∈ T, (T.erase ell).card = 2 := by
    intro ell hell
    rw [Finset.card_erase_of_mem hell, hTcard]
  have hcoreA : ∀ g ∈ profile.core, v profile.a g ≤ value v profile.a T := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans
      (value_mono v hnonneg profile.a hAsub)
  have hcoreR : ∀ g ∈ profile.core, v profile.c g ≤ value v profile.c R := by
    intro g hg
    exact (hfavoriteC g hg).trans (individual_le_pair_left v hnonneg profile.c profile.y profile.e)
  have hcoreF : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b F := by
    intro g hg
    exact (hfavoriteB g hg).trans (individual_le_pair_left v hnonneg profile.b profile.d p)
  have htailR : ∀ ell ∈ T, value v profile.c (T.erase ell) ≤ value v profile.c R := by
    intro ell hell
    have hDS : T.erase ell ⊆ X profile.a ∪ {profile.beta, profile.e} := by
      intro g hg
      have hgT := Finset.erase_subset ell T hg
      rcases Finset.mem_union.mp hgT with hgA | hgBeta
      · exact Finset.mem_union_left _ hgA
      · exact Finset.mem_union_right _ (Finset.mem_insert.mpr
          (Or.inl (Finset.mem_singleton.mp hgBeta)))
    exact (hpairC _ hDS (hDcard ell hell)).le.trans
      (individual_le_pair_left v hnonneg profile.c profile.y profile.e)
  have htailF : ∀ ell ∈ T, value v profile.b (T.erase ell) ≤ value v profile.b F := by
    intro ell hell
    have hbound := target_residual_pair_lt_favourite v hv X hXd hXe hmax p profile
      hbSource hcSource w hw hactive hbeforeB profile.d hfavoriteB (T.erase ell)
      (Finset.erase_subset ell T) (hDcard ell hell).le
    exact hbound.le.trans (individual_le_pair_left v hnonneg profile.b profile.d p)
  have haccA : AcceptsThree v profile.a T T R F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.a T T R F
      hRcard.le hFc hRK hFK (fun ell _ => value_mono v hnonneg profile.a (Finset.erase_subset ell T)) hcoreA
  have haccR : AcceptsThree v profile.c R T R F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.c R T R F
      hRcard.le hFc hRK hFK htailR hcoreR
  have haccF : AcceptsThree v profile.b F T R F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.b F T R F
      hRcard.le hFc hRK hFK htailF hcoreF
  let q := profile.swapBC
  have hK : q.core = profile.core := profile.core_swapBC_eq
  have hQKq : Q ⊆ q.core := hQK.trans hK.symm.le
  have hTKq : T ⊆ q.core := hTK.trans hK.symm.le
  have hdKq : profile.d ∈ q.core := by rw [hK]; simp [ThreePairProfile.core]
  have hfavoriteQ : ∀ g ∈ q.core, v q.c g ≤ v q.c profile.d := by
    intro g hg
    exact hfavoriteB g (by simpa only [hK] using hg)
  have hguardExclusive : ∀ i, i ≠ q.a → i ≠ q.b → i ≠ q.c →
      ∀ ell ∈ T, value v i (X i) < value v i (T.erase ell) →
      (¬ Relation.ReflTransGen (Envy v X) q.b i) ∧
      (¬ Relation.ReflTransGen (Envy v X) q.c i) := by
    intro i _ _ _ ell hell hguard
    constructor
    · intro hCi
      exact foreign_guard_region_exclusion v hv X hXd hXe hmax p q hbSource w hw
        hnotCw Q T profile.d hQKq hTKq hdKq hQc hTcard.le hTQ.symm hdQ hdT
        hactive hbeforeB hfavoriteQ i hCi ell hell hguard
    · intro hBi
      have hDold : T.erase ell ⊆ X profile.b ∪ X profile.a := by
        intro g hg
        have hgT := Finset.erase_subset ell T hg
        rcases Finset.mem_union.mp hgT with hgA | hgBeta
        · exact Finset.mem_union_right _ hgA
        · have hgb := Finset.mem_singleton.mp hgBeta
          subst g
          exact Finset.mem_union_left _ (by simp [profile.bundle_b])
      have hyNot : profile.y ∉ T.erase ell := by
        intro hyD
        exact Finset.disjoint_left.mp hTQ (Finset.erase_subset ell T hyD) (by simp)
      have hbound := regional_residual_pair_bound v hv X hXd hXe hmax p profile.swapAB
        hcSource w hw profile.y (by simp [ThreePairProfile.swapAB, profile.bundle_b])
        hactive i hBi (T.erase ell) hDold (hDcard ell hell).le hyNot
      exact (not_lt_of_ge hbound) hguard
  exact foreign_favourite_menu_completion v hv X hXd hXe hmax p q
    haSource hcSource hbSource w hw T Q R (X profile.c) profile.d p hAsub hTcard hRcard
    (hpartition.trans hK.symm) hTR hTF hRF hQKq
    (profile.pair_c_subset_core.trans hK.symm.le) hQc hCc hTQ hTC hQC
    hactive hRfloor le_rfl hbeforeB hfavoriteQ haccA haccR haccF hguardExclusive

set_option maxHeartbeats 1200000 in
/-- A common favourite in the third pair also forces a complete EFX
allocation. The low-entry completion retains the target's old pair; the
high-entry test replaces it by a weakly better pair containing its favourite. -/
theorem common_foreign_favourite_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.d)
    (hfavoriteC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  let T := X profile.a ∪ {profile.e}
  let Q : Finset Good := {p, profile.y}
  let Rhigh : Finset Good := {profile.d, profile.beta}
  let F : Finset Good := {profile.d, p}
  obtain ⟨hQR, hQT, hRT, _, hTB, hTF, hBF, hpartition⟩ := profile.a_spoke_triple_geometry
  have heA : profile.e ∉ X profile.a := by
    intro he
    exact Finset.disjoint_left.mp (hXd profile.ac) he (by simp [profile.bundle_c])
  have hTcard : T.card = 3 := profile.pair_plus_fresh_card profile.e heA
  have hBcard : (X profile.b).card = 2 := by simp [profile.bundle_b, profile.pair_b_ne]
  have hAsub : X profile.a ⊆ T := Finset.subset_union_left
  have hTK : T ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hQK : Q ⊆ profile.core := by simp [Q, ThreePairProfile.core]
  have hRhighK : Rhigh ⊆ profile.core := by
    intro g hg
    simp only [Rhigh, Finset.mem_insert, Finset.mem_singleton] at hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hFK : F ⊆ profile.core := by
    intro g hg
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hQc : Q.card ≤ 2 := profile.fork_pair_card.le
  have hRhighC : Rhigh.card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({profile.beta} : Finset Good)
  have hFc : F.card ≤ 2 := by
    simpa only [Finset.card_singleton] using
      Finset.card_insert_le profile.d ({p} : Finset Good)
  have hdT : profile.d ∉ T := by
    intro hd
    exact Finset.disjoint_left.mp hTF hd (by simp)
  have hdQ : profile.d ∉ Q := by
    intro hd
    exact Finset.disjoint_left.mp hQR hd (by simp)
  have hnotBw : ¬ Relation.ReflTransGen (Envy v X) profile.b w := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
      ⟨w, profile.y, hreturn, by simp [profile.bundle_b], hactive⟩
  have hnotCw : ¬ Relation.ReflTransGen (Envy v X) profile.c w :=
    target_favourite_excludes_third_region v hv X hXd hXe hmax p profile haSource hbSource
      w hactive hbeforeB profile.d (by simp [profile.bundle_c]) hfavoriteB
  have hyD : v profile.b profile.y ≤ v profile.b profile.d :=
    hfavoriteB profile.y (by simp [ThreePairProfile.core])
  have hdb : profile.d ≠ profile.beta :=
    goods_ne_of_distinct_bundles X hXd profile.bc.symm
      (by simp [profile.bundle_c]) (by simp [profile.bundle_b])
  have hBsum : value v profile.b (X profile.b) = v profile.b profile.y + v profile.b profile.beta := by
    simp [profile.bundle_b, value, profile.pair_b_ne]
  have hCsum : value v profile.b (X profile.c) = v profile.b profile.d + v profile.b profile.e := by
    simp [profile.bundle_c, value, profile.pair_c_ne]
  have heBeta : v profile.b profile.e ≤ v profile.b profile.beta := by
    have hCbound := le_of_not_gt (hcSource profile.b)
    change value v profile.b (X profile.c) ≤ value v profile.b (X profile.b) at hCbound
    rw [hBsum, hCsum] at hCbound
    linarith
  have hRhighFloor : value v profile.b (X profile.b) ≤ value v profile.b Rhigh := by
    have hRsum : value v profile.b Rhigh = v profile.b profile.d + v profile.b profile.beta := by
      simp [Rhigh, value, hdb]
    rw [hBsum, hRsum]
    linarith
  have hbaseBound : value v profile.b (X profile.a) ≤ v profile.b profile.d :=
    (target_residual_pair_lt_favourite v hv X hXd hXe hmax p profile hbSource hcSource
      w hw hactive hbeforeB profile.d hfavoriteB (X profile.a) Finset.subset_union_left
      (by simp [profile.bundle_a, profile.pair_a_ne])).le
  have hspokeBound : ∀ z ∈ X profile.a, value v profile.b {z, profile.e} ≤ v profile.b profile.d := by
    intro z hz
    have hzb : z ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab hz
      (by simp [profile.bundle_b])
    have hze : z ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac hz
      (by simp [profile.bundle_c])
    have hsub : ({z, profile.beta} : Finset Good) ⊆ X profile.a ∪ {profile.beta} := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hgz | hgb
      · subst g
        exact Finset.mem_union_left _ hz
      · subst g
        simp
    have hcard : ({z, profile.beta} : Finset Good).card ≤ 2 := by
      simp [hzb]
    have hpair := target_residual_pair_lt_favourite v hv X hXd hXe hmax p profile
      hbSource hcSource w hw hactive hbeforeB profile.d hfavoriteB {z, profile.beta} hsub hcard
    have hmono : value v profile.b {z, profile.e} ≤ value v profile.b {z, profile.beta} := by
      simpa [value, hze, hzb] using add_le_add_left heBeta (v profile.b z)
    exact hmono.trans hpair.le
  have hTshape : T = {profile.x, profile.alpha, profile.e} := by
    ext g
    simp only [T, profile.bundle_a, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hxe : profile.x ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hae : profile.alpha ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have htailB : ∀ ell ∈ T, value v profile.b (T.erase ell) ≤ value v profile.b (X profile.b) := by
    intro ell hell
    have htail : value v profile.b (T.erase ell) ≤ v profile.b profile.d := by
      rw [hTshape] at hell ⊢
      exact triple_deletion_bound_at_observer v profile.b profile.x profile.alpha profile.e _
        profile.pair_a_ne hxe hae (by simpa only [profile.bundle_a] using hbaseBound)
        (hspokeBound profile.x (by simp [profile.bundle_a]))
        (hspokeBound profile.alpha (by simp [profile.bundle_a])) ell hell
    exact htail.trans (profile.core_individual_bound v hv hXd hXe hmax profile.b profile.d
      (by simp [ThreePairProfile.core]))
  have hpairC := (foreign_residual_all_pairs_bound v hv X hXd hXe hmax p profile
    hbSource hcSource w hw hactive hbeforeB hbeforeC hfavoriteB).1
  have htailF : ∀ ell ∈ T, value v profile.c (T.erase ell) ≤ value v profile.c F := by
    intro ell hell
    have hDS : T.erase ell ⊆ X profile.a ∪ {profile.beta, profile.e} := by
      intro g hg
      have hgT := Finset.erase_subset ell T hg
      rcases Finset.mem_union.mp hgT with hgA | hgE
      · exact Finset.mem_union_left _ hgA
      · have hge := Finset.mem_singleton.mp hgE
        subst g
        simp
    have hDcard : (T.erase ell).card = 2 := by rw [Finset.card_erase_of_mem hell, hTcard]
    exact (hpairC _ hDS hDcard).le.trans
      ((hfavoriteC profile.y (by simp [ThreePairProfile.core])).trans
        (individual_le_pair_left v hnonneg profile.c profile.d p))
  have hcoreA : ∀ g ∈ profile.core, v profile.a g ≤ value v profile.a T := by
    intro g hg
    exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g hg).trans
      (value_mono v hnonneg profile.a hAsub)
  have hcoreF : ∀ g ∈ profile.core, v profile.c g ≤ value v profile.c F := by
    intro g hg
    exact (hfavoriteC g hg).trans (individual_le_pair_left v hnonneg profile.c profile.d p)
  have haccA : AcceptsThree v profile.a T T (X profile.b) F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.a T T (X profile.b) F
      hBcard.le hFc profile.pair_b_subset_core hFK
      (fun ell _ => value_mono v hnonneg profile.a (Finset.erase_subset ell T)) hcoreA
  have haccB : AcceptsThree v profile.b (X profile.b) T (X profile.b) F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.b (X profile.b) T (X profile.b) F
      hBcard.le hFc profile.pair_b_subset_core hFK htailB
      (profile.core_individual_bound v hv hXd hXe hmax profile.b)
  have haccF : AcceptsThree v profile.c F T (X profile.b) F :=
    accepts_triple_and_core_pairs v hnonneg X p profile profile.c F T (X profile.b) F
      hBcard.le hFc profile.pair_b_subset_core hFK htailF hcoreF
  have hguardExclusive : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      ∀ ell ∈ T, value v i (X i) < value v i (T.erase ell) →
      (¬ Relation.ReflTransGen (Envy v X) profile.b i) ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.c i) := by
    intro i _ _ _ ell hell hguard
    constructor
    · intro hBi
      exact foreign_guard_region_exclusion v hv X hXd hXe hmax p profile hcSource w hw
        hnotBw Q T profile.d hQK hTK (by simp [ThreePairProfile.core]) hQc hTcard.le
        hQT hdQ hdT hactive hbeforeC hfavoriteC i hBi ell hell hguard
    · intro hCi
      let q := profile.swapBC
      have hK : q.core = profile.core := profile.core_swapBC_eq
      apply foreign_guard_region_exclusion v hv X hXd hXe hmax p q hbSource w hw
        hnotCw Q T profile.d (hQK.trans hK.symm.le) (hTK.trans hK.symm.le)
        _ hQc hTcard.le hQT hdQ hdT hactive hbeforeB _ i hCi ell hell hguard
      · rw [hK]
        simp [ThreePairProfile.core]
      · intro g hg
        exact hfavoriteB g (by simpa only [hK] using hg)
  exact foreign_favourite_menu_completion v hv X hXd hXe hmax p profile
    haSource hbSource hcSource w hw T Q (X profile.b) Rhigh profile.d p hAsub hTcard hBcard
    hpartition hTB hTF hBF hQK hRhighK hQc hRhighC hQT.symm hRT.symm hQR
    hactive le_rfl hRhighFloor hbeforeC hfavoriteC haccA haccB haccF hguardExclusive

/-- The two complete constructions exhaust the possible largest individual
at the third source, using the strict residual bounds from the actual
best-pair displacement. -/
theorem foreign_favourite_target_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.d)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    False := by
  have hS := (foreign_residual_all_pairs_bound v hv X hXd hXe hmax p profile
    hbSource hcSource w hw hactive hbeforeB hbeforeC hfavoriteB).2
  have hpE : v profile.c p ≤ v profile.c profile.e :=
    pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.c
      profile.d profile.e profile.pair_c_ne profile.bundle_c
  have hnotD : ∀ g ∈ profile.core, g ≠ profile.d → v profile.c g ≤ v profile.c profile.y := by
    intro g hg hgd
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgp | hgx | hga | hgy | hgb | hgD | hge
    · subst g
      exact hpE.trans (hS profile.e (by simp)).le
    · subst g
      exact (hS profile.x (by simp [profile.bundle_a])).le
    · subst g
      exact (hS profile.alpha (by simp [profile.bundle_a])).le
    · subst g
      exact le_rfl
    · subst g
      exact (hS profile.beta (by simp)).le
    · exact (hgd hgD).elim
    · subst g
      exact (hS profile.e (by simp)).le
  rcases le_total (v profile.c profile.d) (v profile.c profile.y) with hdy | hyd
  · have hfavoriteC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.y := by
      intro g hg
      by_cases hgd : g = profile.d
      · subst g
        exact hdy
      · exact hnotD g hg hgd
    exact hnone (complementary_foreign_favourite_completion v hv X hXd hXe hmax p profile
      haSource hbSource hcSource w hw hactive hbeforeB hbeforeC hfavoriteB hfavoriteC)
  · have hfavoriteC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d := by
      intro g hg
      by_cases hgd : g = profile.d
      · subst g
        exact le_rfl
      · exact (hnotD g hg hgd).trans hyd
    exact hnone (common_foreign_favourite_completion v hv X hXd hXe hmax p profile
      haSource hbSource hcSource w hw hactive hbeforeB hbeforeC hfavoriteB hfavoriteC)

/-- Every largest core good at the target source is the actual active
target. This also excludes ties by applying the same conclusion to another
maximizing physical good; genericity is not needed in this normalization. -/
theorem target_core_favourite_eq_active_target
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (f : Good) (hf : f ∈ profile.core)
    (hfavorite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b f) :
    f = profile.y := by
  have hresidual := target_favourite_excludes_origin_residual v hv X hXd hXe hmax p profile
    hbSource hcSource w hw hactive hbeforeB f hfavorite
  have hfp : f ≠ p := by
    intro heq
    subst f
    have hpool := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
    have hbetaFav : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.beta :=
      fun g hg => (hfavorite g hg).trans hpool
    exact target_favourite_excludes_origin_residual v hv X hXd hXe hmax p profile
      hbSource hcSource w hw hactive hbeforeB profile.beta hbetaFav (by simp)
  have hnotD : f ≠ profile.d := by
    intro heq
    subst f
    exact foreign_favourite_target_impossible v hv X hXd hXe hmax p profile
      haSource hbSource hcSource w hw hactive hbeforeB hbeforeC hfavorite hnone
  have hnotE : f ≠ profile.e := by
    intro heq
    subst f
    let q := profile.swapWithinC
    have hK : q.core = profile.core := profile.core_swapWithinC_eq
    apply foreign_favourite_target_impossible v hv X hXd hXe hmax p q
      haSource hbSource hcSource w hw hactive hbeforeB hbeforeC _ hnone
    intro g hg
    exact hfavorite g (by simpa only [hK] using hg)
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with hfp' | hfx | hfa | hfy | hfb | hfd | hfe
  · exact (hfp hfp').elim
  · exact (hresidual (by simp [hfx, profile.bundle_a])).elim
  · exact (hresidual (by simp [hfa, profile.bundle_a])).elim
  · exact hfy
  · exact (hresidual (by simp [hfb])).elim
  · exact (hnotD hfd).elim
  · exact (hnotE hfe).elim

/-- Full target-favourite normalization from the original active path and
the two stated priority comparisons. The complementary and common foreign
cases above are discharged by physical complete allocations. -/
theorem target_favourite_normalization
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hactive : value v w (X w) < value v w {p, profile.y})
    (hbeforeB : w < profile.b) (hbeforeC : w < profile.c)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∀ g ∈ profile.core, g ≠ profile.y → v profile.b g < v profile.b profile.y := by
  have hnonempty : profile.core.Nonempty := ⟨p, by simp [ThreePairProfile.core]⟩
  obtain ⟨f, hf, hmaxf⟩ := Finset.exists_max_image profile.core (v profile.b) hnonempty
  have hfy := target_core_favourite_eq_active_target v hv X hXd hXe hmax p profile
    haSource hbSource hcSource w hw hactive hbeforeB hbeforeC hnone f hf hmaxf
  subst f
  intro g hg hgy
  by_contra hbad
  have hfavoriteG : ∀ z ∈ profile.core, v profile.b z ≤ v profile.b g :=
    fun z hz => (hmaxf z hz).trans (le_of_not_gt hbad)
  exact hgy (target_core_favourite_eq_active_target v hv X hXd hXe hmax p profile
    haSource hbSource hcSource w hw hactive hbeforeB hbeforeC hnone g hg hfavoriteG)

end EFXExcessFour

#print axioms EFXExcessFour.foreign_residual_all_pairs_bound
#print axioms EFXExcessFour.complementary_foreign_favourite_completion
#print axioms EFXExcessFour.common_foreign_favourite_completion
#print axioms EFXExcessFour.target_favourite_normalization
