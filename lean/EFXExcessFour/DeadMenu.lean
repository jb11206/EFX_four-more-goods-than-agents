module

public import EFXExcessFour.ForkCompletion
public import EFXExcessFour.PrivateTransfers
public import EFXExcessFour.ForkBranches
public import EFXExcessFour.MarkedElimination

/-!
# Physical exchanges for the asymmetric dead-source menu

The exchanges in this file use actual source paths and physical core
partitions. The asymmetric interface does not itself assume a marked edge
or a comparison of the third source with the priority order.
-/

@[expose] public section

namespace EFXExcessFour

/-- The asymmetric interface records only actual exclusive endpoints,
regional comparisons and safety of B+alpha. It does not assume deadness,
markedness or a priority comparison. -/
structure AsymmetricMenuConfiguration
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  xi : Fin n
  zeta : Fin n
  source_a : ∀ i, ¬ Envy v X i profile.a
  source_b : ∀ i, ¬ Envy v X i profile.b
  source_c : ∀ i, ¬ Envy v X i profile.c
  xi_singleton : ∃ g, X xi = {g}
  zeta_singleton : ∃ g, X zeta = {g}
  reach_b_xi : Relation.ReflTransGen (Envy v X) profile.b xi
  reach_a_zeta : Relation.ReflTransGen (Envy v X) profile.a zeta
  not_a_xi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi
  not_c_xi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi
  not_b_zeta : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta
  not_c_zeta : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta
  gain_q : value v xi (X xi) < value v xi {p, profile.x}
  gain_p : value v zeta (X zeta) < value v zeta {p, profile.y}
  alpha_regional : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
    Relation.ReflTransGen (Envy v X) profile.c i) →
    ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i)
  beta_regional : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
    ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i)
  safe_triple : DeletionSafe v (fun i => value v i (X i))
    (insert profile.alpha (X profile.b))

/-- Two disjoint preferred core pairs at opposing old regions can be
installed simultaneously while retaining the third source's pair. -/
theorem opposing_disjoint_core_pairs_exclusion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ j, ¬ Envy v X j profile.c)
    (r s : Fin n) (hr : Relation.ReflTransGen (Envy v X) profile.a r)
    (hs : Relation.ReflTransGen (Envy v X) profile.b s)
    (hnotAS : ¬ Relation.ReflTransGen (Envy v X) profile.a s)
    (D E : Finset Good) (hDsub : D ⊆ X profile.a ∪ X profile.b)
    (hEsub : E ⊆ X profile.a ∪ X profile.b)
    (hDcard : D.card ≤ 2) (hEcard : E.card ≤ 2) (hDE : Disjoint D E)
    (hDgain : value v r (X r) < value v r D)
    (hEgain : value v s (X s) < value v s E) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hr
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hs
  have pc : SimpleDirectedPath (Envy v X) profile.c profile.c [profile.c] :=
    SimpleDirectedPath.single profile.c
  have hab : ∀ j, j ∈ left → j ∈ middle → False :=
    simple_paths_disjoint_of_unreachable pa pb hnotAS
  have hcLeft : profile.c ∉ left :=
    simple_path_avoids_distinct_source pa hcSource profile.ac
  have hcMiddle : profile.c ∉ middle :=
    simple_path_avoids_distinct_source pb hcSource profile.bc
  have hac : ∀ j, j ∈ left → j ∈ [profile.c] → False := by
    intro j hjL hjC
    have hj : j = profile.c := List.mem_singleton.mp hjC
    subst j
    exact hcLeft hjL
  have hbc : ∀ j, j ∈ middle → j ∈ [profile.c] → False := by
    intro j hjM hjC
    have hj : j = profile.c := List.mem_singleton.mp hjC
    subst j
    exact hcMiddle hjM
  have hABcore : X profile.a ∪ X profile.b ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact profile.pair_a_subset_core hg
    · exact profile.pair_b_subset_core hg
  have hDcore := hDsub.trans hABcore
  have hEcore := hEsub.trans hABcore
  have hdisjC : ∀ F : Finset Good, F ⊆ X profile.a ∪ X profile.b →
      Disjoint F (X profile.c) := by
    intro F hF
    apply Finset.disjoint_left.mpr
    intro g hgF hgC
    rcases Finset.mem_union.mp (hF hgF) with hgA | hgB
    · exact Finset.disjoint_left.mp (hXd profile.ac) hgA hgC
    · exact Finset.disjoint_left.mp (hXd profile.bc) hgB hgC
  have hsubset : D ∪ E ∪ X profile.c ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact hDcore hg
      · exact hEcore hg
    · exact profile.pair_c_subset_core hg
  have hsmallSafe : ∀ F : Finset Good, F ⊆ profile.core → F.card ≤ 2 →
      DeletionSafe v (fun j => value v j (X j)) F := by
    intro F hF hcard j g hg
    exact deletion_bound_card_le_two v j F _ (value_nonnegative v hnonneg j (X j))
      hcard (fun z hz => profile.core_individual_bound v hv hXd hXe hmax j z (hF hz))
      g hg
  have hDsafe := hsmallSafe D hDcore hDcard
  have hEsafe := hsmallSafe E hEcore hEcard
  have hCsafe := old_bundle_safe v X hXe profile.c
  have haccD := accepts_three_of_old_floor v _ D E (X profile.c) D
    hDsafe hEsafe hCsafe r hDgain.le
  have haccE := accepts_three_of_old_floor v _ D E (X profile.c) E
    hDsafe hEsafe hCsafe s hEgain.le
  have haccC := accepts_three_of_old_floor v _ D E (X profile.c) (X profile.c)
    hDsafe hEsafe hCsafe profile.c le_rfl
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    r s profile.c left middle [profile.c] pa pb pc hab hac hbc
    D E (X profile.c) hDE (hdisjC D hDsub) (hdisjC E hEsub) hsubset
    hDsafe hEsafe hCsafe haccD haccE haccC r
    (fun _ => hDgain.le) (fun _ => hEgain.le) (fun _ => le_rfl)
  exact Or.inl ⟨rfl, hDgain⟩

/-- An alpha cross preferred at an old row can be reached only from b when
the a- and c-region bounds hold. -/
theorem alpha_cross_exclusive_b
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i))
    (i : Fin n) (z : Good) (hz : z ∈ X profile.b)
    (hgain : value v i (X i) < value v i {profile.alpha, z}) :
    Relation.ReflTransGen (Envy v X) profile.b i ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.a i ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
  have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
    intro hpath
    exact (not_le_of_gt hgain) (hAlpha i (Or.inl hpath) z hz)
  have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
    intro hpath
    exact (not_le_of_gt hgain) (hAlpha i (Or.inr hpath) z hz)
  refine ⟨?_, hnotA, hnotC⟩
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with ha | hb | hc
  · exact False.elim (hnotA ha)
  · exact hb
  · exact False.elim (hnotC hc)

/-- The symmetric regional statement for a preferred beta cross. -/
theorem beta_cross_exclusive_a
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hBeta : ∀ i, (Relation.ReflTransGen (Envy v X) profile.b i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i))
    (i : Fin n) (z : Good) (hz : z ∈ X profile.a)
    (hgain : value v i (X i) < value v i {profile.beta, z}) :
    Relation.ReflTransGen (Envy v X) profile.a i ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.b i ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
  exact alpha_cross_exclusive_b v hv X hXd hXe hmax p profile.swapAB hBeta i z hz hgain

/-- The two opposite crossed pairs cannot both be preferred. Their
exclusive regions supply disjoint paths, and the physical pairs are disjoint. -/
theorem cross_bounds_force_unpreferred_cross
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ j, ¬ Envy v X j profile.c)
    (hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i))
    (hBeta : ∀ i, (Relation.ReflTransGen (Envy v X) profile.b i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i)) :
    (∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)) ∨
      (∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i)) := by
  classical
  by_cases hD : ∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)
  · exact Or.inl hD
  · right
    by_contra hE
    obtain ⟨r, hr⟩ := not_forall.mp hD
    obtain ⟨s, hs⟩ := not_forall.mp hE
    have hDgain := lt_of_not_ge hr
    have hEgain := lt_of_not_ge hs
    have hx : profile.x ∈ X profile.a := by simp [profile.bundle_a]
    have hy : profile.y ∈ X profile.b := by simp [profile.bundle_b]
    have ha : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
    have hb : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
    have hDgain' : value v r (X r) < value v r {profile.beta, profile.x} := by
      simpa only [Finset.pair_comm profile.beta profile.x] using hDgain
    have hrex := beta_cross_exclusive_a v hv X hXd hXe hmax p profile hBeta
      r profile.x hx hDgain'
    have hsex := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile hAlpha
      s profile.y hy hEgain
    have hDsub : ({profile.x, profile.beta} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        exact Finset.mem_union_left _ hx
      · subst g
        exact Finset.mem_union_right _ hb
    have hEsub : ({profile.alpha, profile.y} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        exact Finset.mem_union_left _ ha
      · subst g
        exact Finset.mem_union_right _ hy
    have hDcard : ({profile.x, profile.beta} : Finset Good).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le profile.x ({profile.beta} : Finset Good)
    have hEcard : ({profile.alpha, profile.y} : Finset Good).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le profile.alpha ({profile.y} : Finset Good)
    have hDE : Disjoint ({profile.x, profile.beta} : Finset Good) {profile.alpha, profile.y} := by
      apply Finset.disjoint_left.mpr
      intro g hgD hgE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgD hgE
      rcases hgD with hgx | hgb
      · subst g
        rcases hgE with hxa | hxy
        · exact profile.pair_a_ne hxa
        · exact Finset.disjoint_left.mp (hXd profile.ab) hx (hxy.symm ▸ hy)
      · subst g
        rcases hgE with hba | hby
        · exact Finset.disjoint_left.mp (hXd profile.ab) (hba.symm ▸ ha) hb
        · exact profile.pair_b_ne hby.symm
    exact opposing_disjoint_core_pairs_exclusion v hv X hXd hXe hmax p profile hcSource
      r s hrex.1 hsex.1 hsex.2.1 {profile.x, profile.beta} {profile.alpha, profile.y}
      hDsub hEsub hDcard hEcard hDE hDgain hEgain

/-- The shared residual pair is globally unpreferred once both regional
families of bounds hold. -/
theorem cross_bounds_alpha_beta
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hAlpha : ∀ i, (Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i) →
      ∀ z ∈ X profile.b, value v i {profile.alpha, z} ≤ value v i (X i))
    (hBeta : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i)) :
    ∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i) := by
  intro i
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with ha | hb | hc
  · exact hAlpha i (Or.inl ha) profile.beta (by simp [profile.bundle_b])
  · have hbound := hBeta i hb profile.alpha (by simp [profile.bundle_a])
    simpa only [Finset.pair_comm profile.beta profile.alpha] using hbound
  · exact hAlpha i (Or.inr hc) profile.beta (by simp [profile.bundle_b])

/-- A preferred pool-x endpoint differs from b whenever the beta-x
residual pair is tolerated there; the source's pool-bottom bound enforces this. -/
theorem preferred_pool_pair_not_b
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (xi : Fin n) (hgain : value v xi (X xi) < value v xi {p, profile.x})
    (hresidual : value v xi {profile.beta, profile.x} ≤ value v xi (X xi)) :
    xi ≠ profile.b := by
  intro heq
  subst xi
  have hp := pair_owner_free_good_bound v hv X hXd hXe hmax p profile.free
    profile.b profile.y profile.beta profile.pair_b_ne profile.bundle_b
  have hpx : p ≠ profile.x := profile.pool_ne_allocatedCore profile.x (by simp [ThreePairProfile.allocatedCore])
  have hbx : profile.beta ≠ profile.x := by
    intro heq
    have h := profile.distinct
    simp [heq] at h
  have hP : value v profile.b {p, profile.x} = v profile.b p + v profile.b profile.x := by
    simp [value, hpx]
  have hR : value v profile.b {profile.beta, profile.x} =
      v profile.b profile.beta + v profile.b profile.x := by
    simp [value, hbx]
  rw [hP] at hgain
  rw [hR] at hresidual
  linarith

/-- The asymmetric triple, opposite pool pair and retained C-pair form
a partition of the seven physical core goods. -/
theorem asymmetric_menu_inventory
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p) :
    Disjoint (insert profile.alpha (X profile.b)) ({p, profile.x} : Finset Good) ∧
      Disjoint (insert profile.alpha (X profile.b)) (X profile.c) ∧
      Disjoint ({p, profile.x} : Finset Good) (X profile.c) ∧
      insert profile.alpha (X profile.b) ∪ {p, profile.x} ∪ X profile.c = profile.core := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro g hgT hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgP
    rcases hgP with hgp | hgx
    · subst g
      rcases Finset.mem_insert.mp hgT with hpa | hpb
      · exact profile.free profile.a
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.a) hpa.symm) haA)
      · exact profile.free profile.b hpb
    · subst g
      rcases Finset.mem_insert.mp hgT with hxa | hxb
      · exact profile.pair_a_ne hxa
      · exact Finset.disjoint_left.mp (hXd profile.ab) hxA hxb
  · apply Finset.disjoint_left.mpr
    intro g hgT hgC
    rcases Finset.mem_insert.mp hgT with hga | hgB
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) haA hgC
    · exact Finset.disjoint_left.mp (hXd profile.bc) hgB hgC
  · apply Finset.disjoint_left.mpr
    intro g hgP hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgP
    rcases hgP with hgp | hgx
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hxA hgC
  · ext g
    simp only [ThreePairProfile.core, profile.bundle_b, profile.bundle_c,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The asymmetric safe menu forces a common dominant C-good at zeta, a
and c. The statement derives the complete six-row menu rejection table
through the previously constructed physical allocations. -/
theorem asymmetric_menu_dominance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (xi zeta : Fin n) (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a zeta left)
    (pb : SimpleDirectedPath (Envy v X) profile.b xi right)
    (hdisjoint : ∀ j, j ∈ left → j ∈ right → False)
    (hcL : profile.c ∉ left) (hcR : profile.c ∉ right)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b)))
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x}) :
    ∃ d e, d ≠ e ∧ X profile.c = {d, e} ∧
      ∀ i, i = zeta ∨ i = profile.a ∨ i = profile.c →
        value v i (insert profile.alpha (X profile.b)) < v i d ∧
        value v i {p, profile.x} < v i d ∧ v i e < v i d := by
  classical
  have hnonneg := positive_nonnegative v hv
  let T : Finset Good := insert profile.alpha (X profile.b)
  let q := profile.swapAB
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hpX : p ≠ profile.x := profile.pool_ne_allocatedCore profile.x
    (by simp [ThreePairProfile.allocatedCore])
  obtain ⟨hTP, hTC, hPC, hpart⟩ := asymmetric_menu_inventory X hXd p profile
  have hpartition : T ∪ {p, profile.x} ∪ X profile.c = q.core :=
    hpart.trans profile.core_swapAB_eq.symm
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hxCore : profile.x ∈ profile.core := profile.pair_a_subset_core hxA
  have hPsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.x hpCore hxCore
  have hsourceT : value v profile.b (X profile.b) ≤ value v profile.b T :=
    value_mono v hnonneg profile.b (Finset.subset_insert _ _)
  have hdisjoint' : ∀ j, j ∈ right → j ∈ left → False := by
    intro j hjR hjL
    exact hdisjoint j hjL hjR
  have hunique := opposing_menu_unique_acceptance v hnonneg X hXd hXe p q hnone
    zeta xi right left pb pa hdisjoint' hcR hcL T {p, profile.x}
    hTP hTC hPC hpartition hTsafe hPsafe hsourceT hxiGain.le
  have hbL : profile.b ∉ left := by
    intro hb
    exact hdisjoint profile.b hb pb.start_mem
  have hreject : ∀ i, i = zeta ∨ i = q.b ∨ i = q.c →
      ¬ AcceptsThree v i T T {p, profile.x} (X q.c) ∧
      ¬ AcceptsThree v i {p, profile.x} T {p, profile.x} (X q.c) := by
    intro i hi
    exact ⟨(hunique i hi).1, (hunique i hi).2.1⟩
  rcases lt_or_gt_of_ne (generic_individual_values_ne v hgeneric zeta
    profile.d profile.e profile.pair_c_ne) with hde | hed
  · have hC : X q.c = {profile.e, profile.d} := by
      have hqc : q.c = profile.c := rfl
      rw [hqc, Finset.pair_comm profile.e profile.d]
      exact profile.bundle_c
    have hTC' : Disjoint T ({profile.e, profile.d} : Finset Good) := by
      rw [← hC]
      exact hTC
    have hPC' : Disjoint ({p, profile.x} : Finset Good) {profile.e, profile.d} := by
      rw [← hC]
      exact hPC
    have hpartition' : T ∪ {p, profile.x} ∪ {profile.e, profile.d} = q.core := by
      rw [← hC]
      exact hpartition
    refine ⟨profile.e, profile.d, profile.pair_c_ne.symm, hC, ?_⟩
    exact opposing_menu_common_favourite v hv hgeneric X hXd hXe hmax p q hnone
      zeta left pa hbL hcL T p profile.x profile.e profile.d hpX profile.pair_c_ne.symm
      hC hTP hTC' hPC' hpartition' hTsafe hsourceT hreject hde
  · have hTC' : Disjoint T ({profile.d, profile.e} : Finset Good) := by
      rw [← profile.bundle_c]
      exact hTC
    have hPC' : Disjoint ({p, profile.x} : Finset Good) {profile.d, profile.e} := by
      rw [← profile.bundle_c]
      exact hPC
    have hpartition' : T ∪ {p, profile.x} ∪ {profile.d, profile.e} = q.core := by
      rw [← profile.bundle_c]
      exact hpartition
    refine ⟨profile.d, profile.e, profile.pair_c_ne, profile.bundle_c, ?_⟩
    exact opposing_menu_common_favourite v hv hgeneric X hXd hXe hmax p q hnone
      zeta left pa hbL hcL T p profile.x profile.d profile.e hpX profile.pair_c_ne
      profile.bundle_c hTP hTC' hPC' hpartition' hTsafe hsourceT hreject hed

/-- Covering a dominant item covers every deletion in its two subordinate
menu blocks and in its own physical pair. -/
theorem accepts_dominated_three_menu
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (T P D : Finset Good) (d e : Good)
    (hT : value v i T ≤ v i d) (hP : value v i P ≤ v i d)
    (he : v i e ≤ v i d) (hD : v i d ≤ value v i D) :
    AcceptsThree v i D T P {d, e} := by
  intro S hS g hg
  rcases hS with hST | hSP | hSC
  · subst S
    exact (value_mono v hv i (Finset.erase_subset g T)).trans (hT.trans hD)
  · subst S
    exact (value_mono v hv i (Finset.erase_subset g P)).trans (hP.trans hD)
  · subst S
    exact (pair_deletion_bound_at_observer v i d e (v i d) (hv i d) le_rfl he g hg).trans hD

/-- In the asymmetric menu, every singleton on a b-to-xi old path lies
strictly below the common dominant C-good at observer c. The high case is
closed by two detached suffixes and a complete five-row physical allocation. -/
theorem asymmetric_private_entry_low
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ j, ¬ Envy v X j profile.a)
    (hbSource : ∀ j, ¬ Envy v X j profile.b)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (xi zeta : Fin n) (hzetaEnvied : ∃ j, Envy v X j zeta)
    (hnotBzeta : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta)
    (hnotCxi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi)
    (hnotCzeta : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b)))
    (d e : Good) (hC : X profile.c = {d, e})
    (hTzeta : value v zeta (insert profile.alpha (X profile.b)) ≤ v zeta d)
    (hQzeta : value v zeta {p, profile.x} ≤ v zeta d)
    (hezeta : v zeta e ≤ v zeta d)
    (hTc : value v profile.c (insert profile.alpha (X profile.b)) ≤ v profile.c d)
    (hQc : value v profile.c {p, profile.x} ≤ v profile.c d)
    (hec : v profile.c e ≤ v profile.c d)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hbEntry : Relation.ReflTransGen (Envy v X) profile.b entry)
    (hentryXi : Relation.ReflTransGen (Envy v X) entry xi) :
    v profile.c rho < v profile.c d := by
  classical
  by_contra hbad
  have hhigh : v profile.c d ≤ v profile.c rho := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  let T : Finset Good := insert profile.alpha (X profile.b)
  let q := profile.swapAB
  obtain ⟨hTP, hTC, hPC, hpart⟩ := asymmetric_menu_inventory X hXd p profile
  have hpartition : T ∪ {p, profile.x} ∪ X profile.c = q.core :=
    hpart.trans profile.core_swapAB_eq.symm
  obtain ⟨entryT, tau, hTau, hgainA, _, hentryZeta, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile
      haSource hbSource zeta hzetaEnvied hnotBzeta hnotCzeta
  obtain ⟨left, pathR⟩ := exists_simple_directed_path (Envy v X) hentryXi
  obtain ⟨right, pathT⟩ := exists_simple_directed_path (Envy v X) hentryZeta
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hxCore : profile.x ∈ profile.core := by simp [ThreePairProfile.core]
  have hQsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.x hpCore hxCore
  have hsourceT : value v profile.b (X profile.b) ≤ value v profile.b T :=
    value_mono v hnonneg profile.b (Finset.subset_insert _ _)
  have haccZeta : AcceptsThree v zeta (X profile.c) T {p, profile.x} (X profile.c) := by
    rw [hC]
    apply accepts_dominated_three_menu v hnonneg zeta T {p, profile.x} {d, e} d e
      hTzeta hQzeta hezeta
    have hd : ({d} : Finset Good) ⊆ {d, e} := by simp
    simpa only [value_singleton] using value_mono v hnonneg zeta hd
  have haccC : AcceptsThree v profile.c {rho} T {p, profile.x} (X profile.c) := by
    rw [hC]
    apply accepts_dominated_three_menu v hnonneg profile.c T {p, profile.x} {rho} d e
      hTc hQc hec
    simpa only [value_singleton] using hhigh
  exact hnone (high_private_entry_paths_completion v hnonneg X hXd p q
    hbSource haSource entry entryT xi zeta rho tau hentry hTau hbEntry
    hnotBzeta hnotCxi hnotCzeta left right pathR pathT T {p, profile.x} (X profile.c)
    hTP hTC hPC hpartition hTsafe hQsafe (old_bundle_safe v X hXe profile.c)
    hsourceT hgainA.le hxiGain.le haccZeta haccC)

/-- The dominant C-good gives a strict direct improvement to a when paired
with alpha, using the physical two-good bundle rather than a scalar surrogate. -/
theorem asymmetric_dominant_a_gain
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p) (d e : Good)
    (hC : X profile.c = {d, e})
    (hQ : value v profile.a {p, profile.x} < v profile.a d) :
    value v profile.a (X profile.a) < value v profile.a {d, profile.alpha} := by
  have hdC : d ∈ X profile.c := by simp [hC]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hda : d ≠ profile.alpha := by
    intro hda
    subst d
    exact Finset.disjoint_left.mp (hXd profile.ac) haA hdC
  have hpx : p ≠ profile.x := profile.pool_ne_allocatedCore profile.x
    (by simp [ThreePairProfile.allocatedCore])
  have hQsum : value v profile.a {p, profile.x} = v profile.a p + v profile.a profile.x := by
    simp [value, hpx]
  have hAsum : value v profile.a (X profile.a) =
      v profile.a profile.x + v profile.a profile.alpha := by
    simp [profile.bundle_a, value, profile.pair_a_ne]
  have hDsum : value v profile.a {d, profile.alpha} =
      v profile.a d + v profile.a profile.alpha := by
    simp [value, hda]
  rw [hQsum] at hQ
  rw [hAsum, hDsum]
  linarith [hv profile.a p]

/-- If the other crossed triple is safe, the asymmetric interface supplies
all hypotheses of the ordinary fork without adding an ancestry assumption. -/
noncomputable def asymmetric_safe_first_fork
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hsafe : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple) :
    ForkConfiguration v X p profile := by
  refine {
    xi := config.xi
    zeta := config.zeta
    source_a := config.source_a
    source_b := config.source_b
    xi_singleton := config.xi_singleton
    zeta_singleton := config.zeta_singleton
    reach_b_xi := config.reach_b_xi
    reach_a_zeta := config.reach_a_zeta
    not_a_xi := config.not_a_xi
    not_c_xi := config.not_c_xi
    not_b_zeta := config.not_b_zeta
    not_c_zeta := config.not_c_zeta
    gain_q := config.gain_q
    gain_p := config.gain_p
    safe_triple := hsafe
    cross_observer := ?_ }
  rintro ⟨i, hi⟩
  have hex := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile
    config.alpha_regional i profile.y (by simp [profile.bundle_b]) hi
  exact ⟨i, hex.1, hex.2.1, hi⟩

/-- If a preferred x-beta cross has no c-reached observer, the full role
exchange produces an ordinary fork with the already safe B+alpha triple. -/
noncomputable def asymmetric_no_third_cross_swapped_fork
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hnotC : ∀ i, value v i (X i) < value v i {profile.beta, profile.x} →
      ¬ Relation.ReflTransGen (Envy v X) profile.c i) :
    ForkConfiguration v X p profile.swapAB := by
  refine {
    xi := config.zeta
    zeta := config.xi
    source_a := config.source_b
    source_b := config.source_a
    xi_singleton := config.zeta_singleton
    zeta_singleton := config.xi_singleton
    reach_b_xi := config.reach_a_zeta
    reach_a_zeta := config.reach_b_xi
    not_a_xi := config.not_b_zeta
    not_c_xi := config.not_c_zeta
    not_b_zeta := config.not_a_xi
    not_c_zeta := config.not_c_xi
    gain_q := config.gain_p
    gain_p := config.gain_q
    safe_triple := ?_
    cross_observer := ?_ }
  · have hset : profile.swapAB.forkTriple = insert profile.alpha (X profile.b) := by
      ext g
      simp only [ThreePairProfile.forkTriple, ThreePairProfile.swapAB,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    rw [hset]
    exact config.safe_triple
  · rintro ⟨i, hi⟩
    change value v i (X i) < value v i {profile.beta, profile.x} at hi
    have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
      intro hb
      exact (not_le_of_gt hi) (config.beta_regional i hb profile.x (by simp [profile.bundle_a]))
    have ha : Relation.ReflTransGen (Envy v X) profile.a i := by
      rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with ha | hb | hc
      · exact ha
      · exact False.elim (hnotB hb)
      · exact False.elim (hnotC i hi hc)
    exact ⟨i, ha, hnotB, hi⟩

/-- Fixing the dominant good at zeta fixes the same physical C-good in
all three rows of the asymmetric menu. -/
theorem asymmetric_menu_dominance_at_d
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hfav : v config.zeta profile.e < v config.zeta profile.d) :
    ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) config.reach_a_zeta
  obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) config.reach_b_xi
  have hpaths := simple_paths_disjoint_of_unreachable pa pb config.not_a_xi
  have hcL := simple_path_avoids_unreachable pa config.not_c_zeta
  have hcR := simple_path_avoids_unreachable pb config.not_c_xi
  obtain ⟨d, e, hde, hC, hdom⟩ := asymmetric_menu_dominance v hv hgeneric X hXd hXe hmax
    p profile hnone config.xi config.zeta left right pa pb hpaths hcL hcR
    config.safe_triple config.gain_q
  have hdC : d = profile.d ∨ d = profile.e := by
    have hd : d ∈ X profile.c := by simp [hC]
    simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hd
  rcases hdC with hdd | hde'
  · subst d
    have heEq : e = profile.e := by
      have he : profile.e ∈ ({profile.d, e} : Finset Good) := by
        rw [← hC]
        simp [profile.bundle_c]
      rcases Finset.mem_insert.mp he with hed | hee
      · exact False.elim (profile.pair_c_ne hed.symm)
      · exact (Finset.mem_singleton.mp hee).symm
    subst e
    exact hdom
  · subst d
    have heEq : e = profile.d := by
      have hd : profile.d ∈ ({profile.e, e} : Finset Good) := by
        rw [← hC]
        simp [profile.bundle_c]
      rcases Finset.mem_insert.mp hd with hde' | hde''
      · exact False.elim (profile.pair_c_ne hde')
      · exact (Finset.mem_singleton.mp hde'').symm
    subst e
    exact False.elim ((lt_asymm hfav) (hdom config.zeta (Or.inl rfl)).2.2)

/-- A disjoint core pair preferred in the a-region completes the
asymmetric menu when it avoids d and is not c-reached. The physical
private-entry construction covers both high and low entry cases. -/
theorem asymmetric_preferred_pair_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hdom : ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (D : Finset Good) (hDcore : D ⊆ profile.core) (hDcard : D.card = 2)
    (hQD : Disjoint ({p, profile.x} : Finset Good) D) (hdD : profile.d ∉ D)
    (hgain : value v t (X t) < value v t D) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  let T : Finset Good := insert profile.alpha (X profile.b)
  let q := profile.swapAB
  obtain ⟨hTP, hTC, hPC, hpart⟩ := asymmetric_menu_inventory X hXd p profile
  have hpartition : T ∪ {p, profile.x} ∪ X profile.c = q.core :=
    hpart.trans profile.core_swapAB_eq.symm
  obtain ⟨rxi, hrxi⟩ := config.xi_singleton
  obtain ⟨rzeta, hrzeta⟩ := config.zeta_singleton
  have hxi := singleton_has_envier v hv X hXd hXe hmax p profile.free config.xi rxi hrxi
  have hzeta := singleton_has_envier v hv X hXd hXe hmax p profile.free config.zeta rzeta hrzeta
  have hpx : p ≠ profile.x := profile.pool_ne_allocatedCore profile.x
    (by simp [ThreePairProfile.allocatedCore])
  have hQcard : ({p, profile.x} : Finset Good).card = 2 := by simp [hpx]
  have hQsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.x
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hsourceT : value v profile.b (X profile.b) ≤ value v profile.b T :=
    value_mono v hnonneg profile.b (Finset.subset_insert _ _)
  have hdomZeta := hdom config.zeta (Or.inl rfl)
  have hdomC := hdom profile.c (Or.inr (Or.inr rfl))
  have haccZeta : AcceptsThree v config.zeta (X profile.c) T {p, profile.x} (X profile.c) := by
    rw [profile.bundle_c]
    apply accepts_dominated_three_menu v hnonneg config.zeta T {p, profile.x}
      {profile.d, profile.e} profile.d profile.e hdomZeta.1.le hdomZeta.2.1.le hdomZeta.2.2.le
    have hd : ({profile.d} : Finset Good) ⊆ {profile.d, profile.e} := by simp
    simpa only [value_singleton] using value_mono v hnonneg config.zeta hd
  have hDcoreQ : D ⊆ q.core := by
    simpa only [q, ThreePairProfile.core_swapAB_eq] using hDcore
  exact preferred_disjoint_pair_completion v hv X hXd hXe hmax p q
    config.source_b config.source_a config.xi config.zeta hxi hzeta
    config.not_a_xi config.not_c_xi config.not_b_zeta config.not_c_zeta
    T {p, profile.x} hQcard hTP hTC hPC hpartition config.safe_triple hQsafe
    hsourceT config.gain_q haccZeta hdomC.1.le hdomC.2.1.le hdomC.2.2.le
    t ht hnotCt D hDcoreQ hDcard hQD hdD hgain

/-- No c-reached row prefers either spoke {e,z}, z in B. The direct
a-row gets {d,alpha}; the other two actual paths get Q and the spoke. -/
theorem asymmetric_third_region_spoke_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hdomA : value v profile.a {p, profile.x} < v profile.a profile.d)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (z : Good) (hz : z ∈ X profile.b) :
    value v i {profile.e, z} ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hgainA := asymmetric_dominant_a_gain v hv X hXd p profile profile.d profile.e
    profile.bundle_c hdomA
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) config.reach_b_xi
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hi
  have pa : SimpleDirectedPath (Envy v X) profile.a profile.a [profile.a] :=
    SimpleDirectedPath.single profile.a
  have haM := simple_path_avoids_distinct_source pb config.source_a profile.ab.symm
  have haR := simple_path_avoids_distinct_source pc config.source_a profile.ac.symm
  have hab : ∀ j, j ∈ [profile.a] → j ∈ middle → False := by
    intro j hjA hjM
    have hj : j = profile.a := List.mem_singleton.mp hjA
    subst j
    exact haM hjM
  have hac : ∀ j, j ∈ [profile.a] → j ∈ right → False := by
    intro j hjA hjR
    have hj : j = profile.a := List.mem_singleton.mp hjA
    subst j
    exact haR hjR
  have hbc : ∀ j, j ∈ middle → j ∈ right → False := by
    intro j hjM hjR
    exact simple_paths_disjoint_of_unreachable pc pb config.not_c_xi j hjR hjM
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hAB : Disjoint ({profile.d, profile.alpha} : Finset Good) {p, profile.x} := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgA hgB
    rcases hgA with hgd | hga
    · subst g
      rcases hgB with hdp | hdx
      · exact profile.free profile.c
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) hdp) hdC)
      · exact Finset.disjoint_left.mp (hXd profile.ac) (hdx.symm ▸ hxA) hdC
    · subst g
      rcases hgB with hap | hax
      · exact profile.free profile.a
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.a) hap) haA)
      · exact profile.pair_a_ne hax.symm
  have hAC : Disjoint ({profile.d, profile.alpha} : Finset Good) {profile.e, z} := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgA hgC
    rcases hgA with hgd | hga
    · subst g
      rcases hgC with hde | hdz
      · exact profile.pair_c_ne hde
      · exact Finset.disjoint_left.mp (hXd profile.bc) (hdz.symm ▸ hz) hdC
    · subst g
      rcases hgC with hae | haz
      · exact Finset.disjoint_left.mp (hXd profile.ac) haA (hae.symm ▸ heC)
      · exact Finset.disjoint_left.mp (hXd profile.ab) haA (haz.symm ▸ hz)
  have hBC : Disjoint ({p, profile.x} : Finset Good) {profile.e, z} := by
    apply Finset.disjoint_left.mpr
    intro g hgB hgC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgB hgC
    rcases hgB with hgp | hgx
    · subst g
      rcases hgC with hpe | hpz
      · exact profile.free profile.c
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) hpe.symm) heC)
      · exact profile.free profile.b
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) hpz.symm) hz)
    · subst g
      rcases hgC with hxe | hxz
      · exact Finset.disjoint_left.mp (hXd profile.ac) hxA (hxe.symm ▸ heC)
      · exact Finset.disjoint_left.mp (hXd profile.ab) hxA (hxz.symm ▸ hz)
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hxCore := profile.pair_a_subset_core hxA
  have haCore := profile.pair_a_subset_core haA
  have hdCore := profile.pair_c_subset_core hdC
  have heCore := profile.pair_c_subset_core heC
  have hzCore := profile.pair_b_subset_core hz
  have hAcore : ({profile.d, profile.alpha} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · exact hg.symm ▸ hdCore
    · exact hg.symm ▸ haCore
  have hBcore : ({p, profile.x} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · exact hg.symm ▸ hpCore
    · exact hg.symm ▸ hxCore
  have hCcore : ({profile.e, z} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · exact hg.symm ▸ heCore
    · exact hg.symm ▸ hzCore
  have hsubset : ({profile.d, profile.alpha} : Finset Good) ∪ {p, profile.x} ∪
      {profile.e, z} ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact hAcore hg
      · exact hBcore hg
    · exact hCcore hg
  have hAsafe := profile.core_pair_safe v hv hXd hXe hmax profile.d profile.alpha hdCore haCore
  have hBsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.x hpCore hxCore
  have hCsafe := profile.core_pair_safe v hv hXd hXe hmax profile.e z heCore hzCore
  have haccA := accepts_three_of_old_floor v _ {profile.d, profile.alpha} {p, profile.x}
    {profile.e, z} {profile.d, profile.alpha} hAsafe hBsafe hCsafe profile.a hgainA.le
  have haccB := accepts_three_of_old_floor v _ {profile.d, profile.alpha} {p, profile.x}
    {profile.e, z} {p, profile.x} hAsafe hBsafe hCsafe config.xi config.gain_q.le
  have haccC := accepts_three_of_old_floor v _ {profile.d, profile.alpha} {p, profile.x}
    {profile.e, z} {profile.e, z} hAsafe hBsafe hCsafe i hgain.le
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    profile.a config.xi i [profile.a] middle right pa pb pc hab hac hbc
    {profile.d, profile.alpha} {p, profile.x} {profile.e, z} hAB hAC hBC hsubset
    hAsafe hBsafe hCsafe haccA haccB haccC profile.a
    (fun _ => hgainA.le) (fun _ => config.gain_q.le) (fun _ => hgain.le)
  exact Or.inl ⟨rfl, hgainA⟩

end EFXExcessFour

#print axioms EFXExcessFour.opposing_disjoint_core_pairs_exclusion
