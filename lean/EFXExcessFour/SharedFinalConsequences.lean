module

public import EFXExcessFour.SharedSupportedKernel
public import EFXExcessFour.SharedFavouriteExclusion
public import EFXExcessFour.SharedGuardClassification
public import EFXExcessFour.SharedOppositeAlpha
public import EFXExcessFour.SharedUniqueXCompletion
public import EFXExcessFour.SharedSourceSwap

/-! The final shared-anchor conclusions use the actual supported-pair kernel and opposite exits. -/

@[expose] public section

namespace EFXExcessFour

theorem exists_shared_y_alpha_guard
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ t, Relation.ReflTransGen (Envy v X) data.entryH t ∧
      value v t (X t) < value v t {profile.y, profile.alpha} := by
  exact exists_shared_y_alpha_guard_of_y_e_bound v hv X hXd hXe hmax p profile data hnone
    (shared_h_y_e_bound v hv X hXd hXe hmax p profile data hnone)

theorem shared_nonsource_alpha_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hia : i ≠ profile.a) (hib : i ≠ profile.b) (hic : i ≠ profile.c) :
    value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgain
  have hae : profile.alpha ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  obtain ⟨hiH, _⟩ := shared_residual_guard_supported v hv X hXd hXe hmax p profile data hnone
    i hia hib hic {profile.alpha, profile.e}
    (by
      intro g hg
      simp only [ThreePairProfile.sharedResidual, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      tauto) (by simp [hae]) hgain
  exact not_lt_of_ge (shared_c_alpha_e_bound v hv X hXd hXe hmax p profile data i
    (data.h_supported_c_reached i hiH)) hgain

theorem shared_no_opposite_alpha
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w) :
    value v w {p, profile.alpha} ≤ value v w (X w) := by
  apply le_of_not_gt
  intro hgainW
  obtain ⟨t, ht, hgainT⟩ := exists_shared_y_alpha_guard v hv X hXd hXe hmax p profile data hnone
  have hfavourite := shared_c_favourite_beta_or_e v hv X hXd hXe hmax p profile data hnone
  exact hnone (shared_opposite_alpha_completion v hv X hXd hXe hmax p profile data
    t w ht hgainT hcW hnaW hgainW
    (shared_nonsource_alpha_e_bound v hv X hXd hXe hmax p profile data hnone)
    hfavourite.symm)

theorem exists_shared_opposite_x
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ w : Fin n, w ≠ profile.a ∧ w ≠ profile.b ∧ w ≠ profile.c ∧
      Relation.ReflTransGen (Envy v X) profile.c w ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.a w) ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.b w) ∧
      value v w (X w) < value v w {p, profile.x} := by
  have hdeadBC : DeadSource v X p profile.swapBC profile.swapBC.c := by
    change DeadSource v X p profile.swapBC profile.b
    simpa only [DeadSource, CoreActive, profile.allocatedCore_swapBC] using data.dead_b
  obtain ⟨hCA, _⟩ := dead_third_source_opposing_edges v hv X hXd hXe hmax p profile.swapBC
    data.source_a data.source_c hdeadBC
  obtain ⟨w, g, hcW, hgA, _, hgain⟩ := source_edge_best_target v X p profile.free
    profile.c profile.a hCA
  have hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w := by
    intro haW
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨w, g, haW, hgA, hgain⟩
  have hgainX : value v w (X w) < value v w {p, profile.x} := by
    have hlabels : g = profile.x ∨ g = profile.alpha := by
      simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hgA
    rcases hlabels with hgX | hgAlpha
    · simpa only [hgX] using hgain
    · have hbound := shared_no_opposite_alpha v hv X hXd hXe hmax p profile data hnone w hcW hnaW
      exact (not_lt_of_ge hbound (by simpa only [hgAlpha] using hgain)).elim
  have hactive : CoreActive v X p profile w :=
    ⟨profile.x, by simp [ThreePairProfile.allocatedCore], hgainX⟩
  have hnbW : ¬ Relation.ReflTransGen (Envy v X) profile.b w := fun hbW => data.dead_b w hbW hactive
  have hwa : w ≠ profile.a := by intro heq; apply hnaW; rw [heq]
  have hwb : w ≠ profile.b := by intro heq; apply hnbW; rw [heq]
  have hdeadSwap : DeadSource v X p profile.sharedSourceSwap profile.sharedSourceSwap.b := by
    change DeadSource v X p profile.sharedSourceSwap profile.b
    intro i hi hactiveI
    apply data.dead_b i hi
    rcases hactiveI with ⟨f, hf, hgainI⟩
    exact ⟨f, by simpa only [profile.sharedSourceSwap_allocatedCore] using hf, hgainI⟩
  have hwc : w ≠ profile.c := active_c_target_not_source_a v hv X hXd hXe hmax p
    profile.sharedSourceSwap data.source_c data.source_a hdeadSwap w profile.x
    (by change profile.x ∈ X profile.a; simp [profile.bundle_a]) hcW hgainX
  exact ⟨w, hwa, hwb, hwc, hcW, hnaW, hnbW, hgainX⟩

theorem shared_anchor_c_reached
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    Relation.ReflTransGen (Envy v X) profile.c data.q := by
  by_contra hcQ
  obtain ⟨w, _, _, _, hcW, hnaW, _, hgainX⟩ :=
    exists_shared_opposite_x v hv X hXd hXe hmax p profile data hnone
  exact hnone (shared_unique_anchor_opposite_x_completion v hv X hXd hXe hmax p profile data
    hcQ w hcW hnaW hgainX)

theorem shared_h_beta_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (jstar : Fin n) (hjstar : Relation.ReflTransGen (Envy v X) data.entryH jstar) :
    value v jstar {profile.beta, profile.e} ≤ value v jstar (X jstar) := by
  apply le_of_not_gt
  intro hgainJstar
  obtain ⟨t, ht, hgainT⟩ := exists_shared_y_alpha_guard v hv X hXd hXe hmax p profile data hnone
  obtain ⟨w, _, _, _, hcW, hnaW, _, hgainW⟩ :=
    exists_shared_opposite_x v hv X hXd hXe hmax p profile data hnone
  have hcQ := shared_anchor_c_reached v hv X hXd hXe hmax p profile data hnone
  obtain ⟨swapped, _, _, _, _, hEntry⟩ := exists_source_swapped_shared_data v hv X hXd hXe hmax p
    profile data hcQ jstar hjstar hgainJstar w hcW hnaW hgainW
  have htSwap : Relation.ReflTransGen (Envy v X) swapped.entryH t := by rw [hEntry]; exact ht
  have hbound := shared_h_y_e_bound v hv X hXd hXe hmax p profile.sharedSourceSwap swapped hnone t htSwap
  change value v t {profile.y, profile.alpha} ≤ value v t (X t) at hbound
  exact not_lt_of_ge hbound hgainT

theorem shared_final_consequences
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    Relation.ReflTransGen (Envy v X) profile.c data.q ∧
      (∃ t, Relation.ReflTransGen (Envy v X) data.entryH t ∧
        value v t (X t) < value v t {profile.y, profile.alpha}) ∧
      ((∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.beta) ∨
        (∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.e)) ∧
      (∀ t, Relation.ReflTransGen (Envy v X) data.entryH t →
        value v t {profile.y, profile.e} ≤ value v t (X t)) ∧
      (∀ t, Relation.ReflTransGen (Envy v X) data.entryH t →
        value v t {profile.beta, profile.e} ≤ value v t (X t)) := by
  exact ⟨shared_anchor_c_reached v hv X hXd hXe hmax p profile data hnone,
    exists_shared_y_alpha_guard v hv X hXd hXe hmax p profile data hnone,
    shared_c_favourite_beta_or_e v hv X hXd hXe hmax p profile data hnone,
    shared_h_y_e_bound v hv X hXd hXe hmax p profile data hnone,
    shared_h_beta_e_bound v hv X hXd hXe hmax p profile data hnone⟩

end EFXExcessFour

#print axioms EFXExcessFour.exists_shared_opposite_x
#print axioms EFXExcessFour.shared_h_beta_e_bound
#print axioms EFXExcessFour.shared_final_consequences
