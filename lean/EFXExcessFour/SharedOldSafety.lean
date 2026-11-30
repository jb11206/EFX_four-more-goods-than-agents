module

public import EFXExcessFour.SharedPrivateGuards

/-! Global old safety forced by an opposite x target and an r-supported guard. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_opposite_x_alpha_pair_a_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hgainT : value v t (X t) < value v t {p, profile.x})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (g : Good) (hg : g ∈ X profile.c) :
    value v i {profile.alpha, g} ≤ value v i (X i) := by
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hAlphaA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hxg := goods_ne_of_distinct_bundles X hXd profile.ac hxA hg
  have hsub : ({profile.alpha, g} : Finset Good) ⊆ X profile.a ∪ X profile.c :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hAlphaA,
      Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hg)⟩
  have hnot : profile.x ∉ ({profile.alpha, g} : Finset Good) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      And.intro profile.pair_a_ne hxg
  exact regional_residual_pair_bound_without_third_source v hv X hXd hXe hmax p profile.swapBC
    t ht profile.x hxA hgainT i hi {profile.alpha, g} hsub Finset.card_le_two hnot

theorem shared_opposite_x_alpha_e_global_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hgainT : value v t (X t) < value v t {p, profile.x}) :
    ∀ i, value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
  intro i
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hiA | hiB | hiC
  · exact shared_opposite_x_alpha_pair_a_bound v hv X hXd hXe hmax p profile t ht hgainT
      i hiA profile.e (by simp [profile.bundle_c])
  · apply shared_b_residual_pair_bound v hv X hXd hXe hmax p profile data i hiB
      {profile.alpha, profile.e} _ Finset.card_le_two
    intro g hg
    simp only [ThreePairProfile.sharedResidual, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  · exact shared_c_alpha_e_bound v hv X hXd hXe hmax p profile data i hiC

theorem shared_opposite_x_alpha_d_b_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hgainT : value v t (X t) < value v t {p, profile.x})
    (i : Fin n) (hi : data.RSupported i)
    (hgainI : value v i (X i) < value v i {profile.y, profile.e})
    (k : Fin n) (hk : Relation.ReflTransGen (Envy v X) profile.b k) :
    value v k {profile.alpha, profile.d} ≤ value v k (X k) := by
  apply le_of_not_gt
  intro hgainK
  have hnotBi : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hiB
    have hsub : ({profile.y, profile.e} : Finset Good) ⊆ profile.sharedResidual := by
      intro g hg
      simp only [ThreePairProfile.sharedResidual, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      tauto
    exact not_lt_of_ge (shared_b_residual_pair_bound v hv X hXd hXe hmax p profile data
      i hiB {profile.y, profile.e} hsub Finset.card_le_two) hgainI
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hsmall (u z : Good) (hu : u ∈ profile.core) (hz : z ∈ profile.core) :
      ({u, z} : Finset Good) ⊆ profile.core :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hz⟩
  refine three_reachable_small_improvement v hv X hXd hXe hmax p profile i k t
    (data.r_supported_a_reached i hi) hk ht (Or.inr hnotBi) (Or.inl hnotAt) (Or.inl hnotBt)
    {profile.y, profile.e} {profile.alpha, profile.d} {p, profile.x} ?_ ?_ ?_
    (hsmall profile.y profile.e (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]))
    (hsmall profile.alpha profile.d (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]))
    (hsmall p profile.x (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]))
    Finset.card_le_two Finset.card_le_two Finset.card_le_two hgainI hgainK.le hgainT.le
  all_goals
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop

theorem shared_opposite_x_alpha_d_global_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hgainT : value v t (X t) < value v t {p, profile.x})
    (i : Fin n) (hi : data.RSupported i)
    (hgainI : value v i (X i) < value v i {profile.y, profile.e}) :
    ∀ k, value v k {profile.alpha, profile.d} ≤ value v k (X k) := by
  intro k
  apply le_of_not_gt
  intro hgainK
  have hnotAk : ¬ Relation.ReflTransGen (Envy v X) profile.a k := by
    intro hkA
    exact not_lt_of_ge (shared_opposite_x_alpha_pair_a_bound v hv X hXd hXe hmax p profile
      t ht hgainT k hkA profile.d (by simp [profile.bundle_c])) hgainK
  have hnotBk : ¬ Relation.ReflTransGen (Envy v X) profile.b k := by
    intro hkB
    exact not_lt_of_ge (shared_opposite_x_alpha_d_b_bound v hv X hXd hXe hmax p profile data
      t ht hnotAt hnotBt hgainT i hi hgainI k hkB) hgainK
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hsmall (u z : Good) (hu : u ∈ profile.core) (hz : z ∈ profile.core) :
      ({u, z} : Finset Good) ⊆ profile.core :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hz⟩
  apply hnone
  refine shared_unique_c_pair_completion v hv X hXd hXe hmax p profile data hnone i k hi
    hnotAk hnotBk {profile.y, profile.e} {profile.alpha, profile.d}
    Finset.card_le_two Finset.card_le_two
    (hsmall profile.y profile.e (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]))
    (hsmall profile.alpha profile.d (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core]))
    hgainI hgainK p (by simp [ThreePairProfile.core]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  all_goals
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop

theorem shared_opposite_x_alternative_triple_safe
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.c t)
    (hnotAt : ¬ Relation.ReflTransGen (Envy v X) profile.a t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hgainT : value v t (X t) < value v t {p, profile.x})
    (i : Fin n) (hi : data.RSupported i)
    (hgainI : value v i (X i) < value v i {profile.y, profile.e}) :
    DeletionSafe v (fun k => value v k (X k)) {profile.alpha, profile.d, profile.e} := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  apply triple_safe v _ profile.alpha profile.d profile.e (by tauto) (by tauto) profile.pair_c_ne
  · exact shared_opposite_x_alpha_d_global_bound v hv X hXd hXe hmax p profile data hnone
      t ht hnotAt hnotBt hgainT i hi hgainI
  · exact shared_opposite_x_alpha_e_global_bound v hv X hXd hXe hmax p profile data t ht hgainT
  · intro k
    simpa only [profile.bundle_c] using le_of_not_gt (data.source_c k)

end EFXExcessFour

#print axioms EFXExcessFour.shared_opposite_x_alternative_triple_safe
