module

public import EFXExcessFour.SharedUniqueCut

/-! Old deletion safety for the unique-anchor opposite-x completion. -/

@[expose] public section

namespace EFXExcessFour

theorem ThreePairProfile.unique_x_private_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (rho : Good) (hrho : rho ∉ profile.core) :
    ({profile.x, profile.beta} : Finset Good) ∪ {p, profile.y} ∪
      {profile.alpha, profile.d} ∪ {rho, profile.e} = profile.core ∪ {rho} ∧
    (∀ k l : Fin 4, k ≠ l →
      Disjoint (![({profile.x, profile.beta} : Finset Good), {p, profile.y},
        {profile.alpha, profile.d}, {rho, profile.e}] k)
        (![({profile.x, profile.beta} : Finset Good), {p, profile.y},
        {profile.alpha, profile.d}, {rho, profile.e}] l)) := by
  constructor
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hrho
    apply four_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop

/-- An actual private-c entry to an alpha,d preferrer yields the complete
four-pair allocation. The b-row checks its exposed old tail using the
original cut bound, which is supplied separately from privacy. -/
theorem shared_unique_x_private_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hentryI : Relation.ReflTransGen (Envy v X) entry i)
    (hnotAI : ¬ Relation.ReflTransGen (Envy v X) profile.a i)
    (hgainI : value v i (X i) < value v i {profile.alpha, profile.d})
    (hgainC : value v profile.c (X profile.c) < v profile.c rho)
    (hprivate : ∀ k, k ≠ profile.c → v k rho ≤ value v k (X k))
    (hlowB : v profile.b rho ≤ v profile.b profile.y) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X)
    (data.h_supported_a_reached data.j data.hPath.reachable)
  obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) hentryI
  obtain ⟨_, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hbL := simple_path_avoids_distinct_source pa data.source_b profile.ab
  have hbR := simple_path_avoids_distinct_source pe data.source_b heb
  have hcR := simple_path_avoids_distinct_source pe data.source_c hec
  have hic : i ≠ profile.c := by intro heq; exact hcR (heq ▸ pe.finish_mem)
  have hpaths := simple_paths_disjoint_of_unreachable pa pe hnotAI
  obtain ⟨hpart, hdisj⟩ := profile.unique_x_private_geometry rho
    (profile.singleton_outside_core hXd entry rho hentry)
  let blocks : Fin 4 → Finset Good :=
    ![{profile.x, profile.beta}, {p, profile.y}, {profile.alpha, profile.d}, {rho, profile.e}]
  have hcard : ∀ k, (blocks k).card ≤ 2 := by intro k; fin_cases k <;> exact Finset.card_le_two
  have hremaining : ∀ k, k ≠ data.j → k ≠ profile.b → k ≠ i → k ≠ profile.c →
      ∀ g ∈ profile.core ∪ {rho}, v k g ≤ value v k (X k) := by
    intro k _ _ _ hkc
    exact cover_core_and_entry v hv X hXd hXe hmax p profile k (X k) rho le_rfl
      (hprivate k hkc)
  have hcover : ∀ k : Fin 4, ∀ g ∈ profile.core ∪ {rho},
      v (![data.j, profile.b, i, profile.c] k) g ≤
        value v (![data.j, profile.b, i, profile.c] k) (blocks k) := by
    intro k
    fin_cases k
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j {profile.x, profile.beta}
        rho data.gain_j.le ((hprivate data.j data.j_not_source.2.2).trans data.gain_j.le)
    · have hyOwn : v profile.b profile.y ≤ value v profile.b {p, profile.y} := by
        simpa only [Finset.pair_comm profile.y p] using
          individual_le_pair_left v hnonneg profile.b profile.y p
      exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {p, profile.y} rho
        (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans hyOwn)
        (hlowB.trans hyOwn)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile i {profile.alpha, profile.d}
        rho hgainI.le ((hprivate i hic).trans hgainI.le)
    · have hrOwn := individual_le_pair_left v hnonneg profile.c rho profile.e
      exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {rho, profile.e} rho
        (hgainC.le.trans hrOwn) hrOwn
  apply three_paths_four_pairs_from_tail_bounds v hnonneg X hXd p profile data.source_c
    data.j profile.b entry i rho hentry left [profile.b] right pa (SimpleDirectedPath.single _)
    pe _ hpaths _ {profile.x, profile.beta} {p, profile.y} {profile.alpha, profile.d}
    {rho, profile.e} hpart hdisj hcard hremaining hcover
  · intro k hkL hkb
    exact hbL ((List.mem_singleton.mp hkb) ▸ hkL)
  · intro k hkb hkR
    exact hbR ((List.mem_singleton.mp hkb) ▸ hkR)

theorem shared_unique_x_alpha_d_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.x})
    (i : Fin n) (hic : i ≠ profile.c) :
    value v i {profile.alpha, profile.d} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainI
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hADcore : ({profile.alpha, profile.d} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hnotAI : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
    intro hi
    apply (not_lt_of_ge (shared_opposite_x_a_pair_bound v hv X hXd hXe hmax p profile data
      w hcW hnaW hgainW {profile.alpha, profile.d} hADcore Finset.card_le_two ?_ ?_ i hi)) hgainI
    all_goals
      simp only [profile.bundle_b, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  have hnotBI : ¬ Relation.ReflTransGen (Envy v X) profile.b i := by
    intro hi
    apply (not_lt_of_ge (shared_unique_anchor_b_pair_bound v hv X hXd hXe hmax p profile data
      hunique {profile.alpha, profile.d} hADcore Finset.card_le_two ?_ ?_ i hi)) hgainI
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  have hia : i ≠ profile.a := by intro heq; apply hnotAI; rw [heq]
  have hib : i ≠ profile.b := by intro heq; apply hnotBI; rw [heq]
  obtain ⟨good, hsingle⟩ := profile.singletons i hia hib hic
  have henvied := singleton_has_envier v hv X hXd hXe hmax p profile.free i good hsingle
  obtain ⟨entry, rho, hentry, hgainC, hprivate, hentryI, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile.swapAC
      data.source_c data.source_b i henvied hnotBI hnotAI
  have had : profile.alpha ≠ profile.d := by aesop
  have hrLow := shared_unique_pair_ancestor_low_at_b v hv X hXd hXe hmax p profile data hunique
    {profile.alpha, profile.d} (by simp) (by simp [had]) i hgainI entry rho hentry hentryI
  exact hnone (shared_unique_x_private_completion v hv X hXd hXe hmax p profile data
    i entry rho hentry hentryI hnotAI hgainI hgainC hprivate hrLow.le)

theorem shared_unique_x_alpha_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.x})
    (i : Fin n) : value v i {profile.alpha, profile.e} ≤ value v i (X i) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hAEcore : ({profile.alpha, profile.e} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hiA | hiB | hiC
  · refine shared_opposite_x_a_pair_bound v hv X hXd hXe hmax p profile data
      w hcW hnaW hgainW {profile.alpha, profile.e} hAEcore Finset.card_le_two ?_ ?_ i hiA
    all_goals
      simp only [profile.bundle_b, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  · refine shared_unique_anchor_b_pair_bound v hv X hXd hXe hmax p profile data
      hunique {profile.alpha, profile.e} hAEcore Finset.card_le_two ?_ ?_ i hiB
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  · exact shared_c_alpha_e_bound v hv X hXd hXe hmax p profile data i hiC

theorem shared_unique_x_old_triple_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hunique : ¬ Relation.ReflTransGen (Envy v X) profile.c data.q)
    (w : Fin n) (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.x})
    (i : Fin n) (hic : i ≠ profile.c) :
    ∀ g ∈ insert profile.alpha (X profile.c),
      value v i ((insert profile.alpha (X profile.c)).erase g) ≤ value v i (X i) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have had : profile.alpha ≠ profile.d := by aesop
  have hae : profile.alpha ≠ profile.e := by aesop
  rw [profile.bundle_c]
  exact triple_deletion_bound_at_observer v i profile.alpha profile.d profile.e (value v i (X i))
    had hae profile.pair_c_ne
    (shared_unique_x_alpha_d_bound v hv X hXd hXe hmax p profile data hnone hunique
      w hcW hnaW hgainW i hic)
    (shared_unique_x_alpha_e_bound v hv X hXd hXe hmax p profile data hunique w hcW hnaW hgainW i)
    (by simpa only [profile.bundle_c] using le_of_not_gt (data.source_c i))

end EFXExcessFour

#print axioms EFXExcessFour.shared_unique_x_private_completion
#print axioms EFXExcessFour.shared_unique_x_old_triple_bound
