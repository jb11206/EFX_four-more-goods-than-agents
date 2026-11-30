module

public import EFXExcessFour.SharedEntries

/-! Actual complete source-comparison tests for the two fixed old entries. -/

@[expose] public section

namespace EFXExcessFour

theorem five_blocks_pairwise {Good : Type*} (A B C D E : Finset Good)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E) :
    ∀ i j : Fin 5, i ≠ j → Disjoint (![A, B, C, D, E] i) (![A, B, C, D, E] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hAB | exact hAB.symm | exact hAC | exact hAC.symm
    | exact hAD | exact hAD.symm | exact hAE | exact hAE.symm
    | exact hBC | exact hBC.symm | exact hBD | exact hBD.symm
    | exact hBE | exact hBE.symm | exact hCD | exact hCD.symm
    | exact hCE | exact hCE.symm | exact hDE | exact hDE.symm

theorem ThreePairProfile.shared_first_test_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    ({r} : Finset Good) ∪ {profile.y, profile.alpha} ∪ {h, profile.e} ∪
      {p, profile.d} ∪ {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({r} : Finset Good), {profile.y, profile.alpha}, {h, profile.e},
        {p, profile.d}, {profile.x, profile.beta}] k)
        (![({r} : Finset Good), {profile.y, profile.alpha}, {h, profile.e},
        {p, profile.d}, {profile.x, profile.beta}] l)) := by
  constructor
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto

theorem cover_core_and_entry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (i : Fin n) (D : Finset Good) (r : Good)
    (hfloor : value v i (X i) ≤ value v i D) (hr : v i r ≤ value v i D) :
    ∀ g ∈ profile.core ∪ {r}, v i g ≤ value v i D := by
  intro g hg
  rcases Finset.mem_union.mp hg with hgK | hgr
  · exact (profile.core_individual_bound v hv hXd hXe hmax i g hgK).trans hfloor
  · have hgrEq := Finset.mem_singleton.mp hgr
    subst g
    exact hr

/-- The first complete test establishes h_a>r_a. The shared h is the
only noncore pair tail; its two source enviers are checked explicitly. -/
theorem shared_source_a_entry_order
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    v profile.a data.r < v profile.a data.h := by
  apply lt_of_not_ge
  intro horder
  have hnonneg := positive_nonnegative v hv
  have hhB := data.h_low_at_b hv hXd hXe hmax
  have hrOut := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhOut := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  obtain ⟨hpart, hdisj⟩ := profile.shared_first_test_geometry data.r data.h hrOut hhOut
    (data.goods_distinct hXd)
  let blocks : Fin 5 → Finset Good := ![{data.r}, {profile.y, profile.alpha},
    {data.h, profile.e}, {p, profile.d}, {profile.x, profile.beta}]
  have hpairShape (u z : Good) (hu : u ∈ profile.core ∪ {data.h})
      (hz : z ∈ profile.core ∪ {data.h}) :
      (∃ g, ({u, z} : Finset Good) = {g}) ∨
        ({u, z} : Finset Good).card ≤ 2 ∧ ({u, z} : Finset Good) ⊆ profile.core ∪ {data.h} :=
    Or.inr ⟨Finset.card_le_two, Finset.insert_subset_iff.mpr
      ⟨hu, Finset.singleton_subset_iff.mpr hz⟩⟩
  have hshape : ∀ k, (∃ g, blocks k = {g}) ∨
      (blocks k).card ≤ 2 ∧ blocks k ⊆ profile.core ∪ {data.h} := by
    intro k
    fin_cases k
    · exact Or.inl ⟨data.r, rfl⟩
    · exact hpairShape profile.y profile.alpha (by simp [ThreePairProfile.core])
        (by simp [ThreePairProfile.core])
    · exact hpairShape data.h profile.e (by simp) (by simp [ThreePairProfile.core])
    · exact hpairShape p profile.d (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact hpairShape profile.x profile.beta (by simp [ThreePairProfile.core])
        (by simp [ThreePairProfile.core])
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ data.s → i ≠ data.j →
      ∀ g ∈ profile.core ∪ {data.h}, v i g ≤ value v i (X i) := by
    intro i hia _ hic _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile i (X i) data.h le_rfl
      (data.shared_h i hia hic)
  have hcover : ∀ k : Fin 5, ∀ g ∈ profile.core ∪ {data.h},
      v (![profile.a, profile.b, profile.c, data.s, data.j] k) g ≤
        value v (![profile.a, profile.b, profile.c, data.s, data.j] k) (blocks k) := by
    intro k
    fin_cases k
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.r} data.h
      · simpa only [value_singleton] using data.gain_r_a.le
      · simpa only [value_singleton] using horder
    · intro g hg
      have hyOwn := individual_le_pair_left v hnonneg profile.b profile.y profile.alpha
      rcases Finset.mem_union.mp hg with hgK | hgh
      · exact (data.favourite_b g hgK).trans hyOwn
      · have heq := Finset.mem_singleton.mp hgh
        subst g
        exact hhB.le.trans hyOwn
    · have hhOwn := individual_le_pair_left v hnonneg profile.c data.h profile.e
      exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c
        {data.h, profile.e} data.h (data.gain_h_c.le.trans hhOwn) hhOwn
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.s
        {p, profile.d} data.h data.gain_s.le
        ((data.shared_h data.s data.s_not_source.1 data.s_not_source.2.2).trans data.gain_s.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j
        {profile.x, profile.beta} data.h data.gain_j.le
        ((data.shared_h data.j data.j_not_source.1 data.j_not_source.2.2).trans data.gain_j.le)
  exact hnone (two_detached_small_menu_completion v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s data.j
    data.r data.h data.r_singleton data.h_singleton data.rVertices data.hVertices
    data.rPath data.hPath data.paths_disjoint {data.r} {profile.y, profile.alpha}
    {data.h, profile.e} {p, profile.d} {profile.x, profile.beta} (profile.core ∪ {data.h})
    hpart hdisj hshape hremaining hcover)

theorem ThreePairProfile.shared_owner_test_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (r h : Good) (hr : r ∉ profile.core) (hh : h ∉ profile.core) (hrh : r ≠ h) :
    ({h} : Finset Good) ∪ {p, profile.y} ∪ X profile.c ∪
      {r, profile.alpha} ∪ {profile.x, profile.beta} = profile.core ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({h} : Finset Good), {p, profile.y}, X profile.c,
        {r, profile.alpha}, {profile.x, profile.beta}] k)
        (![({h} : Finset Good), {p, profile.y}, X profile.c,
        {r, profile.alpha}, {profile.x, profile.beta}] l)) := by
  constructor
  · ext g
    simp only [profile.bundle_c, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnames := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hnames
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
    rw [profile.bundle_c]
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto

/-- The original owner of r receives its own good enlarged by alpha.
Only the h suffix moves. This actual complete assignment proves r_b>y_b
after the preceding test has established h_a>r_a. -/
theorem shared_source_b_entry_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    v profile.b profile.y < v profile.b data.r := by
  apply lt_of_not_ge
  intro hsmallR
  have hnonneg := positive_nonnegative v hv
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrOut := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hhOut := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  obtain ⟨hpart, hdisj⟩ := profile.shared_owner_test_geometry data.r data.h hrOut hhOut
    (data.goods_distinct hXd)
  let blocks : Fin 5 → Finset Good := ![{data.h}, {p, profile.y}, X profile.c,
    {data.r, profile.alpha}, {profile.x, profile.beta}]
  have hpairShape (u z : Good) (hu : u ∈ profile.core ∪ {data.r})
      (hz : z ∈ profile.core ∪ {data.r}) :
      (∃ g, ({u, z} : Finset Good) = {g}) ∨
        ({u, z} : Finset Good).card ≤ 2 ∧ ({u, z} : Finset Good) ⊆ profile.core ∪ {data.r} :=
    Or.inr ⟨Finset.card_le_two, Finset.insert_subset_iff.mpr
      ⟨hu, Finset.singleton_subset_iff.mpr hz⟩⟩
  have hshape : ∀ k, (∃ g, blocks k = {g}) ∨
      (blocks k).card ≤ 2 ∧ blocks k ⊆ profile.core ∪ {data.r} := by
    intro k
    fin_cases k
    · exact Or.inl ⟨data.h, rfl⟩
    · exact hpairShape p profile.y (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · change (∃ g, X profile.c = {g}) ∨ (X profile.c).card ≤ 2 ∧
        X profile.c ⊆ profile.core ∪ {data.r}
      rw [profile.bundle_c]
      exact hpairShape profile.d profile.e (by simp [ThreePairProfile.core])
        (by simp [ThreePairProfile.core])
    · exact hpairShape data.r profile.alpha (by simp) (by simp [ThreePairProfile.core])
    · exact hpairShape profile.x profile.beta (by simp [ThreePairProfile.core])
        (by simp [ThreePairProfile.core])
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ data.entryR → i ≠ data.j →
      ∀ g ∈ profile.core ∪ {data.r}, v i g ≤ value v i (X i) := by
    intro i hia _ _ _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile i (X i) data.r le_rfl
      (data.private_r i hia)
  have hcover : ∀ k : Fin 5, ∀ g ∈ profile.core ∪ {data.r},
      v (![profile.a, profile.b, profile.c, data.entryR, data.j] k) g ≤
        value v (![profile.a, profile.b, profile.c, data.entryR, data.j] k) (blocks k) := by
    intro k
    fin_cases k
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
      · simpa only [value_singleton] using data.gain_h_a.le
      · simpa only [value_singleton] using horder.le
    · intro g hg
      have hyOwn : v profile.b profile.y ≤ value v profile.b {p, profile.y} := by
        simpa only [Finset.pair_comm profile.y p] using
          individual_le_pair_left v hnonneg profile.b profile.y p
      rcases Finset.mem_union.mp hg with hgK | hgr
      · exact (data.favourite_b g hgK).trans hyOwn
      · have heq := Finset.mem_singleton.mp hgr
        subst g
        exact hsmallR.trans hyOwn
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c (X profile.c)
        data.r le_rfl (data.private_r profile.c profile.ac.symm)
    · have hrOwn := individual_le_pair_left v hnonneg data.entryR data.r profile.alpha
      apply cover_core_and_entry v hv X hXd hXe hmax p profile data.entryR
        {data.r, profile.alpha} data.r _ hrOwn
      simpa only [data.r_singleton, value_singleton] using hrOwn
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.j
        {profile.x, profile.beta} data.r data.gain_j.le
        ((data.private_r data.j data.j_not_source.1).trans data.gain_j.le)
  have hpaths : ∀ i, i ∈ [data.entryR] → i ∈ data.hVertices → False := by
    intro i hiR hiH
    have hie := List.mem_singleton.mp hiR
    subst i
    exact data.paths_disjoint data.entryR data.rPath.start_mem hiH
  exact hnone (two_detached_small_menu_completion v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.entryR data.j
    data.r data.h data.r_singleton data.h_singleton [data.entryR] data.hVertices
    (SimpleDirectedPath.single _) data.hPath hpaths {data.h} {p, profile.y} (X profile.c)
    {data.r, profile.alpha} {profile.x, profile.beta} (profile.core ∪ {data.r})
    hpart hdisj hshape hremaining hcover)

theorem shared_initial_source_comparisons
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    v profile.a data.r < v profile.a data.h ∧
      value v profile.a (X profile.a) < v profile.a data.r ∧
      value v profile.c (X profile.c) < v profile.c data.h ∧
      v profile.c data.r ≤ value v profile.c (X profile.c) ∧
      v profile.b data.h < v profile.b profile.y ∧
      v profile.b profile.y < v profile.b data.r ∧
      v profile.b data.r ≤ value v profile.b (X profile.b) := by
  exact ⟨shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone,
    data.gain_r_a, data.gain_h_c, data.private_r profile.c profile.ac.symm,
    data.h_low_at_b hv hXd hXe hmax,
    shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone,
    data.private_r profile.b profile.ab.symm⟩

end EFXExcessFour

#print axioms EFXExcessFour.shared_source_a_entry_order
#print axioms EFXExcessFour.shared_source_b_entry_bound
#print axioms EFXExcessFour.shared_initial_source_comparisons
