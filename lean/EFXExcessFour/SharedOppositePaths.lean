module

public import EFXExcessFour.SharedGuardBounds

/-! The actual path exclusions used by the opposite-target completions. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_y_alpha_preferrer_not_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile) (t : Fin n)
    (hgain : value v t (X t) < value v t {profile.y, profile.alpha}) :
    ¬ Relation.ReflTransGen (Envy v X) profile.b t := by
  intro hbt
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hdisj₁ : Disjoint ({p, profile.d} : Finset Good) {profile.y, profile.alpha} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hdisj₂ : Disjoint ({p, profile.d} : Finset Good) {profile.x, profile.beta} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  have hdisj₃ : Disjoint ({profile.y, profile.alpha} : Finset Good)
      {profile.x, profile.beta} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  exact three_reachable_small_improvement v hv X hXd hXe hmax p profile data.s t data.j
    data.a_reaches_holder hbt data.c_reaches_guard (Or.inr data.not_b_s)
    (Or.inr data.not_c_s) (Or.inl (data.not_b_guard hv hXd hXe hmax))
    {p, profile.d} {profile.y, profile.alpha} {profile.x, profile.beta}
    hdisj₁ hdisj₂ hdisj₃
    (by intro g hg; simp only [ThreePairProfile.core, Finset.mem_insert,
        Finset.mem_singleton] at hg ⊢; tauto)
    (by intro g hg; simp only [ThreePairProfile.core, Finset.mem_insert,
        Finset.mem_singleton] at hg ⊢; tauto)
    (by intro g hg; simp only [ThreePairProfile.core, Finset.mem_insert,
        Finset.mem_singleton] at hg ⊢; tauto)
    Finset.card_le_two Finset.card_le_two Finset.card_le_two
    data.gain_s hgain.le data.gain_j.le

theorem SharedEntryData.h_supported_c_reached
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (data : SharedEntryData v X p profile) (t : Fin n)
    (ht : Relation.ReflTransGen (Envy v X) data.entryH t) :
    Relation.ReflTransGen (Envy v X) profile.c t := by
  have hedge : Envy v X profile.c data.entryH := by
    change value v profile.c (X profile.c) < value v profile.c (X data.entryH)
    simpa only [data.h_singleton, value_singleton] using data.gain_h_c
  exact Relation.ReflTransGen.head hedge ht

theorem SharedEntryData.h_supported_a_reached
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (data : SharedEntryData v X p profile) (t : Fin n)
    (ht : Relation.ReflTransGen (Envy v X) data.entryH t) :
    Relation.ReflTransGen (Envy v X) profile.a t := by
  have hedge : Envy v X profile.a data.entryH := by
    change value v profile.a (X profile.a) < value v profile.a (X data.entryH)
    simpa only [data.h_singleton, value_singleton] using data.gain_h_a
  exact Relation.ReflTransGen.head hedge ht

theorem SharedEntryData.h_supported_not_source
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (data : SharedEntryData v X p profile) (t : Fin n)
    (ht : Relation.ReflTransGen (Envy v X) data.entryH t) :
    t ≠ profile.a ∧ t ≠ profile.b ∧ t ≠ profile.c := by
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct
    data.entryH data.h data.h_singleton
  refine ⟨?_, ?_, ?_⟩
  · intro hta
    exact hea (source_reachable_eq profile.a data.source_a (hta ▸ ht))
  · intro htb
    exact heb (source_reachable_eq profile.b data.source_b (htb ▸ ht))
  · intro htc
    exact hec (source_reachable_eq profile.c data.source_c (htc ▸ ht))

theorem SharedEntryData.h_supported_path_disjoint_r
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (data : SharedEntryData v X p profile) (t : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) data.entryH t vertices) :
    ∀ i, i ∈ data.rVertices → i ∈ vertices → False := by
  intro i hiR hiH
  have hcI := data.h_supported_c_reached i (path.reaches_mem i hiH)
  obtain ⟨suffix, hsuffix⟩ := data.rPath.suffix i hiR
  exact data.not_c_s (hcI.trans hsuffix.reachable)

/-- The opposite alpha preference makes the x,e pair unpreferred in all
three old source regions. Every contradiction is a physical three-path
partial EFX improvement, with the unused core good left in the pool. -/
theorem shared_opposite_alpha_x_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (t w : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (hgainT : value v t (X t) < value v t {profile.y, profile.alpha})
    (hcW : Relation.ReflTransGen (Envy v X) profile.c w)
    (hnaW : ¬ Relation.ReflTransGen (Envy v X) profile.a w)
    (hgainW : value v w (X w) < value v w {p, profile.alpha})
    (i : Fin n) : value v i {profile.x, profile.e} ≤ value v i (X i) := by
  apply le_of_not_gt
  intro hgainI
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  have hnotAB : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.b :=
    fun h => profile.ab (source_reachable_eq profile.b data.source_b h)
  have hnotCB : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.b :=
    fun h => profile.bc.symm (source_reachable_eq profile.b data.source_b h)
  have hnotBT := shared_y_alpha_preferrer_not_b v hv X hXd hXe hmax p profile data t hgainT
  have hsmall (u z : Good) (hu : u ∈ profile.core) (hz : z ∈ profile.core) :
      ({u, z} : Finset Good) ⊆ profile.core :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hz⟩
  have hXE := hsmall profile.x profile.e (by simp [ThreePairProfile.core])
    (by simp [ThreePairProfile.core])
  have hPD := hsmall p profile.d (by simp [ThreePairProfile.core])
    (by simp [ThreePairProfile.core])
  have hPA := hsmall p profile.alpha (by simp [ThreePairProfile.core])
    (by simp [ThreePairProfile.core])
  have hYA := hsmall profile.y profile.alpha (by simp [ThreePairProfile.core])
    (by simp [ThreePairProfile.core])
  have hBc : (X profile.b).card ≤ 2 := by rw [profile.bundle_b]; exact Finset.card_le_two
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with hiA | hiB | hiC
  · refine three_reachable_small_improvement v hv X hXd hXe hmax p profile i profile.b w
      hiA Relation.ReflTransGen.refl hcW (Or.inl hnotAB) (Or.inl hnaW) (Or.inr hnotCB)
      {profile.x, profile.e} (X profile.b) {p, profile.alpha} ?_ ?_ ?_
      hXE profile.pair_b_subset_core hPA Finset.card_le_two hBc Finset.card_le_two
      hgainI le_rfl hgainW.le
    all_goals
      simp only [profile.bundle_b, Finset.disjoint_insert_left,
        Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  · refine three_reachable_small_improvement v hv X hXd hXe hmax p profile data.s i t
      data.a_reaches_holder hiB (data.h_supported_c_reached t ht)
      (Or.inr data.not_b_s) (Or.inr data.not_c_s) (Or.inl hnotBT)
      {p, profile.d} {profile.x, profile.e} {profile.y, profile.alpha} ?_ ?_ ?_
      hPD hXE hYA Finset.card_le_two Finset.card_le_two Finset.card_le_two
      data.gain_s hgainI.le hgainT.le
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  · refine three_reachable_small_improvement v hv X hXd hXe hmax p profile data.s profile.b i
      data.a_reaches_holder Relation.ReflTransGen.refl hiC
      (Or.inl hnotAB) (Or.inr data.not_c_s) (Or.inr hnotCB)
      {p, profile.d} (X profile.b) {profile.x, profile.e} ?_ ?_ ?_
      hPD profile.pair_b_subset_core hXE Finset.card_le_two hBc Finset.card_le_two
      data.gain_s le_rfl hgainI.le
    all_goals
      simp only [profile.bundle_b, Finset.disjoint_insert_left,
        Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop

end EFXExcessFour

#print axioms EFXExcessFour.shared_y_alpha_preferrer_not_b
#print axioms EFXExcessFour.shared_opposite_alpha_x_e_bound
