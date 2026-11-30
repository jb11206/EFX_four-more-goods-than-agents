module

public import EFXExcessFour.SharedOppositePaths

/-! Actual complete residual-pair tests with a shared h-supported endpoint. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_h_supported_small_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (I : Finset Good) (hIcard : I.card ≤ 2) (hIK : I ⊆ profile.core)
    (hgainI : value v t (X t) < value v t I) (A B C : Finset Good)
    (hpartition : A ∪ B ∪ C ∪ {p, profile.d} ∪ I = profile.core ∪ {data.r, data.h})
    (hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![A, B, C, {p, profile.d}, I] k) (![A, B, C, {p, profile.d}, I] l))
    (hshapeA : (∃ g, A = {g}) ∨ A.card ≤ 2 ∧ A ⊆ profile.core ∪ {data.r})
    (hshapeB : (∃ g, B = {g}) ∨ B.card ≤ 2 ∧ B ⊆ profile.core ∪ {data.r})
    (hshapeC : (∃ g, C = {g}) ∨ C.card ≤ 2 ∧ C ⊆ profile.core ∪ {data.r})
    (hcoverA : ∀ g ∈ profile.core ∪ {data.r}, v profile.a g ≤ value v profile.a A)
    (hcoverB : ∀ g ∈ profile.core ∪ {data.r}, v profile.b g ≤ value v profile.b B)
    (hcoverC : ∀ g ∈ profile.core ∪ {data.r}, v profile.c g ≤ value v profile.c C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨right, path⟩ := exists_simple_directed_path (Envy v X) ht
  have hpaths := data.h_supported_path_disjoint_r t right path
  have hshape : ∀ k : Fin 5,
      (∃ g, (![A, B, C, {p, profile.d}, I] k) = {g}) ∨
      (![A, B, C, {p, profile.d}, I] k).card ≤ 2 ∧
      (![A, B, C, {p, profile.d}, I] k) ⊆ profile.core ∪ {data.r} := by
    intro k
    fin_cases k
    · exact hshapeA
    · exact hshapeB
    · exact hshapeC
    · exact small_pair_tail_shape _ p profile.d
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact Or.inr ⟨hIcard, hIK.trans Finset.subset_union_left⟩
  have hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ data.s → i ≠ t → ∀ g ∈ profile.core ∪ {data.r}, v i g ≤ value v i (X i) := by
    intro i hia _ _ _ _
    exact cover_core_and_entry v hv X hXd hXe hmax p profile i (X i) data.r le_rfl
      (data.private_r i hia)
  have hcover : ∀ k : Fin 5, ∀ g ∈ profile.core ∪ {data.r},
      v (![profile.a, profile.b, profile.c, data.s, t] k) g ≤
        value v (![profile.a, profile.b, profile.c, data.s, t] k)
          (![A, B, C, {p, profile.d}, I] k) := by
    intro k
    fin_cases k
    · exact hcoverA
    · exact hcoverB
    · exact hcoverC
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile data.s {p, profile.d}
        data.r data.gain_s.le ((data.private_r data.s data.s_not_source.1).trans data.gain_s.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile t I data.r hgainI.le
        ((data.private_r t (data.h_supported_not_source t ht).1).trans hgainI.le)
  exact two_detached_small_menu_completion v (positive_nonnegative v hv) X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH data.s t data.r data.h
    data.r_singleton data.h_singleton data.rVertices right data.rPath path hpaths
    A B C {p, profile.d} I (profile.core ∪ {data.r}) hpartition hdisjoint hshape
    hremaining hcover

theorem five_block_residual_geometry
    {Good : Type*} [DecidableEq Good]
    (K S P I E : Finset Good) (r h w : Good)
    (hpartition : S ∪ P ∪ I = K)
    (hSP : Disjoint S P) (hSI : Disjoint S I) (hPI : Disjoint P I)
    (hES : E ⊆ S) (hresidual : E ∪ {w} = S) (hwE : w ∉ E)
    (hr : r ∉ K) (hh : h ∉ K) (hrh : r ≠ h) :
    ({h} : Finset Good) ∪ {r, w} ∪ E ∪ P ∪ I = K ∪ {r, h} ∧
    (∀ k l : Fin 5, k ≠ l →
      Disjoint (![({h} : Finset Good), {r, w}, E, P, I] k)
        (![({h} : Finset Good), {r, w}, E, P, I] l)) := by
  have hSK : S ⊆ K := by rw [← hpartition]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hPK : P ⊆ K := by rw [← hpartition]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hIK : I ⊆ K := by rw [← hpartition]; exact Finset.subset_union_right
  have hEK := hES.trans hSK
  have hwS : w ∈ S := by rw [← hresidual]; simp
  have hwK := hSK hwS
  have hdisH (D : Finset Good) (hDK : D ⊆ K) : Disjoint ({h} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro g hgh hgD
    have heq := Finset.mem_singleton.mp hgh
    subst g
    exact hh (hDK hgD)
  have hdisR (D : Finset Good) (hDK : D ⊆ K) (hwD : w ∉ D) :
      Disjoint ({r, w} : Finset Good) D := by
    apply Finset.disjoint_left.mpr
    intro g hg hgD
    rcases Finset.mem_insert.mp hg with hgr | hgw
    · subst g
      exact hr (hDK hgD)
    · have heq := Finset.mem_singleton.mp hgw
      subst g
      exact hwD hgD
  constructor
  · rw [← hpartition, ← hresidual]
    ext g
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · apply five_blocks_pairwise
    · apply Finset.disjoint_left.mpr
      intro g hgh hgrw
      have heq := Finset.mem_singleton.mp hgh
      subst g
      rcases Finset.mem_insert.mp hgrw with hhr | hhw
      · exact hrh hhr.symm
      · have heq' := Finset.mem_singleton.mp hhw
        exact hh (heq'.symm ▸ hwK)
    · exact hdisH E hEK
    · exact hdisH P hPK
    · exact hdisH I hIK
    · exact hdisR E hEK hwE
    · exact hdisR P hPK (fun hwP => Finset.disjoint_left.mp hSP hwS hwP)
    · exact hdisR I hIK (fun hwI => Finset.disjoint_left.mp hSI hwS hwI)
    · exact hSP.mono_left hES
    · exact hSI.mono_left hES
    · exact hPI

/-- Every two-element residual set is tested at the actual source-c row.
The private r tail is included in its required threshold; h is a singleton. -/
theorem shared_h_residual_source_test
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t)
    (I S : Finset Good) (hIcard : I.card ≤ 2)
    (hgainI : value v t (X t) < value v t I)
    (hpartition : S ∪ {p, profile.d} ∪ I = profile.core)
    (hSP : Disjoint S ({p, profile.d} : Finset Good)) (hSI : Disjoint S I)
    (hPI : Disjoint ({p, profile.d} : Finset Good) I) (hScard : S.card = 3)
    (E : Finset Good) (hES : E ⊆ S) (hEcard : E.card = 2) :
    value v profile.c E < max (profile.coreMaximum v profile.c) (v profile.c data.r) := by
  apply lt_of_not_ge
  intro hlarge
  have hdiff : (S \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset hES, hScard, hEcard]
  obtain ⟨w, hdiff⟩ := Finset.card_eq_one.mp hdiff
  have hwDiff : w ∈ S \ E := by simp [hdiff]
  have hwS := (Finset.mem_sdiff.mp hwDiff).1
  have hwE := (Finset.mem_sdiff.mp hwDiff).2
  have hresidual : E ∪ {w} = S := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hES
  have hSK : S ⊆ profile.core := by
    rw [← hpartition]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIK : I ⊆ profile.core := by rw [← hpartition]; exact Finset.subset_union_right
  obtain ⟨hpart, hdisj⟩ := five_block_residual_geometry profile.core S {p, profile.d} I E
    data.r data.h w hpartition hSP hSI hPI hES hresidual hwE
    (profile.singleton_outside_core hXd data.entryR data.r data.r_singleton)
    (profile.singleton_outside_core hXd data.entryH data.h data.h_singleton)
    (data.goods_distinct hXd)
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have hnonneg := positive_nonnegative v hv
  apply hnone
  refine shared_h_supported_small_completion v hv X hXd hXe hmax p profile data t ht I
    hIcard hIK hgainI {data.h} {data.r, w} E hpart hdisj
    (Or.inl ⟨data.h, rfl⟩)
    (small_pair_tail_shape _ data.r w (by simp) (Finset.mem_union_left _ (hSK hwS)))
    (Or.inr ⟨hEcard.le, (hES.trans hSK).trans Finset.subset_union_left⟩) ?_ ?_ ?_
  · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
    · simpa only [value_singleton] using data.gain_h_a.le
    · simpa only [value_singleton] using horder.le
  · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r w
    exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, w} data.r
      (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
        (hrB.le.trans hrOwn)) hrOwn
  · exact cover_core_and_entry_of_coreMaximum v X p profile profile.c E data.r
      ((le_max_left _ _).trans hlarge) ((le_max_right _ _).trans hlarge)

theorem shared_original_triple_source_test
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (E : Finset Good) (hE : E ⊆ {profile.alpha, profile.y, profile.e}) (hcard : E.card = 2) :
    value v profile.c E < max (profile.coreMaximum v profile.c) (v profile.c data.r) := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hnames
  refine shared_h_residual_source_test v hv X hXd hXe hmax p profile data hnone
    data.j data.hPath.reachable {profile.x, profile.beta} {profile.alpha, profile.y, profile.e}
    Finset.card_le_two data.gain_j ?_ ?_ ?_ ?_ ?_ E hE hcard
  · ext g
    simp only [ThreePairProfile.core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · have hay : profile.alpha ≠ profile.y := by aesop
    have hae : profile.alpha ≠ profile.e := by aesop
    have hye : profile.y ≠ profile.e := by aesop
    simp [hay, hae, hye]

end EFXExcessFour

#print axioms EFXExcessFour.shared_h_residual_source_test
#print axioms EFXExcessFour.shared_original_triple_source_test
