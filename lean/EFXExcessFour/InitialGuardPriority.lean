module

public import EFXExcessFour.DirectGuardMenus
public import EFXExcessFour.SingletonCollapse

/-! Priority of every complementary old guard in the nondead case. -/

@[expose] public section

namespace EFXExcessFour

theorem source_prior_descendant_le
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a) (hb : ∀ i, ¬ Envy v X i profile.b)
    (hc : ∀ i, ¬ Envy v X i profile.c)
    (j : Fin n) (hpriority : ∀ s, (∀ i, ¬ Envy v X i s) → j ≤ s)
    (t : Fin n) (hjt : Relation.ReflTransGen (Envy v X) j t) : t ≤ j := by
  induction hjt with
  | refl => exact le_rfl
  | @tail i k hji hik ih =>
      have hipriority := descendant_precedes_all_sources v hv X hXd hXe hmax p profile
        ha hb hc j hpriority hji
      exact (independent_singleton_collapse v hv X hXd hXe hmax p profile
        ha hb hc i hipriority k hik).le.trans ih

set_option maxHeartbeats 800000 in
theorem complementary_guard_follows_nondead_anchor
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactiveQ : value v q (X q) < value v q {p, profile.y})
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (hpriority : ∀ s, (∀ i, ¬ Envy v X i s) → q ≤ s)
    (hbeforeB : q < profile.b)
    (hfavoriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j₀ : Fin n) (hj₀ : Relation.ReflTransGen (Envy v X) profile.c j₀)
    (hnotBj₀ : ¬ Relation.ReflTransGen (Envy v X) profile.b j₀)
    (hguard₀ : value v j₀ (X j₀) < value v j₀ {profile.x, profile.beta})
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hactiveW : CoreActive v X p profile w)
    (j : Fin n) (z : Good) (hzA : z ∈ X profile.a)
    (hguard : value v j (X j) < value v j {z, profile.beta}) : q < j := by
  classical
  let D : Finset Good := {z, profile.beta}
  have hnonneg := positive_nonnegative v hv
  have hDK₀ : D ⊆ profile.allocatedCore := by
    intro g hg
    rw [profile.allocatedCore_eq_pair_union]
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgz | hgb
    · subst g
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hzA)
    · subst g
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [profile.bundle_b]))
  have hK₀ : profile.allocatedCore ⊆ profile.core := by
    intro g hg
    have hc : g = p ∨ g ∈ profile.allocatedCore := Or.inr hg
    simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
      Finset.mem_insert, Finset.mem_singleton] using hc
  have hDK := hDK₀.trans hK₀
  have hDc : D.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le z ({profile.beta} : Finset Good)
  obtain ⟨hqw, hpoolW⟩ := active_target_region_pool_dominance v hv X hXd hXe hmax p profile
    haSource hcSource q hq hactiveQ hearliest j₀ hj₀ hnotBj₀ hguard₀ w hw hactiveW
  have hpairBound := (nondead_anchor_allocated_pairs_and_triples v hv X hXd hXe hmax p profile
    haSource hbSource hcSource q hq hactiveQ hearliest hbeforeB hfavoriteB
    j₀ hj₀ hnotBj₀ hguard₀ w hw hactiveW).1
  have hqj : q ≠ j := by
    intro heq
    subst j
    exact (not_lt_of_ge (hpairBound D hDK₀ hDc)) hguard
  by_contra hnot
  have hjq : j < q := lt_of_le_of_ne (le_of_not_gt hnot) hqj.symm
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
      ⟨q, profile.y, hreturn, by simp [profile.bundle_b], hactiveQ⟩
  have hyD : profile.y ∉ D := by
    intro hy
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hyz | hyb
    · have hyA : profile.y ∈ X profile.a := hyz.symm ▸ hzA
      exact Finset.disjoint_left.mp (hXd profile.ab) hyA (by simp [profile.bundle_b])
    · exact profile.pair_b_ne hyb
  have hnotBj : ¬ Relation.ReflTransGen (Envy v X) profile.b j := by
    intro hBj
    have hDold : D ⊆ X profile.b ∪ X profile.a := by
      intro g hg
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hgz | hgb
      · subst g
        exact Finset.mem_union_right _ hzA
      · subst g
        exact Finset.mem_union_left _ (by simp [profile.bundle_b])
    have hbound := regional_residual_pair_bound v hv X hXd hXe hmax p profile.swapAB hcSource
      q hq profile.y (by simp [ThreePairProfile.swapAB, profile.bundle_b]) hactiveQ
      j hBj D hDold hDc hyD
    exact (not_lt_of_ge hbound) hguard
  have hjpriority : ∀ s, (∀ i, ¬ Envy v X i s) → j ≤ s :=
    fun s hs => hjq.le.trans (hpriority s hs)
  have hnotJq : ¬ Relation.ReflTransGen (Envy v X) j q := by
    intro hjqPath
    exact (not_le_of_gt hjq) (source_prior_descendant_le v hv X hXd hXe hmax p profile
      haSource hbSource hcSource j hjpriority q hjqPath)
  have hja : j ≠ profile.a := ne_of_lt (hjq.trans_le (hpriority profile.a haSource))
  have hjb : j ≠ profile.b := ne_of_lt (hjq.trans_le (hpriority profile.b hbSource))
  have hjc : j ≠ profile.c := ne_of_lt (hjq.trans_le (hpriority profile.c hcSource))
  obtain ⟨rho, hsingleton⟩ := profile.singletons j hja hjb hjc
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hq
  obtain ⟨right, pb⟩ := exists_simple_directed_path (Envy v X) hw
  have hpaths : ∀ i, i ∈ left → i ∈ right → False :=
    fun i hi hj => simple_paths_disjoint_of_unreachable pb pa hnotBq i hj hi
  have hjLeft : j ∉ left := by
    intro hjL
    obtain ⟨tail, ptail⟩ := pa.suffix j hjL
    exact hnotJq ptail.reachable
  have hjRight : j ∉ right := fun hjR => hnotBj (pb.reaches_mem j hjR)
  have hyK₀ : profile.y ∈ profile.allocatedCore := by simp [ThreePairProfile.allocatedCore]
  have hpD : p ∉ D := by
    intro hp
    exact profile.pool_ne_allocatedCore p (hDK₀ hp) rfl
  have hDC : Disjoint D (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hgD hgC
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hgD
    rcases hgD with hgz | hgb
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hzA hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hgC
  let blocks : Fin 4 → Finset Good := ![{profile.y}, {p}, D, X profile.c]
  have hblockCore : ∀ k, blocks k ⊆ profile.core := by
    intro k
    fin_cases k
    · exact Finset.singleton_subset_iff.mpr (hK₀ hyK₀)
    · exact Finset.singleton_subset_iff.mpr (by simp [ThreePairProfile.core])
    · exact hDK
    · exact profile.pair_c_subset_core
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hblockCard : ∀ k, (blocks k).card ≤ 2 := by
    intro k
    fin_cases k
    · change ({profile.y} : Finset Good).card ≤ 2
      simp
    · change ({p} : Finset Good).card ≤ 2
      simp
    · exact hDc
    · exact hCc
  have hsafe : ∀ k, DeletionSafe v (fun i => value v i (X i)) (blocks k) :=
    fun k => profile.core_small_safe v hv hXd hXe hmax (blocks k) (hblockCard k) (hblockCore k)
  have hdisjoint : ∀ k l, k ≠ l → Disjoint (blocks k) (blocks l) := by
    apply four_blocks_pairwise
    · simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using
        (profile.pool_ne_allocatedCore profile.y hyK₀).symm
    · simpa only [Finset.disjoint_singleton_left] using hyD
    · apply Finset.disjoint_singleton_left.mpr
      intro hyC
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hyC
    · simpa only [Finset.disjoint_singleton_left] using hpD
    · simpa only [Finset.disjoint_singleton_left] using profile.free profile.c
    · exact hDC
  have hshape : ∀ k, (∃ g, blocks k = {g}) ∨
      (blocks k).card ≤ 2 ∧ blocks k ⊆ profile.allocatedCore := by
    intro k
    fin_cases k
    · exact Or.inl ⟨profile.y, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨hDc, hDK₀⟩
    · refine Or.inr ⟨hCc, ?_⟩
      intro g hg
      rw [profile.allocatedCore_eq_pair_union]
      exact Finset.mem_union_right _ hg
  have hfavoriteQ := (single_active_target_value_consequences v hv X hXd hXe hmax p profile
    hbSource hcSource q hq hactiveQ hbeforeB hfavoriteB j₀ hj₀ hguard₀).1
  have haccept : ∀ k, AcceptsIndexed v (![q, w, j, profile.c] k) (blocks k) blocks := by
    intro k
    fin_cases k
    · apply accepts_indexed_of_small_tails v hnonneg blocks profile.allocatedCore hshape q {profile.y}
      intro g hg
      rw [value_singleton]
      by_cases hgy : g = profile.y
      · subst g
        exact le_rfl
      · exact (hfavoriteQ g hg hgy).le
    · apply accepts_indexed_of_small_tails v hnonneg blocks profile.allocatedCore hshape w {p}
      intro g hg
      simpa only [value_singleton] using (hpoolW g hg).le
    · exact accepts_indexed_of_old_floor v _ blocks hsafe j D hguard.le
    · exact accepts_indexed_of_old_floor v _ blocks hsafe profile.c (X profile.c) le_rfl
  obtain ⟨Y, hYd, hYe, hYq, hYw, hYj, hYc, hfloor⟩ :=
    two_paths_direct_singleton_menu v hnonneg X hXd p profile hcSource q w j rho hsingleton
      left right pa pb hpaths hjLeft hjRight {profile.y} {p} D (X profile.c)
      (fun k => (hblockCore k).trans Finset.subset_union_left) hdisjoint hsafe haccept
  have hearly : ∀ i, i < j → value v i (X i) ≤ value v i (Y i) := by
    intro i hij
    have hiq : i ≠ q := ne_of_lt (hij.trans hjq)
    have hiw : i ≠ w := ne_of_lt ((hij.trans hjq).trans hqw)
    have hijNe : i ≠ j := ne_of_lt hij
    by_cases hic : i = profile.c
    · subst i
      rw [hYc]
    · exact hfloor i hiq hiw hijNe hic
  have hstrict : value v j (X j) < value v j (Y j) := by simpa only [hYj] using hguard
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses j hearly hstrict)

end EFXExcessFour

#print axioms EFXExcessFour.complementary_guard_follows_nondead_anchor
