module

public import EFXExcessFour.NoSecondEntries
public import EFXExcessFour.CutCompletion

/-! Every private third-source entry exceeds the whole complementary triple there. -/

@[expose] public section

namespace EFXExcessFour

theorem accepts_two_small_blocks_singleton_triple
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (own A D T tails : Finset Good) (s : Good)
    (hAc : A.card ≤ 2) (hDc : D.card ≤ 2) (hA : A ⊆ tails) (hD : D ⊆ tails)
    (hcover : ∀ g ∈ tails, v i g ≤ value v i own)
    (hT : ∀ g ∈ T, value v i (T.erase g) ≤ value v i own) :
    AcceptsIndexed v i own ![A, {s}, D, T] := by
  intro k g hg
  fin_cases k
  · exact deletion_bound_card_le_two v i A (value v i own) (value_nonnegative v hv i own)
      hAc (fun z hz => hcover z (hA hz)) g hg
  · change g ∈ ({s} : Finset Good) at hg
    change value v i (({s} : Finset Good).erase g) ≤ value v i own
    have hgs : g = s := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i own
  · exact deletion_bound_card_le_two v i D (value v i own) (value_nonnegative v hv i own)
      hDc (fun z hz => hcover z (hD hz)) g hg
  · exact hT g hg

set_option maxHeartbeats 800000 in
theorem no_second_private_entry_above_complement
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (he : Relation.ReflTransGen (Envy v X) entry cfg.j)
    (hprivate : ∀ i, i ≠ profile.c → v i rho ≤ value v i (X i))
    (hgainC : value v profile.c (X profile.c) < v profile.c rho) :
    value v profile.c profile.guardComplement < v profile.c rho := by
  classical
  by_contra hnot
  have hρC : v profile.c rho ≤ value v profile.c profile.guardComplement := le_of_not_gt hnot
  have hnonneg := positive_nonnegative v hv
  let T := profile.guardComplement
  let J : Finset Good := {profile.x, profile.beta}
  let A : Finset Good := {rho, profile.y}
  obtain ⟨w, hw, _haW, _hqw, hpoolW, hwCut, hθW, hTw⟩ :=
    no_second_active_target_row v hv X hXd hXe hmax hnone p profile ha hb hc cfg
  have hρW : v w rho < v w p := by
    have h := no_second_private_entry_cut_bound v hv X hXd hXe hmax p profile ha hb hc
      cfg entry rho hentry he w hwCut
    simpa only [hθW] using h
  have hrhoK := profile.singleton_outside_core hXd entry rho hentry
  have hTK := profile.guard_complement_geometry.2.2.1
  have hTK₀ := profile.guard_complement_geometry.2.1
  have hTc := profile.guard_complement_geometry.1
  have hJK₀ : J ⊆ profile.allocatedCore := by
    intro g hg
    simp only [J, ThreePairProfile.allocatedCore, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hK₀ : profile.allocatedCore ⊆ profile.core := by
    intro g hg
    have hcases : g = p ∨ g ∈ profile.allocatedCore := Or.inr hg
    simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
      Finset.mem_insert, Finset.mem_singleton] using hcases
  have hJK := hJK₀.trans hK₀
  have hyK₀ : profile.y ∈ profile.allocatedCore := by simp [ThreePairProfile.allocatedCore]
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hAc : A.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le rho ({profile.y} : Finset Good)
  have hJc : J.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le profile.x ({profile.beta} : Finset Good)
  have hAstock : A ⊆ profile.core ∪ {rho} := by
    intro g hg
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgR | hgy
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hgR)
    · subst g
      exact Finset.mem_union_left _ (hK₀ hyK₀)
  have hApart : A ∪ {p} ∪ J ∪ T = profile.core ∪ {rho} := by
    rw [← profile.guard_complement_geometry.2.2.2]
    ext g
    simp only [A, J, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hρJ : rho ∉ J := fun h => hrhoK (hJK h)
  have hρT : rho ∉ T := fun h => hrhoK (hTK h)
  have hyJ : profile.y ∉ J := fun h => Finset.disjoint_left.mp hQJ (by simp) h
  have hyT : profile.y ∉ T := fun h => Finset.disjoint_left.mp hQT (by simp) h
  have hpJ : p ∉ J := fun h => Finset.disjoint_left.mp hQJ (by simp) h
  have hpT : p ∉ T := fun h => Finset.disjoint_left.mp hQT (by simp) h
  have hdisjoint : ∀ k l : Fin 4, k ≠ l →
      Disjoint (![A, {p}, J, T] k) (![A, {p}, J, T] l) := by
    apply four_blocks_pairwise
    · apply Finset.disjoint_singleton_right.mpr
      intro hpA
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hpA
      rcases hpA with hpR | hpy
      · exact hrhoK (Eq.mp (congrArg (fun g : Good => g ∈ profile.core) hpR) hpK)
      · exact profile.pool_ne_allocatedCore profile.y hyK₀ hpy
    · simpa only [A, Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using And.intro hρJ hyJ
    · simpa only [A, Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using And.intro hρT hyT
    · exact Finset.disjoint_singleton_left.mpr hpJ
    · exact Finset.disjoint_singleton_left.mpr hpT
    · exact hJT
  let tails := profile.allocatedCore ∪ {rho}
  have hAtails : A ⊆ tails := by
    intro g hg
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgR | hgy
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hgR)
    · subst g
      exact Finset.mem_union_left _ hyK₀
  have hJtails : J ⊆ tails := hJK₀.trans Finset.subset_union_left
  have hTold := (no_second_complement_safety v hv X hXd hXe hmax hnone p profile ha hb hc cfg).1
  have hj := no_second_guard_reach_c v hv X hXd hXe hmax p profile cfg
  have hfavoriteQ := (single_active_target_value_consequences v hv X hXd hXe hmax p profile
    hb hc cfg.q cfg.anchor_path.reachable cfg.anchor_gain cfg.anchor_before_b
    cfg.target_favourite cfg.j hj cfg.guard_gain).1
  have hqCover : ∀ g ∈ tails, v cfg.q g ≤ value v cfg.q A := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgK | hgR
    · have hgy : v cfg.q g ≤ v cfg.q profile.y := by
        by_cases h : g = profile.y
        · subst g
          exact le_rfl
        · exact (hfavoriteQ g hgK h).le
      exact hgy.trans (individual_le_pair_right v hnonneg cfg.q rho profile.y)
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact individual_le_pair_left v hnonneg cfg.q rho profile.y
  have hqTriple : ∀ g ∈ T, value v cfg.q (T.erase g) ≤ value v cfg.q A := by
    intro g hg
    apply no_second_private_entry_at_anchor v hv X hXd hXe hmax hnone p profile
      ha hb hc cfg entry rho hentry he hprivate hgainC (T.erase g) (Finset.erase_subset _ _)
    rw [Finset.card_erase_of_mem hg]
    change profile.guardComplement.card - 1 = 2
    rw [hTc]
  have hwCover : ∀ g ∈ tails, v w g ≤ value v w {p} := by
    intro g hg
    rw [value_singleton]
    rcases Finset.mem_union.mp hg with hgK | hgR
    · exact (hpoolW g hgK).le
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact hρW.le
  have hjc : cfg.j ≠ profile.c := by
    intro h
    obtain ⟨k, hk⟩ := cfg.guard_nonsource
    exact hc k (by simpa only [h] using hk)
  have hjCover : ∀ g ∈ tails, v cfg.j g ≤ value v cfg.j J := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgK | hgR
    · exact (profile.core_individual_bound v hv hXd hXe hmax cfg.j g (hK₀ hgK)).trans cfg.guard_gain.le
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact (hprivate cfg.j hjc).trans cfg.guard_gain.le
  have hcCover : ∀ g ∈ tails, v profile.c g ≤ value v profile.c T := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgK | hgR
    · exact (profile.core_individual_bound v hv hXd hXe hmax profile.c g (hK₀ hgK)).trans
        (hgainC.le.trans hρC)
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact hρC
  have haccept : ∀ k : Fin 4,
      AcceptsIndexed v (![cfg.q, w, cfg.j, profile.c] k) (![A, {p}, J, T] k) ![A, {p}, J, T] := by
    intro k
    fin_cases k
    · exact accepts_two_small_blocks_singleton_triple v hnonneg cfg.q A A J T tails p
        hAc hJc hAtails hJtails hqCover hqTriple
    · apply accepts_two_small_blocks_singleton_triple v hnonneg w {p} A J T tails p
        hAc hJc hAtails hJtails hwCover
      intro g hg
      simpa only [value_singleton] using (hTw g hg).le
    · exact accepts_two_small_blocks_singleton_triple v hnonneg cfg.j J A J T tails p
        hAc hJc hAtails hJtails hjCover (fun g hg => (hTold cfg.j hjc g hg).trans cfg.guard_gain.le)
    · exact accepts_two_small_blocks_singleton_triple v hnonneg profile.c T A J T tails p
        hAc hJc hAtails hJtails hcCover
        (fun g _ => value_mono v hnonneg profile.c (Finset.erase_subset g T))
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hw
  obtain ⟨right, pe⟩ := exists_simple_directed_path (Envy v X) he
  have hab : ∀ i, i ∈ cfg.vertices → i ∈ middle → False :=
    fun i hi hj => simple_paths_disjoint_of_unreachable pb cfg.anchor_path cfg.anchor_not_b i hj hi
  have hae := simple_paths_disjoint_of_unreachable cfg.anchor_path pe cfg.guard_not_a
  have hbe := simple_paths_disjoint_of_unreachable pb pe cfg.guard_not_b
  apply hnone
  apply three_paths_private_four_menu_completion v hnonneg X hXd p profile hc cfg.q w entry cfg.j
    rho hentry cfg.vertices middle right cfg.anchor_path pb pe hab hae hbe A {p} J T
    hApart hdisjoint _ haccept
  intro i _ _ _ hic k g hg
  fin_cases k
  · exact private_small_block_old_safe v hv X hXd hXe hmax p profile rho hprivate
      A hAstock hAc i hic g hg
  · change g ∈ ({p} : Finset Good) at hg
    change value v i (({p} : Finset Good).erase g) ≤ value v i (X i)
    have hgp : g = p := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i (X i)
  · exact profile.core_small_safe v hv hXd hXe hmax J hJc hJK i g hg
  · exact hTold i hic g hg

end EFXExcessFour

#print axioms EFXExcessFour.no_second_private_entry_above_complement
