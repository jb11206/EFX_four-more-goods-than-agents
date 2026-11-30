module

public import EFXExcessFour.SharedTripleMenus
public import EFXExcessFour.FinalMatchingRemainder
public import EFXExcessFour.FiniteMenus

/-!
# The final two old paths contradict original maximality

The r-supported x+e endpoint is proved earlier than the original anchor.
The actual best pair at the other endpoint makes alpha cover x and e.
The two supplied physical suffixes are then shifted in full, including
all their internal vertices, to construct the final partial EFX allocation.
-/

@[expose] public section

namespace EFXExcessFour

theorem final_r_x_e_precedes_anchor
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i : Fin n) (hi : data.RSupported i)
    (hgain : value v i (X i) < value v i {profile.x, profile.e}) : i < data.q := by
  have hiCut := data.r_descendant_in_cut hv hXd hXe hmax hnone i hi
  have hneq : i ≠ data.q := by
    intro heq
    have hqOutside := original_cut_path_outside v hv X hXd hXe hmax p profile
      data.source_b data.source_c data.q data.anchorVertices data.anchorPath data.gain_q
      data.q data.anchorPath.finish_mem
    have hqCut : data.InCut data.q := (congrArg (fun k => data.InCut k) heq).mp hiCut
    exact hqOutside hqCut
  by_contra hnot
  have hqi : data.q < i := by omega
  obtain ⟨_, hmaximum⟩ := data.later_threshold hv hXd hXe hmax i hiCut hqi
  have hreturn : value v i {p, profile.x} ≤ value v i (X i) := by
    apply le_of_not_gt
    intro hactive
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨i, profile.x, data.r_supported_a_reached i hi, by simp [profile.bundle_a], hactive⟩
  have hxe : profile.x ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hye : profile.y ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.bc
    (by simp [profile.bundle_b]) (by simp [profile.bundle_c])
  have hsumP := profile.pool_pair_value v i profile.a profile.x (by simp [profile.bundle_a])
  have hsumX : value v i {profile.x, profile.e} = v i profile.x + v i profile.e := by simp [value, hxe]
  have hPe : v i p < v i profile.e := by
    rw [hsumP] at hreturn
    rw [hsumX] at hgain
    linarith
  have heMax := profile.individual_le_coreMaximum v i profile.e (by simp [ThreePairProfile.core])
  have hxMax := profile.individual_le_coreMaximum v i profile.x (by simp [ThreePairProfile.core])
  rw [hmaximum] at heMax hxMax
  have hpy : v i p < v i profile.y := by
    by_contra hnotPy
    have hyp := le_of_not_gt hnotPy
    rw [max_eq_left hyp] at heMax
    exact not_le_of_gt hPe heMax
  rw [max_eq_right hpy.le] at hxMax
  have hpair : value v i {profile.x, profile.e} ≤ value v i {profile.y, profile.e} := by
    simpa [value, hxe, hye] using add_le_add_right hxMax (v i profile.e)
  exact not_lt_of_ge (shared_r_y_e_bound v hv X hXd hXe hmax p profile data hnone i hi)
    (hgain.trans_le hpair)

/-- Replacing alpha in the actual best pair by x and by e provides the
two numerical comparisons used at its final singleton recipient. -/
theorem final_best_pair_alpha_covers
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile) (t : Fin n) (H : Good)
    (hH : H ∈ X profile.b)
    (hbest : BestPairWithin v t data.matchingCore {profile.alpha, H}) :
    v t profile.x ≤ v t profile.alpha ∧ v t profile.e ≤ v t profile.alpha := by
  have hαH := goods_ne_of_distinct_bundles X hXd profile.ab
    (show profile.alpha ∈ X profile.a by simp [profile.bundle_a]) hH
  have hxH := goods_ne_of_distinct_bundles X hXd profile.ab
    (show profile.x ∈ X profile.a by simp [profile.bundle_a]) hH
  have heH := goods_ne_of_distinct_bundles X hXd profile.bc.symm
    (show profile.e ∈ X profile.c by simp [profile.bundle_c]) hH
  have hHK : H ∈ data.matchingCore := by
    have hHcases : H = profile.y ∨ H = profile.beta := by
      simpa only [profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] using hH
    rw [data.matchingCore_eq]
    rcases hHcases with rfl | rfl <;> simp
  have hxK : profile.x ∈ data.matchingCore := by rw [data.matchingCore_eq]; simp
  have heK : profile.e ∈ data.matchingCore := by rw [data.matchingCore_eq]; simp
  have hX := hbest.2.2 {profile.x, H}
    (Finset.insert_subset_iff.mpr ⟨hxK, Finset.singleton_subset_iff.mpr hHK⟩) (by simp [hxH])
  have hE := hbest.2.2 {profile.e, H}
    (Finset.insert_subset_iff.mpr ⟨heK, Finset.singleton_subset_iff.mpr hHK⟩) (by simp [heH])
  constructor
  · simpa [value, hxH, hαH] using hX
  · simpa [value, heH, hαH] using hE

set_option maxHeartbeats 1200000 in
/-- The actual final exchange. The only possible losers are b and t;
both follow the strictly improving r-supported endpoint i. All internal
old path assignments are performed by the physical suffix constructor. -/
theorem final_two_path_singleton_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i t : Fin n) (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) data.entryR i left)
    (ph : SimpleDirectedPath (Envy v X) data.entryH t right)
    (hpaths : ∀ k, k ∈ left → k ∈ right → False)
    (hib : i < profile.b) (hbt : profile.b < t)
    (hgainI : value v i (X i) < value v i {profile.x, profile.e})
    (hxAlpha : v t profile.x ≤ v t profile.alpha)
    (heAlpha : v t profile.e ≤ v t profile.alpha) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  let blocks : Fin 5 → Finset Good :=
    ![{data.r}, {profile.y}, {data.h}, {profile.x, profile.e}, {profile.alpha}]
  let tails : Finset Good := {profile.x, profile.e}
  have hTailCore : tails ⊆ profile.core := by
    simp [tails, Finset.insert_subset_iff, ThreePairProfile.core]
  have hshape : ∀ k : Fin 5, (∃ g, blocks k = {g}) ∨
      (blocks k).card ≤ 2 ∧ blocks k ⊆ tails := by
    intro k
    fin_cases k
    · exact Or.inl ⟨data.r, rfl⟩
    · exact Or.inl ⟨profile.y, rfl⟩
    · exact Or.inl ⟨data.h, rfl⟩
    · exact Or.inr ⟨Finset.card_le_two, Finset.Subset.refl _⟩
    · exact Or.inl ⟨profile.alpha, rfl⟩
  have hstock : ∀ k : Fin 5, blocks k ⊆ profile.core ∪ {data.r, data.h} := by
    intro k
    fin_cases k <;> simp [blocks, Finset.insert_subset_iff, ThreePairProfile.core]
  have hr := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hh := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hrh := data.goods_distinct hXd
  have hd := profile.distinct
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hdisjoint : ∀ k l : Fin 5, k ≠ l → Disjoint (blocks k) (blocks l) := by
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  have hsafe : ∀ k, k ≠ profile.a → k ≠ profile.b → k ≠ profile.c → k ≠ i → k ≠ t →
      ∀ u : Fin 5, ∀ g ∈ blocks u, value v k ((blocks u).erase g) ≤ value v k (X k) := by
    intro k _ _ _ _ _
    exact accepts_indexed_of_small_tails v hnonneg blocks tails hshape k (X k)
      (fun g hg => profile.core_individual_bound v hv hXd hXe hmax k g (hTailCore hg))
  have hcover : ∀ u : Fin 5, ∀ g ∈ tails,
      v (![profile.a, profile.b, profile.c, i, t] u) g ≤
        value v (![profile.a, profile.b, profile.c, i, t] u) (blocks u) := by
    intro u g hg
    fin_cases u
    · change v profile.a g ≤ value v profile.a {data.r}
      rw [value_singleton]
      exact (profile.core_individual_bound v hv hXd hXe hmax profile.a g (hTailCore hg)).trans
        data.gain_r_a.le
    · change v profile.b g ≤ value v profile.b {profile.y}
      rw [value_singleton]
      exact data.favourite_b g (hTailCore hg)
    · change v profile.c g ≤ value v profile.c {data.h}
      rw [value_singleton]
      exact (profile.core_individual_bound v hv hXd hXe hmax profile.c g (hTailCore hg)).trans
        data.gain_h_c.le
    · change v i g ≤ value v i {profile.x, profile.e}
      simpa only [value_singleton] using value_mono v hnonneg i (Finset.singleton_subset_iff.mpr hg)
    · change v t g ≤ value v t {profile.alpha}
      rw [value_singleton]
      change g ∈ ({profile.x, profile.e} : Finset Good) at hg
      rcases Finset.mem_insert.mp hg with rfl | hge
      · exact hxAlpha
      · have hge' := Finset.mem_singleton.mp hge
        subst g
        exact heAlpha
  have haccept : ∀ u : Fin 5, AcceptsIndexed v (![profile.a, profile.b, profile.c, i, t] u)
      (blocks u) blocks := by
    intro u
    exact accepts_indexed_of_small_tails v hnonneg blocks tails hshape _ _ (hcover u)
  obtain ⟨Y, hYd, hYe, _hcomplete, hYa, hYb, hYc, hYi, hYt, hfloor, _hleft, _hright⟩ :=
    two_detached_suffix_menu v hnonneg X hXd p profile data.source_a data.source_b data.source_c
      data.entryR data.entryH i t data.r data.h data.r_singleton data.h_singleton
      left right pr ph hpaths {data.r} {profile.y} {data.h} {profile.x, profile.e} {profile.alpha}
      hstock hdisjoint hsafe haccept
  apply hmax Y hYd hYe
  apply lex_improves_of_gain_before_losses i
  · intro k hki
    by_cases hka : k = profile.a
    · subst k
      rw [hYa, value_singleton]
      exact data.gain_r_a.le
    by_cases hkb : k = profile.b
    · subst k
      exact (lt_asymm hib hki).elim
    by_cases hkc : k = profile.c
    · subst k
      rw [hYc, value_singleton]
      exact data.gain_h_c.le
    have hkiNe : k ≠ i := ne_of_lt hki
    have hkt : k ≠ t := by
      intro h
      subst k
      exact lt_asymm (hib.trans hbt) hki
    exact hfloor k hka hkb hkc hkiNe hkt
  · rw [hYi]
    exact hgainI

/-- Exact endgame interface: the original maximizing pair is alpha+y or
alpha+beta at the h endpoint. Its best-pair property and the original cut
derive every numerical and priority fact needed by the final exchange. -/
theorem final_two_paths_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i t : Fin n) (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) data.entryR i left)
    (ph : SimpleDirectedPath (Envy v X) data.entryH t right)
    (hpaths : ∀ k, k ∈ left → k ∈ right → False)
    (hbt : profile.b < t)
    (hgainI : value v i (X i) < value v i {profile.x, profile.e})
    (P : Finset Good)
    (hP : P = {profile.alpha, profile.y} ∨ P = {profile.alpha, profile.beta})
    (hbest : BestPairWithin v t data.matchingCore P) : False := by
  have hiq := final_r_x_e_precedes_anchor v hv X hXd hXe hmax p profile data hnone i pr.reachable hgainI
  have hAlpha : v t profile.x ≤ v t profile.alpha ∧ v t profile.e ≤ v t profile.alpha := by
    rcases hP with rfl | rfl
    · exact final_best_pair_alpha_covers v X hXd p profile data t profile.y
        (by simp [profile.bundle_b]) hbest
    · exact final_best_pair_alpha_covers v X hXd p profile data t profile.beta
        (by simp [profile.bundle_b]) hbest
  exact final_two_path_singleton_contradiction v hv X hXd hXe hmax p profile data
    i t left right pr ph hpaths (hiq.trans data.q_before_b) hbt hgainI hAlpha.1 hAlpha.2

set_option maxHeartbeats 1200000 in
/-- If the r-side pair is x+y and the other pair is alpha+beta, the two
full suffixes and the actual source menu h,(r+p),C assign every good once.
The sole exposed old singleton is r, covered by the proved entry bounds. -/
theorem final_two_paths_xy_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (i t : Fin n) (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) data.entryR i left)
    (ph : SimpleDirectedPath (Envy v X) data.entryH t right)
    (hpaths : ∀ k, k ∈ left → k ∈ right → False)
    (hgainI : value v i (X i) < value v i {profile.x, profile.y})
    (hgainT : value v t (X t) < value v t {profile.alpha, profile.beta}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hnonneg := positive_nonnegative v hv
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have hr := profile.singleton_outside_core hXd data.entryR data.r data.r_singleton
  have hh := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hrh := data.goods_distinct hXd
  have hd := profile.distinct
  simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hpartition : ({data.h} : Finset Good) ∪ {data.r, p} ∪ X profile.c ∪
      {profile.x, profile.y} ∪ {profile.alpha, profile.beta} = profile.core ∪ {data.r, data.h} := by
    ext g
    simp only [profile.bundle_c, ThreePairProfile.core, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![{data.h}, {data.r, p}, X profile.c, {profile.x, profile.y}, {profile.alpha, profile.beta}] k)
        (![{data.h}, {data.r, p}, X profile.c, {profile.x, profile.y}, {profile.alpha, profile.beta}] l) := by
    rw [profile.bundle_c]
    apply five_blocks_pairwise
    all_goals
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      aesop
  have hshape : ∀ k : Fin 5,
      (∃ g, (![{data.h}, {data.r, p}, X profile.c, {profile.x, profile.y}, {profile.alpha, profile.beta}] k) = {g}) ∨
      (![{data.h}, {data.r, p}, X profile.c, {profile.x, profile.y}, {profile.alpha, profile.beta}] k).card ≤ 2 ∧
      (![{data.h}, {data.r, p}, X profile.c, {profile.x, profile.y}, {profile.alpha, profile.beta}] k) ⊆
        profile.core ∪ {data.r} := by
    intro k
    fin_cases k
    · exact Or.inl ⟨data.h, rfl⟩
    · exact small_pair_tail_shape _ data.r p (by simp) (by simp [ThreePairProfile.core])
    · change (∃ g, X profile.c = {g}) ∨ (X profile.c).card ≤ 2 ∧ X profile.c ⊆ profile.core ∪ {data.r}
      rw [profile.bundle_c]
      exact small_pair_tail_shape _ profile.d profile.e
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact small_pair_tail_shape _ profile.x profile.y
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    · exact small_pair_tail_shape _ profile.alpha profile.beta
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hia : i ≠ profile.a := by
    obtain ⟨hentry, _, _⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
    intro h
    exact simple_path_avoids_distinct_source pr data.source_a hentry (h ▸ pr.finish_mem)
  have hta : t ≠ profile.a := by
    obtain ⟨hentry, _, _⟩ := profile.singleton_owner_distinct data.entryH data.h data.h_singleton
    intro h
    exact simple_path_avoids_distinct_source ph data.source_a hentry (h ▸ ph.finish_mem)
  have hcover : ∀ k : Fin 5, ∀ g ∈ profile.core ∪ {data.r},
      v (![profile.a, profile.b, profile.c, i, t] k) g ≤
        value v (![profile.a, profile.b, profile.c, i, t] k)
          (![{data.h}, {data.r, p}, X profile.c, {profile.x, profile.y}, {profile.alpha, profile.beta}] k) := by
    intro k
    fin_cases k
    · apply cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
      · simpa only [value_singleton] using data.gain_h_a.le
      · simpa only [value_singleton] using horder.le
    · have hrOwn := individual_le_pair_left v hnonneg profile.b data.r p
      exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, p} data.r
        (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
          (hrB.le.trans hrOwn)) hrOwn
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile profile.c (X profile.c) data.r
        le_rfl (data.private_r profile.c profile.ac.symm)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile i {profile.x, profile.y} data.r
        hgainI.le ((data.private_r i hia).trans hgainI.le)
    · exact cover_core_and_entry v hv X hXd hXe hmax p profile t {profile.alpha, profile.beta} data.r
        hgainT.le ((data.private_r t hta).trans hgainT.le)
  apply two_detached_small_menu_completion v hnonneg X hXd p profile
    data.source_a data.source_b data.source_c data.entryR data.entryH i t data.r data.h
    data.r_singleton data.h_singleton left right pr ph hpaths
    {data.h} {data.r, p} (X profile.c) {profile.x, profile.y} {profile.alpha, profile.beta}
    (profile.core ∪ {data.r}) hpartition hdisjoint hshape _ hcover
  intro k hka _ _ _ _
  exact cover_core_and_entry v hv X hXd hXe hmax p profile k (X k) data.r le_rfl
    (data.private_r k hka)

end EFXExcessFour

#print axioms EFXExcessFour.final_r_x_e_precedes_anchor
#print axioms EFXExcessFour.final_best_pair_alpha_covers
#print axioms EFXExcessFour.final_two_path_singleton_contradiction
#print axioms EFXExcessFour.final_two_paths_contradiction
#print axioms EFXExcessFour.final_two_paths_xy_completion
