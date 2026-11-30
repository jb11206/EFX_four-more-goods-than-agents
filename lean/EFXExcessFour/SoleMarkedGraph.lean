module

public import EFXExcessFour.MarkedDead

/-!
# The graph and safe-triple orientation of a surviving mark

All source edges and paths below are physical witnesses. In particular,
the third source's active good may differ from the good used to name B.
-/

@[expose] public section

namespace EFXExcessFour

theorem marked_b_to_a_exclusive
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi : Fin n) (g : Good) (hg : g ∈ X profile.a)
    (hgain : value v xi (X xi) < value v xi {p, g}) :
    (¬ Relation.ReflTransGen (Envy v X) profile.a xi) ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.c xi) := by
  constructor
  · intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.a (by simp)
      ⟨xi, g, hpath, hg, hgain⟩
  · intro hpath
    exact markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile hSources
      profile.a profile.c (by simp) (by simp) hmark ⟨xi, g, hpath, hg, hgain⟩

/-- The alpha-cross regional bound holds even when c is live. Only the
specific active b-endpoint needs to be excluded from the c-region. -/
theorem marked_alpha_cross_bound_general
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (hgain : value v xi (X xi) < value v xi {p, profile.x})
    (i : Fin n)
    (hi : Relation.ReflTransGen (Envy v X) profile.a i ∨
      Relation.ReflTransGen (Envy v X) profile.c i)
    (z : Good) (hz : z ∈ X profile.b) :
    value v i {profile.alpha, z} ≤ value v i (X i) := by
  rcases hi with hi | hi
  · exact ordinary_alpha_cross_bound v hv X hXd hXe hmax p profile
      (hSources profile.c (by simp)) xi hxi hgain i hi z hz
  · have hx : profile.x ∈ X profile.a := by simp [profile.bundle_a]
    have ha : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
    have hex := marked_b_to_a_exclusive v hv X hXd hXe hmax p profile hSources hmark
      xi profile.x hx hgain
    have hsub : ({profile.alpha, z} : Finset Good) ⊆ X profile.a ∪ X profile.b := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        exact Finset.mem_union_left _ ha
      · subst g
        exact Finset.mem_union_right _ hz
    have hcard : ({profile.alpha, z} : Finset Good).card ≤ 2 := by
      simpa only [Finset.card_singleton] using Finset.card_insert_le profile.alpha ({z} : Finset Good)
    have hxNot : profile.x ∉ ({profile.alpha, z} : Finset Good) := by
      intro hxD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
      rcases hxD with hxa | hxz
      · exact profile.pair_a_ne hxa
      · exact Finset.disjoint_left.mp (hXd profile.ab) hx (hxz.symm ▸ hz)
    exact marked_third_region_residual_pair_bound v hv X hXd hXe hmax p profile
      (hSources profile.a (by simp)) hmark xi hxi hex.2 profile.x hx hgain i hi
      {profile.alpha, z} hsub hcard hxNot

/-- A c-origin pool pair gives the beta-cross bound in the part of the
b-region outside a. Its path is separated by the forbidden return to b. -/
theorem marked_beta_cross_bound_outside_first
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ j, ¬ Envy v X j profile.a)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (eta : Fin n) (heta : Relation.ReflTransGen (Envy v X) profile.c eta)
    (hgain : value v eta (X eta) < value v eta {p, profile.y})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.b i)
    (hiNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i)
    (z : Good) (hz : z ∈ X profile.a) :
    value v i {profile.beta, z} ≤ value v i (X i) := by
  by_contra hbad
  have hy : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hb : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hetaNotB : ¬ Relation.ReflTransGen (Envy v X) profile.b eta := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b (by simp)
      ⟨eta, profile.y, hpath, hy, hgain⟩
  have hBcore : ({profile.beta, z} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact profile.pair_b_subset_core hb
    · subst g
      exact profile.pair_a_subset_core hz
  have hPcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      simp [ThreePairProfile.core]
    · subst g
      exact profile.pair_b_subset_core hy
  have hCB : Disjoint (X profile.c) ({profile.beta, z} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgC hgB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgB
    rcases hgB with hg | hg
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) hb hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hz hgC
  have hCP : Disjoint (X profile.c) ({p, profile.y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgC hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgP
    rcases hgP with hg | hg
    · subst g
      exact profile.free profile.c hgC
    · subst g
      exact Finset.disjoint_left.mp (hXd profile.bc) hy hgC
  have hBP : Disjoint ({profile.beta, z} : Finset Good) {p, profile.y} := by
    apply Finset.disjoint_left.mpr
    intro g hgB hgP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgB hgP
    rcases hgB with hg | hg
    · subst g
      rcases hgP with hbp | hby
      · exact profile.free profile.b
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) hbp) hb)
      · exact profile.pair_b_ne hby.symm
    · subst g
      rcases hgP with hzp | hzy
      · exact profile.free profile.a
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.a) hzp) hz)
      · exact Finset.disjoint_left.mp (hXd profile.ab) hz (hzy.symm ▸ hy)
  have hBcard : ({profile.beta, z} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le profile.beta ({z} : Finset Good)
  have hPcard : ({p, profile.y} : Finset Good).card ≤ 2 := profile.fork_pair_card.le
  exact marked_c_pair_exchange_contradiction v hv X hXd hXe hmax p profile haSource hmark
    i eta hi heta hiNotA (Or.inr hetaNotB) {profile.beta, z} {p, profile.y}
    hBcard hPcard hBcore hPcore hCB hCP hBP (lt_of_not_ge hbad) hgain

theorem marked_cycle_triple_alternative
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi eta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (heta : Relation.ReflTransGen (Envy v X) profile.c eta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hetaGain : value v eta (X eta) < value v eta {p, profile.y}) :
    DeletionSafe v (fun i => value v i (X i)) profile.forkTriple ∨
      DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b)) := by
  exact marked_cross_triple_alternative v hv X hXd hXe hmax p profile
    (hSources profile.a (by simp)) (hSources profile.b (by simp)) (hSources profile.c (by simp))
    hmark (marked_alpha_cross_bound_general v hv X hXd hXe hmax p profile hSources hmark xi hxi hxiGain)
    (marked_beta_cross_bound_outside_first v hv X hXd hXe hmax p profile
      (hSources profile.a (by simp)) hmark eta heta hetaGain)

/-- Rejection of both other blocks makes the larger C-item dominate the
whole first block; a tie inside C does not require a genericity argument. -/
theorem rejected_menu_pair_has_dominant_member
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (T Q : Finset Good) (d e : Good) (hde : d ≠ e)
    (hT : ¬ AcceptsThree v i T T Q {d, e})
    (hQ : ¬ AcceptsThree v i Q T Q {d, e}) :
    ∃ f ∈ ({d, e} : Finset Good), value v i T < v i f := by
  have dominate (d e : Good) (hne : d ≠ e) (hfav : v i e ≤ v i d)
      (hrT : ¬ AcceptsThree v i T T Q {d, e})
      (hrQ : ¬ AcceptsThree v i Q T Q {d, e}) : value v i T < v i d := by
    by_cases hle : value v i Q ≤ value v i T
    · exact rejected_larger_block_dominated_by_pair_favourite v hv i T Q d e hne hfav hle hrT
    · have hlt : value v i T < value v i Q := lt_of_not_ge hle
      have hrQ' : ¬ AcceptsThree v i Q Q T {d, e} := by
        intro h
        apply hrQ
        apply accepts_three_reorder v i Q Q T {d, e} T Q {d, e} h
        intro S hS
        rcases hS with hS | hS | hS
        · exact Or.inr (Or.inl hS)
        · exact Or.inl hS
        · exact Or.inr (Or.inr hS)
      exact hlt.trans (rejected_larger_block_dominated_by_pair_favourite v hv i Q T d e
        hne hfav hlt.le hrQ')
  by_cases hfav : v i e ≤ v i d
  · exact ⟨d, by simp, dominate d e hde hfav hT hQ⟩
  · refine ⟨e, by simp, dominate e d hde.symm (le_of_not_ge hfav) ?_ ?_⟩
    · simpa only [Finset.pair_comm e d] using hT
    · simpa only [Finset.pair_comm e d] using hQ

/-- The opposite triple cannot be safe in a counterexample with a live
c-origin edge into B. The active B-good is arbitrary, so the conclusion
survives later renaming within that pair. -/
theorem marked_cycle_opposite_triple_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi eta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (heta : Relation.ReflTransGen (Envy v X) profile.c eta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (g : Good) (hg : g ∈ X profile.b)
    (hetaGain : value v eta (X eta) < value v eta {p, g})
    (hT : DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  have hbSource := hSources profile.b (by simp)
  have hcSource := hSources profile.c (by simp)
  have hex := marked_b_to_a_exclusive v hv X hXd hXe hmax p profile hSources hmark
    xi profile.x (by simp [profile.bundle_a]) hxiGain
  obtain ⟨w, f, left, pa, hf, hfavorite, hactiveW, earlier, hearlier, hpriority⟩ := hmark
  have hwNotC : ¬ Relation.ReflTransGen (Envy v X) profile.c w := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
      ⟨w, f, hpath, hf, hactiveW⟩
  have hnotAB : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.b := by
    intro hpath
    exact profile.ab (source_reachable_eq profile.b hbSource hpath)
  have hnotCB : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.b := by
    intro hpath
    exact profile.bc.symm (source_reachable_eq profile.b hbSource hpath)
  let T : Finset Good := insert profile.alpha (X profile.b)
  let Q : Finset Good := {p, profile.x}
  have hQ : DeletionSafe v (fun i => value v i (X i)) Q :=
    profile.core_pair_safe v hv hXd hXe hmax p profile.x
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hC := old_bundle_safe v X hXe profile.c
  obtain ⟨hTQ, hTC, hQC, hparts⟩ := asymmetric_menu_inventory X hXd p profile
  have hQsub : Q ⊆ X profile.a ∪ {p} := by
    intro z hz
    change z ∈ ({p, profile.x} : Finset Good) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · subst z
      simp
    · subst z
      exact Finset.mem_union_left _ (by simp [profile.bundle_a])
  have hQlow := marked_endpoint_replacement_bound v hnonneg X hXd hXe hmax p profile
    pa earlier hearlier hpriority f hfavorite Q hQsub hQ
  have hwRejectQ : ¬ AcceptsThree v w Q T Q (X profile.c) := by
    intro hacc
    have hf' : f = profile.d ∨ f = profile.e := by
      simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hf
    rcases hf' with hfd | hfe
    · have htest := hacc (X profile.c) (Or.inr (Or.inr rfl)) profile.e
        (by simp [profile.bundle_c])
      have heq : (X profile.c).erase profile.e = {profile.d} := by
        rw [profile.bundle_c]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hze, hzd | hze'⟩
          · exact hzd
          · exact False.elim (hze hze')
        · intro hzd
          refine ⟨?_, Or.inl hzd⟩
          intro hze
          exact profile.pair_c_ne (hzd.symm.trans hze)
      rw [heq, value_singleton] at htest
      rw [hfd] at hQlow
      exact (not_lt_of_ge htest) hQlow
    · have htest := hacc (X profile.c) (Or.inr (Or.inr rfl)) profile.d
        (by simp [profile.bundle_c])
      have heq : (X profile.c).erase profile.d = {profile.e} := by
        rw [profile.bundle_c]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzd, hzd' | hze⟩
          · exact False.elim (hzd hzd')
          · exact hze
        · intro hze
          refine ⟨?_, Or.inr hze⟩
          intro hzd
          exact profile.pair_c_ne (hzd.symm.trans hze)
      rw [heq, value_singleton] at htest
      rw [hfe] at hQlow
      exact (not_lt_of_ge htest) hQlow
  have hwRejectT : ¬ AcceptsThree v w T T Q (X profile.c) := by
    intro hacc
    exact hnone (two_reachable_safe_menu_completion v hnonneg X hXd hXe p profile hcSource
      w xi pa.reachable hxi hex.1 T Q (X profile.c) hTQ hTC hQC hparts hT hQ hC hacc
      (accepts_three_of_old_floor v _ T Q (X profile.c) Q hT hQ hC xi hxiGain.le)
      (accepts_three_of_old_floor v _ T Q (X profile.c) (X profile.c) hT hQ hC profile.c le_rfl))
  have hwAcceptC : AcceptsThree v w (X profile.c) T Q (X profile.c) := by
    rcases accepts_one_of_three v hnonneg w T Q (X profile.c) with h | h | h
    · exact False.elim (hwRejectT h)
    · exact False.elim (hwRejectQ h)
    · exact h
  have hetaRejectQ : ¬ AcceptsThree v eta Q T Q (X profile.c) := by
    intro hacc
    have hparts' : X profile.c ∪ T ∪ Q = profile.core := by
      calc
        X profile.c ∪ T ∪ Q = T ∪ Q ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    have hbFloor : value v profile.b (X profile.b) ≤ value v profile.b T :=
      value_mono v hnonneg profile.b (Finset.subset_insert _ _)
    exact hnone (three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
      w profile.b eta pa.reachable Relation.ReflTransGen.refl heta hnotAB hwNotC hnotCB
      (X profile.c) T Q hTC.symm hQC.symm hTQ hparts' hC hT hQ hwAcceptC.rotate_right
      (accepts_three_of_old_floor v _ (X profile.c) T Q T hC hT hQ profile.b hbFloor)
      hacc.rotate_right)
  have hetaRejectT : ¬ AcceptsThree v eta T T Q (X profile.c) := by
    intro hacc
    have hparts' : X profile.c ∪ Q ∪ T = profile.core := by
      calc
        X profile.c ∪ Q ∪ T = T ∪ Q ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    exact hnone (three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
      w xi eta pa.reachable hxi heta hex.1 hwNotC hex.2
      (X profile.c) Q T hQC.symm hTC.symm hTQ.symm hparts' hC hQ hT hwAcceptC.swap_outer
      (accepts_three_of_old_floor v _ (X profile.c) Q T Q hC hQ hT xi hxiGain.le)
      hacc.swap_outer)
  have hrT : ¬ AcceptsThree v eta T T Q {profile.d, profile.e} := by
    simpa only [profile.bundle_c] using hetaRejectT
  have hrQ : ¬ AcceptsThree v eta Q T Q {profile.d, profile.e} := by
    simpa only [profile.bundle_c] using hetaRejectQ
  obtain ⟨f', hf', hdom⟩ := rejected_menu_pair_has_dominant_member v hnonneg eta T Q
    profile.d profile.e profile.pair_c_ne hrT hrQ
  have hfC : f' ∈ X profile.c := by simpa only [profile.bundle_c] using hf'
  have hgT : g ∈ T := Finset.mem_insert_of_mem hg
  have hgLe : v eta g ≤ value v eta T := by
    simpa only [value_singleton] using value_mono v hnonneg eta (Finset.singleton_subset_iff.mpr hgT)
  have hpg : p ≠ g := fun heq => profile.free profile.b
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.b) heq.symm) hg)
  have hpf : p ≠ f' := fun heq => profile.free profile.c
    (Eq.mp (congrArg (fun z : Good => z ∈ X profile.c) heq.symm) hfC)
  have hgainF : value v eta (X eta) < value v eta {p, f'} := by
    have hG : value v eta {p, g} = v eta p + v eta g := by simp [value, hpg]
    have hF : value v eta {p, f'} = v eta p + v eta f' := by simp [value, hpf]
    rw [hG] at hetaGain
    rw [hF]
    linarith
  exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
    ⟨eta, f', heta, hfC, hgainF⟩

/-- With a named active B-good, the safe-triple alternative has a forced
orientation in every putative counterexample. -/
theorem marked_cycle_safe_triple
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi eta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (heta : Relation.ReflTransGen (Envy v X) profile.c eta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (hetaGain : value v eta (X eta) < value v eta {p, profile.y}) :
    DeletionSafe v (fun i => value v i (X i)) profile.forkTriple ∧
      ¬ DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b)) := by
  have hnot : ¬ DeletionSafe v (fun i => value v i (X i)) (insert profile.alpha (X profile.b)) := by
    intro hsafe
    exact hnone (marked_cycle_opposite_triple_completion v hv X hXd hXe hmax p profile
      hSources hmark xi eta hxi heta hxiGain profile.y (by simp [profile.bundle_b]) hetaGain hsafe)
  refine ⟨?_, hnot⟩
  rcases marked_cycle_triple_alternative v hv X hXd hXe hmax p profile hSources hmark
    xi eta hxi heta hxiGain hetaGain with hsafe | hsafe
  · exact hsafe
  · exact False.elim (hnot hsafe)

/-- An optional a-to-b edge supplies a full ordinary fork, even if its
endpoint initially has c-ancestry and its active good differs from the
one used by the known c-origin edge. -/
theorem marked_cycle_optional_edge_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (xi eta zeta : Fin n)
    (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (heta : Relation.ReflTransGen (Envy v X) profile.c eta)
    (hzeta : Relation.ReflTransGen (Envy v X) profile.a zeta)
    (hxiGain : value v xi (X xi) < value v xi {p, profile.x})
    (g : Good) (hg : g ∈ X profile.b)
    (hetaGain : value v eta (X eta) < value v eta {p, g})
    (hzetaGain : value v zeta (X zeta) < value v zeta {p, profile.y}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  have haSource := hSources profile.a (by simp)
  have hbSource := hSources profile.b (by simp)
  have hcSource := hSources profile.c (by simp)
  have hAlpha := marked_alpha_cross_bound_general v hv X hXd hXe hmax p profile
    hSources hmark xi hxi hxiGain
  have hBeta : ∀ i, Relation.ReflTransGen (Envy v X) profile.b i →
      ∀ z ∈ X profile.a, value v i {profile.beta, z} ≤ value v i (X i) := by
    intro i hi z hz
    exact ordinary_alpha_cross_bound v hv X hXd hXe hmax p profile.swapAB hcSource
      zeta hzeta hzetaGain i hi z hz
  have hT : DeletionSafe v (fun i => value v i (X i)) profile.forkTriple := by
    rcases marked_cross_triple_alternative v hv X hXd hXe hmax p profile haSource hbSource hcSource
      hmark hAlpha (fun i hi _ => hBeta i hi) with hsafe | hsafe
    · exact hsafe
    · exact False.elim (hnone (marked_cycle_opposite_triple_completion v hv X hXd hXe hmax p
        profile hSources hmark xi eta hxi heta hxiGain g hg hetaGain hsafe))
  have hex := marked_b_to_a_exclusive v hv X hXd hXe hmax p profile hSources hmark
    xi profile.x (by simp [profile.bundle_a]) hxiGain
  have hzetaNotB : ¬ Relation.ReflTransGen (Envy v X) profile.b zeta := by
    intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.b (by simp)
      ⟨zeta, profile.y, hpath, by simp [profile.bundle_b], hzetaGain⟩
  let T := profile.forkTriple
  let P : Finset Good := {p, profile.y}
  have hP : DeletionSafe v (fun i => value v i (X i)) P :=
    profile.core_pair_safe v hv hXd hXe hmax p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hC := old_bundle_safe v X hXe profile.c
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hparts := profile.fork_partition
  have haFloor : value v profile.a (X profile.a) ≤ value v profile.a T :=
    value_mono v hnonneg profile.a (Finset.subset_union_left)
  have hxiRejectP : ¬ AcceptsThree v xi P T P (X profile.c) := by
    intro hacc
    exact hnone (two_reachable_safe_menu_completion v hnonneg X hXd hXe p profile hcSource
      profile.a xi Relation.ReflTransGen.refl hxi hex.1 T P (X profile.c) hTP hTC hPC hparts
      hT hP hC (accepts_three_of_old_floor v _ T P (X profile.c) T hT hP hC profile.a haFloor)
      hacc (accepts_three_of_old_floor v _ T P (X profile.c) (X profile.c) hT hP hC profile.c le_rfl))
  have hxiRejectT : ¬ AcceptsThree v xi T T P (X profile.c) := by
    intro hacc
    have hparts' : P ∪ T ∪ X profile.c = profile.core := by
      calc
        P ∪ T ∪ X profile.c = T ∪ P ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    have hacc' : AcceptsThree v xi T P T (X profile.c) := by
      apply accepts_three_reorder v xi T T P (X profile.c) P T (X profile.c) hacc
      intro S hS
      rcases hS with hS | hS | hS
      · exact Or.inr (Or.inl hS)
      · exact Or.inl hS
      · exact Or.inr (Or.inr hS)
    exact hnone (two_reachable_safe_menu_completion v hnonneg X hXd hXe p profile hcSource
      zeta xi hzeta hxi hex.1 P T (X profile.c) hTP.symm hPC hTC hparts' hP hT hC
      (accepts_three_of_old_floor v _ P T (X profile.c) P hP hT hC zeta hzetaGain.le)
      hacc' (accepts_three_of_old_floor v _ P T (X profile.c) (X profile.c) hP hT hC profile.c le_rfl))
  have hxiAcceptC : AcceptsThree v xi (X profile.c) T P (X profile.c) := by
    rcases accepts_one_of_three v hnonneg xi T P (X profile.c) with h | h | h
    · exact False.elim (hxiRejectT h)
    · exact False.elim (hxiRejectP h)
    · exact h
  have hzetaNotC : ¬ Relation.ReflTransGen (Envy v X) profile.c zeta := by
    intro hpath
    have hnotCA : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.a := by
      intro hca
      exact profile.ac.symm (source_reachable_eq profile.a haSource hca)
    have hparts' : T ∪ X profile.c ∪ P = profile.core := by
      calc
        T ∪ X profile.c ∪ P = T ∪ P ∪ X profile.c := by ac_rfl
        _ = profile.core := hparts
    exact hnone (three_reachable_safe_menu_completion v hnonneg X hXd hXe p profile
      profile.a xi zeta Relation.ReflTransGen.refl hxi hpath hex.1 hnotCA hex.2
      T (X profile.c) P hTC hTP hPC.symm hparts' hT hC hP
      (accepts_three_of_old_floor v _ T (X profile.c) P T hT hC hP profile.a haFloor)
      hxiAcceptC.swap_last
      (accepts_three_of_old_floor v _ T (X profile.c) P P hT hC hP zeta hzetaGain.le))
  have hxiA : xi ≠ profile.a := by
    intro heq
    subst xi
    exact hex.1 Relation.ReflTransGen.refl
  have hxiB : xi ≠ profile.b := preferred_pool_pair_not_b v hv X hXd hXe hmax p profile
    xi hxiGain (hBeta xi hxi profile.x (by simp [profile.bundle_a]))
  have hxiC : xi ≠ profile.c := by
    intro heq
    subst xi
    exact hex.2 Relation.ReflTransGen.refl
  have hzetaA : zeta ≠ profile.a := preferred_pool_pair_not_b v hv X hXd hXe hmax p
    profile.swapAB zeta hzetaGain (hAlpha zeta (Or.inl hzeta) profile.y (by simp [profile.bundle_b]))
  have hzetaB : zeta ≠ profile.b := by
    intro heq
    subst zeta
    exact hzetaNotB Relation.ReflTransGen.refl
  have hzetaC : zeta ≠ profile.c := by
    intro heq
    subst zeta
    exact hzetaNotC Relation.ReflTransGen.refl
  let cfg : ForkConfiguration v X p profile := {
    xi := xi, zeta := zeta, source_a := haSource, source_b := hbSource,
    xi_singleton := profile.singletons xi hxiA hxiB hxiC,
    zeta_singleton := profile.singletons zeta hzetaA hzetaB hzetaC,
    reach_b_xi := hxi, reach_a_zeta := hzeta,
    not_a_xi := hex.1, not_c_xi := hex.2,
    not_b_zeta := hzetaNotB, not_c_zeta := hzetaNotC,
    gain_q := hxiGain, gain_p := hzetaGain, safe_triple := hT,
    cross_observer := by
      rintro ⟨i, hi⟩
      have hexI := alpha_cross_exclusive_b v hv X hXd hXe hmax p profile hAlpha
        i profile.y (by simp [profile.bundle_b]) hi
      exact ⟨i, hexI.1, hexI.2.1, hi⟩ }
  exact hnone (fork_menu_completion v hv hgeneric X hXd hXe hmax p profile cfg)

/-- The optional a-to-b edge is absent whenever the marked target c is
live in a putative counterexample. Every chosen active good is obtained
from an actual source edge and renamed within its existing pair. -/
theorem marked_nondead_no_ab
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcLive : ¬ DeadSource v X p profile profile.c) :
    ¬ SourceEdge v X p profile.a profile.b := by
  rintro ⟨zeta, h, hzeta, hh, hzetaGain⟩
  obtain ⟨xi, g, hxi, hg, hxiGain⟩ :=
    marked_ac_forces_ba v hv X hXd hXe hmax p profile hSources hmark
  obtain ⟨eta, k, heta, hk, hetaGain⟩ :=
    marked_ac_nondead_forces_cb v hv X hXd hXe hmax p profile hSources hmark hcLive
  obtain ⟨q, hqa, hqb, hqc, hqx, hqy, hcore, howners⟩ :=
    profile.exists_named_first_two_goods g h hg hh
  have hSourcesQ : ∀ s ∈ q.pairOwners, ∀ i, ¬ Envy v X i s := by
    intro s hs
    apply hSources s
    simpa only [howners] using hs
  have hmarkQ : MarkedSourceEdge v X p q q.a q.c := by
    rw [hqa, hqc]
    exact markedSourceEdge_of_same_core v X p profile q hcore hmark
  exact hnone (marked_cycle_optional_edge_completion v hv hgeneric X hXd hXe hmax p q
    hSourcesQ hmarkQ xi eta zeta (by simpa only [hqb] using hxi)
    (by simpa only [hqc] using heta) (by simpa only [hqa] using hzeta)
    (by simpa only [hqx] using hxiGain) k (by simpa only [hqb] using hk) hetaGain
    (by simpa only [hqy] using hzetaGain))

end EFXExcessFour

#print axioms EFXExcessFour.marked_cycle_triple_alternative
#print axioms EFXExcessFour.marked_cycle_opposite_triple_completion
#print axioms EFXExcessFour.marked_nondead_no_ab
