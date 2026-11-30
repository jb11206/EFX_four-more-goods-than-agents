module

public import EFXExcessFour.AnchorExchanges
public import EFXExcessFour.SharedOriginCut

/-!
# Pool dominance throughout the active target region

The favourite of an active target-region row lies in the origin or third
pair. Transferring that whole pair to the row, while the earlier anchor
improves, rules out the pair covering the pool good. The proof constructs
each two-path or three-path partial allocation explicitly.
-/

@[expose] public section

namespace EFXExcessFour

theorem member_lt_positive_pair {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Positive v) (i : Agent)
    (a b f : Good) (hab : a ≠ b) (hf : f ∈ ({a, b} : Finset Good)) :
    v i f < value v i {a, b} := by
  have hsum : value v i {a, b} = v i a + v i b := by simp [value, hab]
  rw [hsum]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with hfa | hfb
  · subst f
    linarith [hv i b]
  · subst f
    linarith [hv i a]

theorem allocated_favourite_bundle_covers_core
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (p : Good) (profile : ThreePairProfile X p)
    (i : Fin n) (f : Good) (D : Finset Good) (hfD : f ∈ D)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v i g ≤ v i f)
    (hpool : v i p ≤ value v i D) :
    ∀ g ∈ profile.core, v i g ≤ value v i D := by
  have hfBound : v i f ≤ value v i D := by
    simpa only [value_singleton] using value_mono v hv i (Finset.singleton_subset_iff.mpr hfD)
  intro g hg
  have hcases : g = p ∨ g ∈ profile.allocatedCore := by
    simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
      Finset.mem_insert, Finset.mem_singleton] using hg
  rcases hcases with hgp | hgK
  · subst g
    exact hpool
  · exact (hfavorite g hgK).trans hfBound

theorem active_target_region_pool_dominance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactiveQ : value v q (X q) < value v q {p, profile.y})
    (hearliest : ∀ w, CoreActive v X p profile w → q ≤ w)
    (j : Fin n) (hj : Relation.ReflTransGen (Envy v X) profile.c j)
    (hnotBj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta})
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hactiveW : CoreActive v X p profile w) :
    q < w ∧ ∀ g ∈ profile.allocatedCore, v w g < v w p := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
      ⟨q, profile.y, hreturn, by simp [profile.bundle_b], hactiveQ⟩
  have hbefore : q < w := lt_of_le_of_ne (hearliest w hactiveW) (by
    intro heq
    exact hnotBq (heq.symm ▸ hw))
  refine ⟨hbefore, ?_⟩
  obtain ⟨f, hfK, hfavorite, hgainF⟩ := coreActive_exists_favorite v X p profile w hactiveW
  have hfNotB : f ∉ X profile.b := by
    intro hfB
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b ⟨w, f, hw, hfB, hgainF⟩
  have hfCases : f ∈ X profile.a ∨ f ∈ X profile.c := by
    rw [profile.allocatedCore_eq_pair_union] at hfK
    rcases Finset.mem_union.mp hfK with hfAB | hfC
    · exact Or.inl ((Finset.mem_union.mp hfAB).resolve_right hfNotB)
    · exact Or.inr hfC
  let Q : Finset Good := {p, profile.y}
  have hQK : Q ⊆ profile.core := by simp [Q, ThreePairProfile.core]
  have hQc : Q.card ≤ 2 := profile.fork_pair_card.le
  have hAc : (X profile.a).card ≤ 2 := by simp [profile.bundle_a, profile.pair_a_ne]
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hQA : Disjoint Q (X profile.a) := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzA
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzy
    · subst z
      exact profile.free profile.a hzA
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ab) hzA (by simp [profile.bundle_b])
  have hQC : Disjoint Q (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzC
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzy
    · subst z
      exact profile.free profile.c hzC
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hzC
  have hfPool : v w f < v w p := by
    rcases hfCases with hfA | hfC
    · have hpairPool : value v w (X profile.a) < v w p := by
        by_contra hnot
        have hcover := allocated_favourite_bundle_covers_core v hnonneg X p profile w f
          (X profile.a) hfA hfavorite (le_of_not_gt hnot)
        exact active_two_path_exceptional_row_contradiction v hv X hXd hXe hmax p profile
          hcSource q w hq hw hnotBq hbefore Q (X profile.a) hQA hQC (hXd profile.ac)
          hQK profile.pair_a_subset_core hQc hAc hactiveQ hcover
      have hfPair : v w f < value v w (X profile.a) := by
        rw [profile.bundle_a] at hfA ⊢
        exact member_lt_positive_pair v hv w profile.x profile.alpha f profile.pair_a_ne hfA
      exact hfPair.trans hpairPool
    · have hpairPool : value v w (X profile.c) < v w p := by
        by_contra hnot
        have hcover := allocated_favourite_bundle_covers_core v hnonneg X p profile w f
          (X profile.c) hfC hfavorite (le_of_not_gt hnot)
        by_cases hCq : Relation.ReflTransGen (Envy v X) profile.c q
        · let s := profile.swapAC
          have hcore : s.core = profile.core := profile.swapAC_core
          apply active_two_path_exceptional_row_contradiction v hv X hXd hXe hmax p s
            haSource q w hCq hw hnotBq hbefore Q (X profile.c) hQC hQA (hXd profile.ac.symm)
            (hQK.trans hcore.symm.le) (profile.pair_c_subset_core.trans hcore.symm.le)
            hQc hCc hactiveQ
          intro g hg
          exact hcover g (by simpa only [hcore] using hg)
        · let J : Finset Good := {profile.x, profile.beta}
          have hJK : J ⊆ profile.core := by
            intro z hz
            simp only [J, Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hJc : J.card ≤ 2 := by
            simpa only [Finset.card_singleton] using
              Finset.card_insert_le profile.x ({profile.beta} : Finset Good)
          have hQJ : Disjoint Q J := by
            apply Finset.disjoint_left.mpr
            intro z hzQ hzJ
            simp only [Q, J, Finset.mem_insert, Finset.mem_singleton] at hzQ hzJ
            rcases hzQ with hzp | hzy
            · subst z
              rcases hzJ with hpx | hpb
              · exact profile.free profile.a (Eq.mp
                  (congrArg (fun t : Good => t ∈ X profile.a) hpx.symm)
                  (by simp [profile.bundle_a]))
              · exact profile.free profile.b (Eq.mp
                  (congrArg (fun t : Good => t ∈ X profile.b) hpb.symm)
                  (by simp [profile.bundle_b]))
            · subst z
              rcases hzJ with hyx | hyb
              · have hyA : profile.y ∈ X profile.a := by rw [hyx]; simp [profile.bundle_a]
                exact Finset.disjoint_left.mp (hXd profile.ab) hyA (by simp [profile.bundle_b])
              · exact profile.pair_b_ne hyb
          have hCJ : Disjoint (X profile.c) J := by
            apply Finset.disjoint_left.mpr
            intro z hzC hzJ
            simp only [J, Finset.mem_insert, Finset.mem_singleton] at hzJ
            rcases hzJ with hzx | hzb
            · subst z
              exact Finset.disjoint_left.mp (hXd profile.ac) (by simp [profile.bundle_a]) hzC
            · subst z
              exact Finset.disjoint_left.mp (hXd profile.bc) (by simp [profile.bundle_b]) hzC
          have hsafeQ := profile.core_small_safe v hv hXd hXe hmax Q hQc hQK
          have hsafeC := old_bundle_safe v X hXe profile.c
          have hsafeJ := profile.core_small_safe v hv hXd hXe hmax J hJc hJK
          exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
            q w j hq hw hj (Or.inl hnotBq) (Or.inl hCq) (Or.inr hnotBj)
            Q (X profile.c) J hQC hQJ hCJ hQK profile.pair_c_subset_core hJK hQc hCc hJc
            (accepts_three_of_old_floor v _ Q (X profile.c) J Q hsafeQ hsafeC hsafeJ q hactiveQ.le)
            (accepts_three_of_core_coverage v hnonneg w profile.core (X profile.c) Q
              (X profile.c) J hcover hQc hCc hJc hQK profile.pair_c_subset_core hJK)
            (accepts_three_of_old_floor v _ Q (X profile.c) J J hsafeQ hsafeC hsafeJ j hguard.le)
            q (fun _ => hactiveQ.le) (fun h => (lt_asymm hbefore h).elim)
            (fun _ => hguard.le) (Or.inl ⟨rfl, hactiveQ⟩)
      have hfPair : v w f < value v w (X profile.c) := by
        rw [profile.bundle_c] at hfC ⊢
        exact member_lt_positive_pair v hv w profile.d profile.e f profile.pair_c_ne hfC
      exact hfPair.trans hpairPool
  intro g hg
  exact (hfavorite g hg).trans_lt hfPool

end EFXExcessFour

#print axioms EFXExcessFour.active_target_region_pool_dominance
