module

public import EFXExcessFour.NoSecondPriority

/-!
# The complete no-second-guard exclusion

All comparisons used in the closing allocation are conclusions of the
preceding actual-menu lemmas. The statement retains only the geometric
case hypotheses and the already established zero-mark property.
-/

@[expose] public section

namespace EFXExcessFour

theorem no_second_nonsource_guard_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (hNoMarks : ∀ r s,
      (r = profile.a ∨ r = profile.b ∨ r = profile.c) →
      (s = profile.a ∨ s = profile.b ∨ s = profile.c) →
      ¬ MarkedSourceEdge v X p profile r s)
    (cfg : NoSecondConfiguration v X p profile) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hba := no_second_target_before_origin v hv X hXd hXe hmax hnone
    p profile ha hb hc hNoMarks cfg
  obtain ⟨_, hcoreA, _⟩ := no_second_origin_values v hv X hXd hXe hmax hnone
    p profile ha hb hc cfg
  have hex : ∃ w, Relation.ReflTransGen (Envy v X) profile.b w ∧ CoreActive v X p profile w := by
    by_contra hnot
    exact cfg.target_nondead (fun w hw hactive => hnot ⟨w, hw, hactive⟩)
  obtain ⟨w, hw, hactive⟩ := hex
  have hwa : w < profile.a :=
    (active_endpoint_le_source v hv X hXd hXe hmax p profile hNoMarks
      profile.b w hb hw hactive).trans_lt hba
  obtain ⟨z, hz, hgain⟩ := hactive
  have hzA : z ∈ X profile.a := by
    have howners : (z ∈ X profile.a ∨ z ∈ X profile.b) ∨ z ∈ X profile.c := by
      simpa only [profile.allocatedCore_eq_pair_union, Finset.mem_union] using hz
    rcases howners with (h | h) | h
    · exact h
    · exact (source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
        profile.y profile.beta profile.pair_b_ne profile.bundle_b ⟨w, z, hw, h, hgain⟩).elim
    · exact (no_second_target_no_third v hv X hXd hXe hmax hnone
        p profile ha hb hc cfg w hw z h hgain).elim
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hyp : profile.y ≠ p := by
    intro h
    exact profile.free profile.b (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) h) hyB)
  have hyz : profile.y ≠ z := goods_ne_of_distinct_bundles X hXd profile.ab.symm hyB hzA
  have hAB : Disjoint ({profile.y} : Finset Good) {p, z} := by
    apply Finset.disjoint_left.mpr
    intro g hg hgz
    have hgy : g = profile.y := Finset.mem_singleton.mp hg
    subst g
    rcases Finset.mem_insert.mp hgz with h | h
    · exact hyp h
    · exact hyz (Finset.mem_singleton.mp h)
  have hAC : Disjoint ({profile.y} : Finset Good) (X profile.c) :=
    (hXd profile.bc).mono_left (Finset.singleton_subset_iff.mpr hyB)
  have hBC : Disjoint ({p, z} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgC
    rcases Finset.mem_insert.mp hg with hgp | hgz
    · subst g
      exact profile.free profile.c hgC
    · have hgz' : g = z := Finset.mem_singleton.mp hgz
      subst g
      exact Finset.disjoint_left.mp (hXd profile.ac) hzA hgC
  have hAK : ({profile.y} : Finset Good) ⊆ profile.core := by
    intro g hg
    have hgy := Finset.mem_singleton.mp hg
    subst g
    simp [ThreePairProfile.core]
  have hBK : ({p, z} : Finset Good) ⊆ profile.core := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgp | hgz
    · subst g
      simp [ThreePairProfile.core]
    · have hgz' : g = z := Finset.mem_singleton.mp hgz
      subst g
      exact profile.pair_a_subset_core hzA
  have hAc : ({profile.y} : Finset Good).card ≤ 2 := by simp
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hAold := profile.core_small_safe v hv hXd hXe hmax {profile.y} hAc hAK
  have hBold := profile.core_small_safe v hv hXd hXe hmax {p, z} Finset.card_le_two hBK
  have hCold := old_bundle_safe v X hXe profile.c
  have hcoverA : ∀ g ∈ profile.core, v profile.a g ≤ value v profile.a {profile.y} := by
    intro g hg
    rw [value_singleton]
    exact (profile.individual_le_coreMaximum v profile.a g hg).trans hcoreA.le
  have hnotBa : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.a :=
    fun h => profile.ab.symm (source_reachable_eq profile.a ha h)
  have hnotCa : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.a :=
    fun h => profile.ac.symm (source_reachable_eq profile.a ha h)
  have hnotBc : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.c :=
    fun h => profile.bc (source_reachable_eq profile.c hc h)
  exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
    profile.a w profile.c Relation.ReflTransGen.refl hw Relation.ReflTransGen.refl
    (Or.inl hnotBa) (Or.inl hnotCa) (Or.inr hnotBc)
    {profile.y} {p, z} (X profile.c) hAB hAC hBC hAK hBK profile.pair_c_subset_core
    hAc Finset.card_le_two hCc
    (accepts_three_of_core_coverage v hnonneg profile.a profile.core {profile.y}
      {profile.y} {p, z} (X profile.c) hcoverA hAc Finset.card_le_two hCc hAK hBK
      profile.pair_c_subset_core)
    (accepts_three_of_old_floor v _ _ _ _ _ hAold hBold hCold w hgain.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hAold hBold hCold profile.c le_rfl)
    w (fun h => (lt_asymm hwa h).elim) (fun _ => hgain.le) (fun _ => le_rfl)
    (Or.inr (Or.inl ⟨rfl, hgain⟩))

end EFXExcessFour

#print axioms EFXExcessFour.no_second_nonsource_guard_impossible
