module

public import EFXExcessFour.OwnFavouriteGuard
public import EFXExcessFour.SourceGuardGate
public import EFXExcessFour.InitialGuard
public import EFXExcessFour.Anchor

/-!
# Reanchoring an own-favourite origin

An initial complementary guard is selected from the real source menu.
An a-path exchange excludes origin ancestry, and the proved source-c gate
excludes a source endpoint. The remaining actual nonsource guard invokes
the private-entry complete menus, including either naming of A's goods.
-/

@[expose] public section

namespace EFXExcessFour

theorem oriented_guard_not_origin_of_source_priority
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (hab : profile.a < profile.b)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (j : Fin n) (hguard : value v j (X j) < value v j {profile.x, profile.beta}) :
    ¬ Relation.ReflTransGen (Envy v X) profile.a j := by
  intro haj
  let J : Finset Good := {profile.x, profile.beta}
  let Q : Finset Good := {p, profile.y}
  have hnonneg := positive_nonnegative v hv
  have hJK : J ⊆ profile.core := by
    intro g hg
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hQK : Q ⊆ profile.core := by
    intro g hg
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  obtain ⟨hQJ, _hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hCsub : X profile.c ⊆ ({profile.alpha, profile.d, profile.e} : Finset Good) := by
    rw [profile.bundle_c]
    intro g hg
    exact Finset.mem_insert_of_mem hg
  have hJC := hJT.mono_right hCsub
  have hQC := (profile.fork_disjoint hXd).2.2
  have hJcore := profile.pair_safe_at_coreMaximum v hnonneg profile.x profile.beta
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hQcore := profile.pair_safe_at_coreMaximum v hnonneg p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hCcard : (X profile.c).card = 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hCcore := profile.two_good_subset_safe_coreMaximum v hnonneg (X profile.c)
    profile.pair_c_subset_core hCcard
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hJold : DeletionSafe v (fun i => value v i (X i)) J :=
    fun i g hg => (hJcore i g hg).trans (hcoreOld i)
  have hQold : DeletionSafe v (fun i => value v i (X i)) Q :=
    fun i g hg => (hQcore i g hg).trans (hcoreOld i)
  have hCold : DeletionSafe v (fun i => value v i (X i)) (X profile.c) :=
    fun i g hg => hXe i profile.c g hg
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr hfavourite).trans
      (individual_le_pair_right v hnonneg profile.b p profile.y)
  have haccB := accepts_three_of_old_floor v (profile.coreMaximum v) J Q (X profile.c) Q
    hJcore hQcore hCcore profile.b hcoverB
  exact origin_protected_path_menu_contradiction v hnonneg X hXd hXe hmax p profile hb hc
    j haj J Q (X profile.c) hQJ.symm hJC hQC
    (Finset.union_subset (Finset.union_subset hJK hQK) profile.pair_c_subset_core)
    hJold hQold hCold hguard haccB le_rfl hab

theorem own_favourite_oriented_guard_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hqb : q < profile.b)
    (hfavouriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hab : profile.a < profile.b)
    (hfavouriteA : ∃ f ∈ X profile.a, ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f)
    (j : Fin n) (hnotbj : ¬ Relation.ReflTransGen (Envy v X) profile.b j)
    (hguard : value v j (X j) < value v j {profile.x, profile.beta}) : False := by
  have hnotaj := oriented_guard_not_origin_of_source_priority v hv X hXd hXe hmax p profile
    hb hc hab hfavouriteB j hguard
  have hja : j ≠ profile.a := by
    intro h
    subst j
    exact hnotaj Relation.ReflTransGen.refl
  have hjb : j ≠ profile.b := by
    intro h
    subst j
    exact hnotbj Relation.ReflTransGen.refl
  by_cases hjc : j = profile.c
  · have hsourceGain : value v profile.c (X profile.c) < value v profile.c {profile.x, profile.beta} := by
      rw [hjc] at hguard
      exact hguard
    let cfg : SourceGuardConfiguration v X p profile := {
      q := q
      vertices := vertices
      anchor_path := path
      anchor_gain := hactive
      anchor_not_b := hnotbq
      anchor_before_b := hqb
      target_favourite := hfavouriteB
      source_guard_gain := hsourceGain }
    exact (not_lt_of_ge (source_c_guard_priority v hv X hXd hXe hmax hnone p profile
      ha hb hc cfg).1.le) hab
  · obtain ⟨rho, hj⟩ := profile.singletons j hja hjb hjc
    have hIn := singleton_has_envier v hv X hXd hXe hmax p profile.free j rho hj
    exact own_favourite_supported_origin_impossible v hv X hXd hXe hmax hnone p profile
      ha hb hc q vertices path hactive hnotbq hqb hfavouriteB hab hfavouriteA
      j hIn hnotaj hnotbj hguard

/-- The normalized reanchoring proposition. Its initial uniquely-c
nonsource guard is derived from the source menu, with both possible names
of the preferred origin good handled explicitly. -/
theorem normalized_own_favourite_origin_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hactive : value v q (X q) < value v q {p, profile.y}) (hqb : q < profile.b)
    (hfavouriteB : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hab : profile.a < profile.b)
    (hfavouriteA : ∃ f ∈ X profile.a, ∀ g ∈ profile.core, v profile.a g ≤ v profile.a f) :
    False := by
  have hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q := by
    intro h
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.b
      profile.y profile.beta profile.pair_b_ne profile.bundle_b
      ⟨q, profile.y, h, by simp [profile.bundle_b], hactive⟩
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hq
  obtain ⟨j, _hcj, hnotbj, z, hz, hguard⟩ := initial_complementary_guard_pair v hv X hXd hXe hmax
    p profile ha hb hc q hq hactive hqb hfavouriteB hnone
  have hzCases : z = profile.x ∨ z = profile.alpha := by
    simpa only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hz
  rcases hzCases with hzx | hzα
  · subst z
    exact own_favourite_oriented_guard_impossible v hv X hXd hXe hmax hnone p profile ha hb hc
      q vertices path hactive hnotbq hqb hfavouriteB hab hfavouriteA j hnotbj hguard
  · subst z
    let swapped := profile.swapWithinA
    have hK : swapped.core = profile.core := by
      ext g
      simp only [swapped, ThreePairProfile.swapWithinA, ThreePairProfile.core,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hB : ∀ g ∈ swapped.core, v swapped.b g ≤ v swapped.b swapped.y := by
      intro g hg
      rw [hK] at hg
      exact hfavouriteB g hg
    have hA : ∃ f ∈ X swapped.a, ∀ g ∈ swapped.core, v swapped.a g ≤ v swapped.a f := by
      obtain ⟨f, hf, hfavourite⟩ := hfavouriteA
      refine ⟨f, hf, ?_⟩
      intro g hg
      rw [hK] at hg
      exact hfavourite g hg
    exact own_favourite_oriented_guard_impossible v hv X hXd hXe hmax hnone p swapped ha hb hc
      q vertices path hactive hnotbq hqb hB hab hA j hnotbj hguard

end EFXExcessFour

#print axioms EFXExcessFour.oriented_guard_not_origin_of_source_priority
#print axioms EFXExcessFour.normalized_own_favourite_origin_impossible
