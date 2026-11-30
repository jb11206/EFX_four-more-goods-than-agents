module

public import EFXExcessFour.MultiPathMenus
public import EFXExcessFour.ProfileConstruction

/-!
# Regional bounds forced by opposing preferred pairs

An active pair at a b-reached row prevents an a-reached row from preferring
a disjoint residual core pair. The proof shifts both actual old paths and
retains the third source pair, yielding a physical partial EFX improvement.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

theorem pair_a_subset_core (profile : ThreePairProfile X p) : X profile.a ⊆ profile.core := by
  intro g hg
  rw [profile.core_eq_old_pairs]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hg))

theorem pair_b_subset_core (profile : ThreePairProfile X p) : X profile.b ⊆ profile.core := by
  intro g hg
  rw [profile.core_eq_old_pairs]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg))

theorem pair_c_subset_core (profile : ThreePairProfile X p) : X profile.c ⊆ profile.core := by
  intro g hg
  rw [profile.core_eq_old_pairs]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)

end ThreePairProfile

/-- A preferred pool pair targeting the a-pair forbids an a-region preference
for any disjoint residual pair in the two released old pairs. The third pair
is retained at its actual source. -/
theorem regional_residual_pair_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (xi : Fin n) (hxi : Relation.ReflTransGen (Envy v X) profile.b xi)
    (g : Good) (hg : g ∈ X profile.a)
    (hactive : value v xi (X xi) < value v xi {p, g})
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.a i)
    (D : Finset Good) (hDsub : D ⊆ X profile.a ∪ X profile.b)
    (hDcard : D.card ≤ 2) (hgNot : g ∉ D) :
    value v i D ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hprefer : value v i (X i) < value v i D := lt_of_not_ge hbad
  have hnonneg := positive_nonnegative v hv
  have hxiNotA : ¬ Relation.ReflTransGen (Envy v X) profile.a xi := by
    intro hreturn
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.a
      profile.x profile.alpha profile.pair_a_ne profile.bundle_a
      ⟨xi, g, hreturn, hg, hactive⟩
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hi
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hxi
  have hpaths : ∀ z, z ∈ left → z ∈ middle → False :=
    simple_paths_disjoint_of_unreachable pa pb hxiNotA
  have hcLeft : profile.c ∉ left := by
    intro hc
    exact profile.ac (source_reachable_eq profile.c hcSource (pa.reaches_mem _ hc))
  have hcMiddle : profile.c ∉ middle := by
    intro hc
    exact profile.bc (source_reachable_eq profile.c hcSource (pb.reaches_mem _ hc))
  have hpNot : p ∉ D := by
    intro hpD
    rcases Finset.mem_union.mp (hDsub hpD) with hpa | hpb
    · exact profile.free profile.a hpa
    · exact profile.free profile.b hpb
  have hDQ : Disjoint D ({p, g} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzD hzQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzg
    · subst z
      exact hpNot hzD
    · subst z
      exact hgNot hzD
  have hDC : Disjoint D (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro z hzD hzC
    rcases Finset.mem_union.mp (hDsub hzD) with hzA | hzB
    · exact Finset.disjoint_left.mp (hXd profile.ac) hzA hzC
    · exact Finset.disjoint_left.mp (hXd profile.bc) hzB hzC
  have hQC : Disjoint ({p, g} : Finset Good) (X profile.c) := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
    rcases hzQ with hzp | hzg
    · subst z
      exact profile.free profile.c hzC
    · subst z
      exact Finset.disjoint_left.mp (hXd profile.ac) hg hzC
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hgCore : g ∈ profile.core := profile.pair_a_subset_core hg
  have hDcore : D ⊆ profile.core := by
    intro z hzD
    rcases Finset.mem_union.mp (hDsub hzD) with hzA | hzB
    · exact profile.pair_a_subset_core hzA
    · exact profile.pair_b_subset_core hzB
  have hQcore : ({p, g} : Finset Good) ⊆ profile.core := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzp | hzg
    · subst z
      exact hpCore
    · subst z
      exact hgCore
  have hstock : D ∪ {p, g} ∪ X profile.c ⊆ profile.core := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact hDcore hz
      · exact hQcore hz
    · exact profile.pair_c_subset_core hz
  have hsafeD : DeletionSafe v (fun j => value v j (X j)) D := by
    intro j z hz
    exact deletion_bound_card_le_two v j D _ (value_nonnegative v hnonneg j (X j))
      hDcard (fun w hw => profile.core_individual_bound v hv hXd hXe hmax j w (hDcore hw)) z hz
  have hsafeQ := profile.core_pair_safe v hv hXd hXe hmax p g hpCore hgCore
  have hsafeC := old_bundle_safe v X hXe profile.c
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    i xi profile.c left middle [profile.c] pa pb (SimpleDirectedPath.single profile.c)
    hpaths _ _ D {p, g} (X profile.c) hDQ hDC hQC hstock hsafeD hsafeQ hsafeC
    (accepts_three_of_old_floor v _ D {p, g} (X profile.c) D hsafeD hsafeQ hsafeC i hprefer.le)
    (accepts_three_of_old_floor v _ D {p, g} (X profile.c) {p, g} hsafeD hsafeQ hsafeC xi hactive.le)
    (accepts_three_of_old_floor v _ D {p, g} (X profile.c) (X profile.c)
      hsafeD hsafeQ hsafeC profile.c le_rfl)
    i (fun _ => hprefer.le) (fun _ => hactive.le) (fun _ => le_rfl)
    (Or.inl ⟨rfl, hprefer⟩)
  · intro z hzL hzC
    have hzc := List.mem_singleton.mp hzC
    exact hcLeft (hzc ▸ hzL)
  · intro z hzM hzC
    have hzc := List.mem_singleton.mp hzC
    exact hcMiddle (hzc ▸ hzM)

end EFXExcessFour

#print axioms EFXExcessFour.regional_residual_pair_bound
