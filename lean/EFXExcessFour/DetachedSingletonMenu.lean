module

public import EFXExcessFour.PrivateAnchorMenus
public import EFXExcessFour.GuardCutBounds

/-!
# A detached old singleton beside the three core blocks

The entry's actual suffix is shifted once. Its released singleton is
assigned to a or c, and the complementary core triple is assigned to the
other source. The exceptional rows use their actual menu comparisons;
only retained observers need the triple's old deletion bounds.
-/

@[expose] public section

namespace EFXExcessFour

theorem fixed_sources_detached_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (right : List (Fin n)) (pe : SimpleDirectedPath (Envy v X) entry j right)
    (A B D C : Finset Good)
    (hpartition : A ∪ B ∪ D ∪ C = profile.core ∪ {rho})
    (hdisjoint : ∀ k l : Fin 4, k ≠ l → Disjoint (![A, B, D, C] k) (![A, B, D, C] l))
    (hsafe : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ j → i ≠ profile.c →
      ∀ k : Fin 4, ∀ g ∈ (![A, B, D, C] k),
        value v i ((![A, B, D, C] k).erase g) ≤ value v i (X i))
    (haccept : ∀ k : Fin 4, AcceptsIndexed v (![profile.a, profile.b, j, profile.c] k)
      (![A, B, D, C] k) ![A, B, D, C]) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨hea, heb, _hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have haR := simple_path_avoids_distinct_source pe ha hea
  have hbR := simple_path_avoids_distinct_source pe hb heb
  apply three_paths_private_four_menu_completion v hv X hXd p profile hc
    profile.a profile.b entry j rho hentry [profile.a] [profile.b] right (.single _) (.single _) pe
    _ (fun i hiA hi => haR ((List.mem_singleton.mp hiA) ▸ hi))
    (fun i hiB hi => hbR ((List.mem_singleton.mp hiB) ▸ hi))
    A B D C hpartition hdisjoint hsafe haccept
  intro i hiA hiB
  exact profile.ab ((List.mem_singleton.mp hiA).symm.trans (List.mem_singleton.mp hiB))

set_option maxHeartbeats 800000 in
/-- A singleton creates no nonempty deletion test. Actual acceptance of
the three core blocks therefore suffices at its exceptional recipients. -/
theorem detached_singleton_complement_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (entry j : Fin n) (rho : Good) (hentry : X entry = {rho})
    (right : List (Fin n)) (pe : SimpleDirectedPath (Envy v X) entry j right)
    (hgainJ : value v j (X j) < value v j {profile.x, profile.beta})
    (hTold : ∀ i, i ≠ profile.c → ∀ g ∈ ({profile.alpha, profile.d, profile.e} : Finset Good),
      value v i (({profile.alpha, profile.d, profile.e} : Finset Good).erase g) ≤ value v i (X i))
    (A C : Finset Good)
    (hshape : (A = {profile.alpha, profile.d, profile.e} ∧ C = {rho}) ∨
      (A = {rho} ∧ C = {profile.alpha, profile.d, profile.e}))
    (haccA : AcceptsThree v profile.a A
      {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta})
    (haccB : AcceptsThree v profile.b {p, profile.y}
      {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta})
    (haccC : AcceptsThree v profile.c C
      {profile.alpha, profile.d, profile.e} {p, profile.y} {profile.x, profile.beta}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  let T : Finset Good := {profile.alpha, profile.d, profile.e}
  let Q : Finset Good := {p, profile.y}
  let J : Finset Good := {profile.x, profile.beta}
  have hnonneg := positive_nonnegative v hv
  have hrho := profile.singleton_outside_core hXd entry rho hentry
  have hpartitionCore : T ∪ Q ∪ J = profile.core := by
    ext g
    simp only [T, Q, J, ThreePairProfile.core, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hTK : T ⊆ profile.core := by
    rw [← hpartitionCore]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hQK : Q ⊆ profile.core := by
    rw [← hpartitionCore]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hJK : J ⊆ profile.core := by
    rw [← hpartitionCore]
    exact Finset.subset_union_right
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hTrho : Disjoint T {rho} := Finset.disjoint_singleton_right.mpr (fun h => hrho (hTK h))
  have hQrho : Disjoint Q {rho} := Finset.disjoint_singleton_right.mpr (fun h => hrho (hQK h))
  have hJrho : Disjoint J {rho} := Finset.disjoint_singleton_right.mpr (fun h => hrho (hJK h))
  have hpartition : A ∪ Q ∪ J ∪ C = profile.core ∪ {rho} := by
    rcases hshape with ⟨hA, hC⟩ | ⟨hA, hC⟩
    · rw [hA, hC, ← hpartitionCore]
    · rw [hA, hC, ← hpartitionCore]
      change ({rho} : Finset Good) ∪ Q ∪ J ∪ T = T ∪ Q ∪ J ∪ {rho}
      ac_rfl
  have hdisjoint : ∀ k l : Fin 4, k ≠ l → Disjoint (![A, Q, J, C] k) (![A, Q, J, C] l) := by
    rcases hshape with ⟨hA, hC⟩ | ⟨hA, hC⟩
    · rw [hA, hC]
      exact four_blocks_pairwise T Q J {rho} hQT.symm hJT.symm hTrho hQJ hQrho hJrho
    · rw [hA, hC]
      exact four_blocks_pairwise {rho} Q J T hQrho.symm hJrho.symm hTrho.symm
        hQJ hQT hJT
  have hblockCases : ∀ k : Fin 4, (![A, Q, J, C] k) = T ∨ (![A, Q, J, C] k) = Q ∨
      (![A, Q, J, C] k) = J ∨ (![A, Q, J, C] k) = {rho} := by
    intro k
    fin_cases k
    · change A = T ∨ A = Q ∨ A = J ∨ A = {rho}
      rcases hshape with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact Or.inl hA
      · exact Or.inr (Or.inr (Or.inr hA))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · change C = T ∨ C = Q ∨ C = J ∨ C = {rho}
      rcases hshape with ⟨_, hC⟩ | ⟨_, hC⟩
      · exact Or.inr (Or.inr (Or.inr hC))
      · exact Or.inl hC
  have haccept : ∀ i D, AcceptsThree v i D T Q J → AcceptsIndexed v i D ![A, Q, J, C] := by
    intro i D hacc k g hg
    rcases hblockCases k with hT | hQ | hJ | hR
    · rw [hT] at hg ⊢
      exact hacc T (Or.inl rfl) g hg
    · rw [hQ] at hg ⊢
      exact hacc Q (Or.inr (Or.inl rfl)) g hg
    · rw [hJ] at hg ⊢
      exact hacc J (Or.inr (Or.inr rfl)) g hg
    · rw [hR] at hg ⊢
      have hgR := Finset.mem_singleton.mp hg
      subst g
      simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hnonneg i D
  have hQold := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hJold := profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have holdMenu : ∀ i, i ≠ profile.c → AcceptsThree v i (X i) T Q J := by
    intro i hic S hS g hg
    rcases hS with rfl | rfl | rfl
    · exact hTold i hic g hg
    · exact hQold i g hg
    · exact hJold i g hg
  obtain ⟨_, _, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have hjc : j ≠ profile.c := by
    intro h
    exact simple_path_avoids_distinct_source pe hc hec (h ▸ pe.finish_mem)
  have haccJ : AcceptsThree v j J T Q J := by
    intro S hS g hg
    exact (holdMenu j hjc S hS g hg).trans hgainJ.le
  apply fixed_sources_detached_menu_completion v hnonneg X hXd p profile ha hb hc
    entry j rho hentry right pe A Q J C hpartition hdisjoint
  · intro i _ _ _ hic
    exact haccept i (X i) (holdMenu i hic)
  · intro k
    fin_cases k
    · exact haccept profile.a A haccA
    · exact haccept profile.b Q haccB
    · exact haccept j J haccJ
    · exact haccept profile.c C haccC

end EFXExcessFour

#print axioms EFXExcessFour.fixed_sources_detached_menu_completion
#print axioms EFXExcessFour.detached_singleton_complement_completion
