module

public import EFXExcessFour.SupportedCuts
public import EFXExcessFour.MultiPathMenus

/-!
# A genuinely preferred source-c pair

The source stays a source: no private old singleton is invented for it.
The original cut is preserved by a zero-length c path. The regional
transition uses a real a-path and a gain at a or c before the only
possibly losing row b.
-/

@[expose] public section

namespace EFXExcessFour

theorem source_supported_pair_cut_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hPcard : P.card = 2) (hHcard : H.card = 2)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hpreferred : value v profile.c (X profile.c) < value v profile.c P)
    (i : Fin n) (hi : OriginalCutMember v X p profile q vertices i) :
    value v i H < priorityThreshold v X (profile.coreMaximum v) q i := by
  have hM := original_cut_matching v hv X hXd hXe hmax p profile hb hc q vertices path hactive
  have hcOutside : ¬ OriginalCutMember v X p profile q vertices profile.c := by
    intro hcin
    have hrow := alternating_cut_mem_rows v _ _ _ _ hM.matching hcin
    exact ((mem_originalCutRows q profile.c profile.c).mp hrow).2 rfl
  have hcPath := simple_path_avoids_distinct_source path hc profile.ac
  exact outside_supported_pair_cut_bound v hv X hXd hXe hmax p profile ha hb hc
    q profile.c vertices [profile.c] path (.single _)
    (fun k hk hkC => hcPath ((List.mem_singleton.mp hkC) ▸ hk)) hactive hcOutside
    P H hPcore hHcore hPcard hHcard hQP hQH hPH hpreferred i hi

/-- The complete cut/regional transition for an actually preferred pair
at c. The source priority comparison is precisely what protects a
possible loss at b in the regional partial allocation. -/
theorem source_supported_pair_transition
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (q : Fin n) (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.a q vertices)
    (hactive : value v q (X q) < value v q {p, profile.y})
    (hnotbq : ¬ Relation.ReflTransGen (Envy v X) profile.b q)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hpriority : profile.a < profile.b ∨ profile.c < profile.b)
    (P H : Finset Good) (hPcore : P ⊆ profile.core) (hHcore : H ⊆ profile.core)
    (hPcard : P.card = 2) (hHcard : H.card = 2)
    (hQP : Disjoint ({p, profile.y} : Finset Good) P)
    (hQH : Disjoint ({p, profile.y} : Finset Good) H) (hPH : Disjoint P H)
    (hpreferred : value v profile.c (X profile.c) < value v profile.c P) :
    (∀ i, OriginalCutMember v X p profile q vertices i →
      value v i H < priorityThreshold v X (profile.coreMaximum v) q i) ∧
    (∀ k, Relation.ReflTransGen (Envy v X) profile.a k ∨
      Relation.ReflTransGen (Envy v X) profile.b k → value v k H ≤ value v k (X k)) := by
  classical
  have hcut := source_supported_pair_cut_bound v hv X hXd hXe hmax p profile ha hb hc
    q vertices path hactive P H hPcore hHcore hPcard hHcard hQP hQH hPH hpreferred
  refine ⟨hcut, ?_⟩
  intro k hk
  rcases hk with hak | hbk
  · by_contra hbad
    have hgainH : value v k (X k) < value v k H := lt_of_not_ge hbad
    have hnonneg := positive_nonnegative v hv
    have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
    let Q : Finset Good := {p, profile.y}
    have hQcore : Q ⊆ profile.core := by
      intro g hg
      simp only [Q, ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
      tauto
    have hQsafe : DeletionSafe v (profile.coreMaximum v) Q :=
      profile.pair_safe_at_coreMaximum v hnonneg p profile.y
        (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    have hPsafe := profile.two_good_subset_safe_coreMaximum v hnonneg P hPcore hPcard
    have hHsafe := profile.two_good_subset_safe_coreMaximum v hnonneg H hHcore hHcard
    have hQold : DeletionSafe v (fun i => value v i (X i)) Q :=
      fun i g hg => (hQsafe i g hg).trans (hcoreOld i)
    have hPold : DeletionSafe v (fun i => value v i (X i)) P :=
      fun i g hg => (hPsafe i g hg).trans (hcoreOld i)
    have hHold : DeletionSafe v (fun i => value v i (X i)) H :=
      fun i g hg => (hHsafe i g hg).trans (hcoreOld i)
    have hyQ : v profile.b profile.y ≤ value v profile.b Q := by
      change v profile.b profile.y ≤ value v profile.b {p, profile.y}
      rw [Finset.pair_comm p profile.y]
      exact individual_le_pair_left v hnonneg profile.b profile.y p
    have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b Q :=
      ((profile.coreMaximum_le_iff v profile.b _).mpr hfavourite).trans hyQ
    have haccB : AcceptsThree v profile.b Q H Q P := by
      intro S hS g hg
      rcases hS with rfl | rfl | rfl
      · exact (hHsafe profile.b g hg).trans hcoverB
      · exact (hQsafe profile.b g hg).trans hcoverB
      · exact (hPsafe profile.b g hg).trans hcoverB
    have hsubset : H ∪ Q ∪ P ⊆ profile.core :=
      Finset.union_subset (Finset.union_subset hHcore hQcore) hPcore
    obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hak
    have hbL := simple_path_avoids_distinct_source pa hb profile.ab
    have hcL := simple_path_avoids_distinct_source pa hc profile.ac
    have habPaths : ∀ i, i ∈ left → i ∈ [profile.b] → False :=
      fun i hi hiB => hbL ((List.mem_singleton.mp hiB) ▸ hi)
    have hacPaths : ∀ i, i ∈ left → i ∈ [profile.c] → False :=
      fun i hi hiC => hcL ((List.mem_singleton.mp hiC) ▸ hi)
    have hbcPaths : ∀ i, i ∈ [profile.b] → i ∈ [profile.c] → False := by
      intro i hiB hiC
      exact profile.bc ((List.mem_singleton.mp hiB).symm.trans (List.mem_singleton.mp hiC))
    have haccH := accepts_three_of_old_floor v _ H Q P H hHold hQold hPold k hgainH.le
    have haccP := accepts_three_of_old_floor v _ H Q P P hHold hQold hPold profile.c hpreferred.le
    rcases hpriority with hab | hcb
    · apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
        k profile.b profile.c left [profile.b] [profile.c] pa (.single _) (.single _)
        habPaths hacPaths hbcPaths H Q P hQH.symm hPH.symm hQP hsubset hHold hQold hPold
        haccH haccB haccP profile.a (fun _ => hgainH.le)
        (fun h => ((not_lt_of_ge hab.le) h).elim) (fun _ => hpreferred.le)
      by_cases hakEq : profile.a = k
      · exact Or.inl ⟨hakEq, hgainH⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pa.start_mem, hakEq⟩)))
    · apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
        k profile.b profile.c left [profile.b] [profile.c] pa (.single _) (.single _)
        habPaths hacPaths hbcPaths H Q P hQH.symm hPH.symm hQP hsubset hHold hQold hPold
        haccH haccB haccP profile.c (fun _ => hgainH.le)
        (fun h => ((not_lt_of_ge hcb.le) h).elim) (fun _ => hpreferred.le)
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hpreferred⟩))
  · have hkU := target_region_subset_original_cut v hv X hXd hXe hmax p profile ha hb hc
      q vertices path hactive hnotbq hbk
    exact (hcut k hkU).le.trans (priorityThreshold_le_old v X (profile.coreMaximum v) q
      (profile.coreMaximum_le_old v hv hXd hXe hmax) k)

end EFXExcessFour

#print axioms EFXExcessFour.source_supported_pair_cut_bound
#print axioms EFXExcessFour.source_supported_pair_transition
