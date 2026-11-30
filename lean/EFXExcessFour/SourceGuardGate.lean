module

public import EFXExcessFour.SourceGuardSetup
public import EFXExcessFour.SourceProtectedPath

/-!
# The source-c priority gate

The source-only complete menus force y above x at the origin under the
contrary priority order. An actual active observer of C then yields one
of two physical path exchanges. Source return excludes the third possible
ancestry. Thus b must precede both a and c.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
/-- Once y exceeds x at a, a preferred J at c is incompatible with a or
c preceding b. The required active observer of C is derived from the
old unenvied pair and partial maximality. -/
theorem source_guard_dominant_origin_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (hfavourite : ∀ g ∈ profile.core, v profile.b g ≤ v profile.b profile.y)
    (hguard : value v profile.c (X profile.c) < value v profile.c {profile.x, profile.beta})
    (hxy : v profile.a profile.x < v profile.a profile.y)
    (hpriority : profile.a < profile.b ∨ profile.c < profile.b) : False := by
  classical
  obtain ⟨w, F, hF, hactive⟩ := unenvied_pair_has_active_observer v hv X hXd hXe hmax
    p profile.free profile.c profile.d profile.e profile.pair_c_ne profile.bundle_c hc
  let M : Finset Good := {profile.y, profile.alpha}
  let H : Finset Good := {p, F}
  let J : Finset Good := {profile.x, profile.beta}
  have hnonneg := positive_nonnegative v hv
  have hd := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    not_false_eq_true, and_true, not_or] at hd
  have hyα : profile.y ≠ profile.alpha := by tauto
  have hFcases : F = profile.d ∨ F = profile.e := by
    simpa only [profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hF
  have hFK : F ∈ profile.core := profile.pair_c_subset_core hF
  have hMK : M ⊆ profile.core := by
    intro g hg
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hHK : H ⊆ profile.core := by
    intro g hg
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simp [ThreePairProfile.core]
    · exact hFK
  have hJK : J ⊆ profile.core := by
    intro g hg
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [ThreePairProfile.core]
  have hMH : Disjoint M H := by
    simp only [M, H, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hMJ : Disjoint M J := by
    simp only [M, J, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hHJ : Disjoint H J := by
    simp only [H, J, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hMcore : DeletionSafe v (profile.coreMaximum v) M :=
    profile.pair_safe_at_coreMaximum v hnonneg profile.y profile.alpha
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hHcore : DeletionSafe v (profile.coreMaximum v) H :=
    profile.pair_safe_at_coreMaximum v hnonneg p F (by simp [ThreePairProfile.core]) hFK
  have hJcore : DeletionSafe v (profile.coreMaximum v) J :=
    profile.pair_safe_at_coreMaximum v hnonneg profile.x profile.beta
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hcoreOld := profile.coreMaximum_le_old v hv hXd hXe hmax
  have hMold : DeletionSafe v (fun i => value v i (X i)) M :=
    fun i g hg => (hMcore i g hg).trans (hcoreOld i)
  have hHold : DeletionSafe v (fun i => value v i (X i)) H :=
    fun i g hg => (hHcore i g hg).trans (hcoreOld i)
  have hJold : DeletionSafe v (fun i => value v i (X i)) J :=
    fun i g hg => (hJcore i g hg).trans (hcoreOld i)
  have hgainM : value v profile.a (X profile.a) < value v profile.a M := by
    simpa [M, profile.bundle_a, value, profile.pair_a_ne, hyα] using
      add_lt_add_right hxy (v profile.a profile.alpha)
  have hnotB : ¬ Relation.ReflTransGen (Envy v X) profile.b w := by
    intro hbw
    obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hbw
    have haM := simple_path_avoids_distinct_source pb ha profile.ab.symm
    have hcM := simple_path_avoids_distinct_source pb hc profile.bc
    have habPaths : ∀ i, i ∈ [profile.a] → i ∈ middle → False :=
      fun i hiA hi => haM ((List.mem_singleton.mp hiA) ▸ hi)
    have hacPaths : ∀ i, i ∈ [profile.a] → i ∈ [profile.c] → False := by
      intro i hiA hiC
      exact profile.ac ((List.mem_singleton.mp hiA).symm.trans (List.mem_singleton.mp hiC))
    have hbcPaths : ∀ i, i ∈ middle → i ∈ [profile.c] → False :=
      fun i hi hiC => hcM ((List.mem_singleton.mp hiC) ▸ hi)
    apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
      profile.a w profile.c [profile.a] middle [profile.c] (.single _) pb (.single _)
      habPaths hacPaths hbcPaths M H J hMH hMJ hHJ
      (Finset.union_subset (Finset.union_subset hMK hHK) hJK) hMold hHold hJold
      (accepts_three_of_old_floor v _ M H J M hMold hHold hJold profile.a hgainM.le)
      (accepts_three_of_old_floor v _ M H J H hMold hHold hJold w hactive.le)
      (accepts_three_of_old_floor v _ M H J J hMold hHold hJold profile.c hguard.le)
      profile.c (fun _ => hgainM.le) (fun _ => hactive.le) (fun _ => hguard.le)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hguard⟩))
  have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c w := by
    intro hcw
    exact source_edge_no_loop v hv X hXd hXe hmax p profile.free profile.c
      profile.d profile.e profile.pair_c_ne profile.bundle_c ⟨w, F, hcw, hF, hactive⟩
  have haw : Relation.ReflTransGen (Envy v X) profile.a w := by
    rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile w with h | h | h
    · exact h
    · exact (hnotB h).elim
    · exact (hnotC h).elim
  have hcoverB : profile.coreMaximum v profile.b ≤ value v profile.b M :=
    ((profile.coreMaximum_le_iff v profile.b _).mpr hfavourite).trans
      (individual_le_pair_left v hnonneg profile.b profile.y profile.alpha)
  have haccB := accepts_three_of_old_floor v (profile.coreMaximum v) H M J M
    hHcore hMcore hJcore profile.b hcoverB
  exact source_protected_path_menu_contradiction v hnonneg X hXd hXe hmax p profile hb hc
    w haw H M J hMH.symm hHJ hMJ
    (Finset.union_subset (Finset.union_subset hHK hMK) hJK) hHold hMold hJold
    hactive haccB hguard hpriority

/-- Priority restriction for a source-c initial guard at any specified
active anchor satisfying the stated original-cut hypotheses. -/
theorem source_c_guard_priority
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : SourceGuardConfiguration v X p profile) :
    profile.b < profile.a ∧ profile.b < profile.c := by
  have hnotPriority : ¬ (profile.a < profile.b ∨ profile.c < profile.b) := by
    intro hpriority
    have hTsafe := source_guard_complement_old_safe v hv X hXd hXe hmax hnone
      p profile ha hb hc cfg hpriority
    obtain ⟨hrejectJ, hrejectT⟩ := source_guard_origin_menu_rejections v hv X hXd hXe hmax hnone
      p profile ha hb hc cfg hTsafe
    have hJold := profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    have hQold := profile.core_pair_safe v hv hXd hXe hmax p profile.y
      (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
    have hxβ : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
      (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
    have hbeta : v profile.a profile.beta < v profile.a profile.alpha := by
      by_contra hbad
      have hαβ := le_of_not_gt hbad
      have hnonloss : value v profile.a (X profile.a) ≤ value v profile.a {profile.x, profile.beta} := by
        simpa [profile.bundle_a, value, profile.pair_a_ne, hxβ] using
          add_le_add_left hαβ (v profile.a profile.x)
      exact hrejectJ (accepts_three_of_old_floor v _ {profile.x, profile.beta} {p, profile.y}
        {profile.alpha, profile.d, profile.e} {profile.x, profile.beta} hJold hQold hTsafe
        profile.a hnonloss)
    obtain ⟨_hcoreA, hdominant⟩ := rejected_guard_menu_global_favourite v hv X hXd hXe hmax
      p profile hbeta hrejectJ hrejectT
    have hxy : v profile.a profile.x < v profile.a profile.y :=
      (individual_le_pair_left v (positive_nonnegative v hv) profile.a profile.x profile.beta).trans_lt
        (max_lt_iff.mp hdominant).1
    exact source_guard_dominant_origin_impossible v hv X hXd hXe hmax p profile ha hb hc
      cfg.target_favourite cfg.source_guard_gain hxy hpriority
  have hab := profile.ab
  have hbc := profile.bc
  constructor <;> omega

end EFXExcessFour

#print axioms EFXExcessFour.source_guard_dominant_origin_impossible
#print axioms EFXExcessFour.source_c_guard_priority
