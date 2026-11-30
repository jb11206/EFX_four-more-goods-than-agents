module

public import EFXExcessFour.FourRowMenus
public import EFXExcessFour.TargetNormalization

/-!
# Singleton ancestors in the foreign-favourite constructions

The tests below use every actual old singleton ancestor of the active
endpoint. No minimality or privacy condition is needed for these singleton
transfers. The utility loss is protected by an explicit original-priority
comparison, and the singleton covers the finite core's actual pair tails.
-/

@[expose] public section

namespace EFXExcessFour

set_option maxHeartbeats 800000 in
theorem foreign_favourite_ancestor_singleton_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (Q R : Finset Good)
    (hQK : Q ⊆ profile.core) (hRK : R ⊆ profile.core)
    (hQc : Q.card ≤ 2) (hRc : R.card ≤ 2)
    (hAQ : Disjoint (X profile.a) Q) (hAR : Disjoint (X profile.a) R)
    (hQR : Disjoint Q R)
    (hactive : value v w (X w) < value v w Q)
    (hRfloor : value v profile.b (X profile.b) ≤ value v profile.b R)
    (hbefore : w < profile.c)
    (f : Good) (hfavorite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hancestor : Relation.ReflTransGen (Envy v X) entry w) :
    v profile.c rho < v profile.c f := by
  by_contra hbad
  have hhigh : v profile.c f ≤ v profile.c rho := le_of_not_gt hbad
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hea, _, _⟩ := profile.singleton_owner_distinct entry rho hentry
  obtain ⟨right, path⟩ := exists_simple_directed_path (Envy v X) hancestor
  have haR : profile.a ∉ right := simple_path_avoids_distinct_source path haSource hea
  have hpaths : ∀ i, i ∈ [profile.a] → i ∈ right → False := by
    intro i hi hiR
    exact haR ((List.mem_singleton.mp hi) ▸ hiR)
  have hrhoK := profile.singleton_outside_core hXd entry rho hentry
  have hArho : Disjoint (X profile.a) {rho} :=
    Finset.disjoint_singleton_right.mpr (fun h => hrhoK (profile.pair_a_subset_core h))
  have hQrho : Disjoint Q {rho} :=
    Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hQK h))
  have hRrho : Disjoint R {rho} :=
    Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hRK h))
  let blocks : Fin 4 → Finset Good := ![X profile.a, Q, R, {rho}]
  have hsub : ∀ j, blocks j ⊆ profile.core ∪ {rho} := by
    intro j
    fin_cases j
    · exact profile.pair_a_subset_core.trans Finset.subset_union_left
    · exact hQK.trans Finset.subset_union_left
    · exact hRK.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  have hsafe : ∀ j, DeletionSafe v (fun i => value v i (X i)) (blocks j) := by
    intro j
    fin_cases j
    · exact old_bundle_safe v X hXe profile.a
    · exact profile.core_small_safe v hv hXd hXe hmax Q hQc hQK
    · exact profile.core_small_safe v hv hXd hXe hmax R hRc hRK
    · exact singleton_safe v _ (fun i => value_nonnegative v hnonneg i (X i)) rho
  have hshape : ∀ j, (∃ g, blocks j = {g}) ∨
      (blocks j).card ≤ 2 ∧ blocks j ⊆ profile.core := by
    intro j
    fin_cases j
    · exact Or.inr ⟨by simp [blocks, profile.bundle_a, profile.pair_a_ne],
        profile.pair_a_subset_core⟩
    · exact Or.inr ⟨hQc, hQK⟩
    · exact Or.inr ⟨hRc, hRK⟩
    · exact Or.inl ⟨rho, rfl⟩
  have haccept : ∀ j : Fin 4,
      AcceptsIndexed v (![profile.a, w, profile.b, profile.c] j) (blocks j) blocks := by
    intro j
    fin_cases j
    · exact accepts_indexed_of_old_floor v _ blocks hsafe profile.a (X profile.a) le_rfl
    · exact accepts_indexed_of_old_floor v _ blocks hsafe w Q hactive.le
    · exact accepts_indexed_of_old_floor v _ blocks hsafe profile.b R hRfloor
    · apply accepts_indexed_of_small_tails v hnonneg blocks profile.core hshape
        profile.c {rho}
      intro g hg
      simpa only [value_singleton] using (hfavorite g hg).trans hhigh
  exact two_paths_four_row_priority_contradiction v hnonneg X hXd hmax p profile
    hbSource hcSource entry profile.a w rho hentry [profile.a] right
    (SimpleDirectedPath.single profile.a) path hpaths (X profile.a) Q R {rho}
    hsub (four_blocks_pairwise _ _ _ _ hAQ hAR hArho hQR hQrho hRrho)
    hsafe haccept w (fun _ => le_rfl) (fun _ => hactive.le)
    (fun _ => hRfloor) (fun hreverse => (lt_asymm hbefore hreverse).elim)
    (Or.inr (Or.inl ⟨rfl, hactive⟩))

set_option maxHeartbeats 800000 in
/-- Once a detached old singleton is high enough at the displaced source,
two disjoint physical paths yield the forbidden priority improvement. All
new nonsingleton targets are explicitly contained in the old core. -/
theorem foreign_favourite_separated_suffix_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (entry w t : Fin n) (rho : Good) (hentry : X entry = {rho})
    (left right : List (Fin n))
    (pa : SimpleDirectedPath (Envy v X) profile.a w left)
    (pe : SimpleDirectedPath (Envy v X) entry t right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (Q D R : Finset Good)
    (hQK : Q ⊆ profile.core) (hDK : D ⊆ profile.core) (hRK : R ⊆ profile.core)
    (hQc : Q.card ≤ 2) (hDc : D.card ≤ 2) (hRc : R.card ≤ 2)
    (hQD : Disjoint Q D) (hQR : Disjoint Q R) (hDR : Disjoint D R)
    (hactive : value v w (X w) < value v w Q)
    (hguard : value v t (X t) < value v t D)
    (hRfloor : value v profile.b (X profile.b) ≤ value v profile.b R)
    (hbefore : w < profile.c)
    (hhigh : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c rho) : False := by
  have hnonneg := positive_nonnegative v hv
  have hrhoK := profile.singleton_outside_core hXd entry rho hentry
  have hQrho : Disjoint Q {rho} :=
    Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hQK h))
  have hDrho : Disjoint D {rho} :=
    Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hDK h))
  have hRrho : Disjoint R {rho} :=
    Finset.disjoint_singleton_right.mpr (fun h => hrhoK (hRK h))
  let blocks : Fin 4 → Finset Good := ![Q, D, R, {rho}]
  have hsub : ∀ j, blocks j ⊆ profile.core ∪ {rho} := by
    intro j
    fin_cases j
    · exact hQK.trans Finset.subset_union_left
    · exact hDK.trans Finset.subset_union_left
    · exact hRK.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  have hsafe : ∀ j, DeletionSafe v (fun i => value v i (X i)) (blocks j) := by
    intro j
    fin_cases j
    · exact profile.core_small_safe v hv hXd hXe hmax Q hQc hQK
    · exact profile.core_small_safe v hv hXd hXe hmax D hDc hDK
    · exact profile.core_small_safe v hv hXd hXe hmax R hRc hRK
    · exact singleton_safe v _ (fun i => value_nonnegative v hnonneg i (X i)) rho
  have hshape : ∀ j, (∃ g, blocks j = {g}) ∨
      (blocks j).card ≤ 2 ∧ blocks j ⊆ profile.core := by
    intro j
    fin_cases j
    · exact Or.inr ⟨hQc, hQK⟩
    · exact Or.inr ⟨hDc, hDK⟩
    · exact Or.inr ⟨hRc, hRK⟩
    · exact Or.inl ⟨rho, rfl⟩
  have haccept : ∀ j : Fin 4,
      AcceptsIndexed v (![w, t, profile.b, profile.c] j) (blocks j) blocks := by
    intro j
    fin_cases j
    · exact accepts_indexed_of_old_floor v _ blocks hsafe w Q hactive.le
    · exact accepts_indexed_of_old_floor v _ blocks hsafe t D hguard.le
    · exact accepts_indexed_of_old_floor v _ blocks hsafe profile.b R hRfloor
    · apply accepts_indexed_of_small_tails v hnonneg blocks profile.core hshape
        profile.c {rho}
      simpa only [value_singleton] using hhigh
  exact two_paths_four_row_priority_contradiction v hnonneg X hXd hmax p profile
    hbSource hcSource entry w t rho hentry left right pa pe hpaths Q D R {rho}
    hsub (four_blocks_pairwise _ _ _ _ hQD hQR hQrho hDR hDrho hRrho)
    hsafe haccept w (fun _ => hactive.le) (fun _ => hguard.le)
    (fun _ => hRfloor) (fun hreverse => (lt_asymm hbefore hreverse).elim)
    (Or.inl ⟨rfl, hactive⟩)

set_option maxHeartbeats 1000000 in
/-- A genuine nonsource deletion guard with exclusive origin ancestry
forces a complete EFX allocation. Low private entries use the complete
four-pair assignment; high entries are separated from the active anchor
and yield a forbidden partial improvement. -/
theorem foreign_favourite_guard_forces_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (T Q Rlow Rhigh : Finset Good) (f m : Good)
    (hAsub : X profile.a ⊆ T) (hTcard : T.card = 3)
    (hRlowCard : Rlow.card = 2)
    (hpartition : T ∪ Rlow ∪ {f, m} = profile.core)
    (hTRlow : Disjoint T Rlow) (hTF : Disjoint T {f, m})
    (hRlowF : Disjoint Rlow {f, m})
    (hQK : Q ⊆ profile.core) (hRhighK : Rhigh ⊆ profile.core)
    (hQc : Q.card ≤ 2) (hRhighC : Rhigh.card ≤ 2)
    (hTQ : Disjoint T Q) (hTRhigh : Disjoint T Rhigh) (hQRhigh : Disjoint Q Rhigh)
    (hactive : value v w (X w) < value v w Q)
    (hRlowFloor : value v profile.b (X profile.b) ≤ value v profile.b Rlow)
    (hRhighFloor : value v profile.b (X profile.b) ≤ value v profile.b Rhigh)
    (hbefore : w < profile.c)
    (hfavorite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f)
    (t : Fin n) (ell : Good) (hell : ell ∈ T)
    (hguard : value v t (X t) < value v t (T.erase ell))
    (htIn : ∃ i, Envy v X i t)
    (hnotBt : ¬ Relation.ReflTransGen (Envy v X) profile.b t)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hTK : T ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hRlowK : Rlow ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
  have hFK : ({f, m} : Finset Good) ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_right _ hg
  let D := T.erase ell
  have hDT : D ⊆ T := Finset.erase_subset ell T
  have hDK : D ⊆ profile.core := hDT.trans hTK
  have hDcard : D.card = 2 := by
    dsimp only [D]
    rw [Finset.card_erase_of_mem hell, hTcard]
  have hDshape : ∃ u z, u ∈ profile.core ∧ z ∈ profile.core ∧ D = {u, z} := by
    obtain ⟨u, z, _, hD⟩ := Finset.card_eq_two.mp hDcard
    exact ⟨u, z, hDK (by simp [hD]), hDK (by simp [hD]), hD⟩
  have hRshape : ∃ u z, u ∈ profile.core ∧ z ∈ profile.core ∧ Rlow = {u, z} := by
    obtain ⟨u, z, _, hR⟩ := Finset.card_eq_two.mp hRlowCard
    exact ⟨u, z, hRlowK (by simp [hR]), hRlowK (by simp [hR]), hR⟩
  obtain ⟨entry, rho, hentry, hgainA, hprivate, hreach, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile
      haSource hbSource t htIn hnotBt hnotCt
  obtain ⟨right, path⟩ := exists_simple_directed_path (Envy v X) hreach
  by_cases hlow : v profile.c rho ≤ value v profile.c {f, m}
  · have hrhoK := profile.singleton_outside_core hXd entry rho hentry
    have hellD : ell ∉ D := by simp [D]
    have hrD : Disjoint ({rho, ell} : Finset Good) D := by
      apply Finset.disjoint_left.mpr
      intro g hgPair hgD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgPair
      rcases hgPair with hgr | hge
      · subst g
        exact hrhoK (hDK hgD)
      · subst g
        exact hellD hgD
    have hrR : Disjoint ({rho, ell} : Finset Good) Rlow := by
      apply Finset.disjoint_left.mpr
      intro g hgPair hgR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgPair
      rcases hgPair with hgr | hge
      · subst g
        exact hrhoK (hRlowK hgR)
      · subst g
        exact Finset.disjoint_left.mp hTRlow hell hgR
    have hrF : Disjoint ({rho, ell} : Finset Good) {f, m} := by
      apply Finset.disjoint_left.mpr
      intro g hgPair hgF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgPair
      rcases hgPair with hgr | hge
      · subst g
        exact hrhoK (hFK hgF)
      · subst g
        exact Finset.disjoint_left.mp hTF hell hgF
    have hremove : {rho, ell} ∪ D = T ∪ {rho} := by
      ext g
      by_cases hge : g = ell
      · subst g
        simp [hell]
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          D, Finset.mem_erase]
        tauto
    have hparts : {rho, ell} ∪ D ∪ Rlow ∪ {f, m} = profile.core ∪ {rho} := by
      rw [hremove]
      calc
        (T ∪ {rho}) ∪ Rlow ∪ {f, m} = (T ∪ Rlow ∪ {f, m}) ∪ {rho} := by
          ext g
          simp only [Finset.mem_union]
          tauto
        _ = profile.core ∪ {rho} := by rw [hpartition]
    have hnotCb : ¬ Relation.ReflTransGen (Envy v X) profile.c profile.b := by
      intro hcb
      exact profile.bc.symm (source_reachable_eq profile.b hbSource hcb)
    exact low_private_entry_paths_completion_weak v hv X hXd hXe hmax p profile haSource
      entry t profile.b rho ell f m D Rlow hentry hprivate hgainA hguard hRlowFloor
      hnotBt hnotCt hnotCb right [profile.b] path (SimpleDirectedPath.single profile.b)
      (hTK hell) (hFK (by simp)) (hFK (by simp)) hDshape hRshape hparts
      (four_blocks_pairwise _ _ _ _ hrD hrR hrF (hTRlow.mono_left hDT)
        (hTF.mono_left hDT) hRlowF) hfavorite hlow
  · have hhighF : value v profile.c {f, m} < v profile.c rho := lt_of_not_ge hlow
    have hhigh : v profile.c f < v profile.c rho :=
      (individual_le_pair_left v hnonneg profile.c f m).trans_lt hhighF
    have hnotW : ¬ Relation.ReflTransGen (Envy v X) entry w := by
      intro hew
      have hlowW := foreign_favourite_ancestor_singleton_bound v hv X hXd hXe hmax p profile
        haSource hbSource hcSource w Q Rhigh hQK hRhighK hQc hRhighC
        (hTQ.mono_left hAsub) (hTRhigh.mono_left hAsub) hQRhigh
        hactive hRhighFloor hbefore f hfavorite entry rho hentry hew
      exact (lt_asymm hhigh hlowW)
    obtain ⟨left, anchorPath⟩ := exists_simple_directed_path (Envy v X) hw
    have hpaths : ∀ i, i ∈ left → i ∈ right → False := by
      intro i hiL hiR
      exact simple_paths_disjoint_of_unreachable path anchorPath hnotW i hiR hiL
    exact (foreign_favourite_separated_suffix_contradiction v hv X hXd hXe hmax p profile
      hbSource hcSource entry w t rho hentry left right anchorPath path hpaths Q D Rhigh
      hQK hDK hRhighK hQc hDcard.le hRhighC (hTQ.symm.mono_right hDT) hQRhigh
      (hTRhigh.mono_left hDT) hactive hguard hRhighFloor hbefore
      (fun g hg => (hfavorite g hg).trans hhigh.le)).elim

/-- A complete foreign-favourite menu follows after the regional exchanges
have forced every remaining nonsource guard into the exclusive origin
region. The guard leaf above derives its own actual private entry and paths.
-/
theorem foreign_favourite_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (T Q Rlow Rhigh : Finset Good) (f m : Good)
    (hAsub : X profile.a ⊆ T) (hTcard : T.card = 3)
    (hRlowCard : Rlow.card = 2)
    (hpartition : T ∪ Rlow ∪ {f, m} = profile.core)
    (hTRlow : Disjoint T Rlow) (hTF : Disjoint T {f, m})
    (hRlowF : Disjoint Rlow {f, m})
    (hQK : Q ⊆ profile.core) (hRhighK : Rhigh ⊆ profile.core)
    (hQc : Q.card ≤ 2) (hRhighC : Rhigh.card ≤ 2)
    (hTQ : Disjoint T Q) (hTRhigh : Disjoint T Rhigh) (hQRhigh : Disjoint Q Rhigh)
    (hactive : value v w (X w) < value v w Q)
    (hRlowFloor : value v profile.b (X profile.b) ≤ value v profile.b Rlow)
    (hRhighFloor : value v profile.b (X profile.b) ≤ value v profile.b Rhigh)
    (hbefore : w < profile.c)
    (hfavorite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f)
    (haccA : AcceptsThree v profile.a T T Rlow {f, m})
    (haccB : AcceptsThree v profile.b Rlow T Rlow {f, m})
    (haccC : AcceptsThree v profile.c {f, m} T Rlow {f, m})
    (hguardExclusive : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      ∀ ell ∈ T, value v i (X i) < value v i (T.erase ell) →
      (¬ Relation.ReflTransGen (Envy v X) profile.b i) ∧
      (¬ Relation.ReflTransGen (Envy v X) profile.c i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  have hnoGuard : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      ∀ ell ∈ T, value v i (T.erase ell) ≤ value v i (X i) := by
    intro i hia hib hic ell hell
    apply le_of_not_gt
    intro hguard
    obtain ⟨g, hg⟩ := profile.singletons i hia hib hic
    have hiIn := singleton_has_envier v hv X hXd hXe hmax p profile.free i g hg
    obtain ⟨hnotB, hnotC⟩ := hguardExclusive i hia hib hic ell hell hguard
    exact hnone (foreign_favourite_guard_forces_completion v hv X hXd hXe hmax p profile
      haSource hbSource hcSource w hw T Q Rlow Rhigh f m hAsub hTcard hRlowCard
      hpartition hTRlow hTF hRlowF hQK hRhighK hQc hRhighC hTQ hTRhigh hQRhigh
      hactive hRlowFloor hRhighFloor hbefore hfavorite i ell hell hguard hiIn hnotB hnotC)
  have hRlowK : Rlow ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
  have hFK : ({f, m} : Finset Good) ⊆ profile.core := by
    intro g hg
    rw [← hpartition]
    exact Finset.mem_union_right _ hg
  have hFc : ({f, m} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le f ({m} : Finset Good)
  have hRlowSafe := profile.core_small_safe v hv hXd hXe hmax Rlow hRlowCard.le hRlowK
  have hFSafe := profile.core_small_safe v hv hXd hXe hmax {f, m} hFc hFK
  apply hnone
  apply source_menu_complete_with_nonsource_safety v hnonneg X hXd p profile
    T Rlow {f, m} hTRlow hTF hRlowF hpartition haccA haccB haccC
  intro i hia hib hic S hS ell hell
  rcases hS with hST | hSR | hSF
  · subst S
    exact hnoGuard i hia hib hic ell hell
  · subst S
    exact hRlowSafe i ell hell
  · subst S
    exact hFSafe i ell hell

set_option maxHeartbeats 800000 in
/-- A guard reached from the second source is impossible when the third
source can receive its favourite together with the removed triple good.
The two full old paths are disjoint by the stated nonreturn fact. -/
theorem foreign_guard_region_exclusion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (hnotBw : ¬ Relation.ReflTransGen (Envy v X) profile.b w)
    (Q T : Finset Good) (f : Good)
    (hQK : Q ⊆ profile.core) (hTK : T ⊆ profile.core) (hfK : f ∈ profile.core)
    (hQc : Q.card ≤ 2) (hTc : T.card ≤ 3)
    (hQT : Disjoint Q T) (hfQ : f ∉ Q) (hfT : f ∉ T)
    (hactive : value v w (X w) < value v w Q)
    (hbefore : w < profile.c)
    (hfavorite : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) profile.b t)
    (ell : Good) (hell : ell ∈ T)
    (hguard : value v t (X t) < value v t (T.erase ell)) : False := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hw
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) ht
  have hpaths : ∀ i, i ∈ left → i ∈ middle → False := by
    intro i hiL hiM
    exact simple_paths_disjoint_of_unreachable pb pa hnotBw i hiM hiL
  have hcL := simple_path_avoids_distinct_source pa hcSource profile.ac
  have hcM := simple_path_avoids_distinct_source pb hcSource profile.bc
  let D := T.erase ell
  have hDT : D ⊆ T := Finset.erase_subset ell T
  have hDK : D ⊆ profile.core := hDT.trans hTK
  have hDc : D.card ≤ 2 := by
    have herase := Finset.card_erase_lt_of_mem hell
    change (T.erase ell).card ≤ 2
    omega
  have hFc : ({f, ell} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le f ({ell} : Finset Good)
  have hFK : ({f, ell} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgf | hge
    · subst g
      exact hfK
    · subst g
      exact hTK hell
  have hQF : Disjoint Q {f, ell} := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgF
    rcases hgF with hgf | hge
    · exact hfQ (hgf ▸ hgQ)
    · exact Finset.disjoint_left.mp hQT hgQ (hge.symm ▸ hell)
  have hDF : Disjoint D {f, ell} := by
    apply Finset.disjoint_left.mpr
    intro g hgD hgF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgF
    rcases hgF with hgf | hge
    · exact hfT (hgf ▸ hDT hgD)
    · exact (Finset.mem_erase.mp hgD).1 hge
  have hstock : Q ∪ D ∪ {f, ell} ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hQK hDK) hFK
  have hsafeQ := profile.core_small_safe v hv hXd hXe hmax Q hQc hQK
  have hsafeD := profile.core_small_safe v hv hXd hXe hmax D hDc hDK
  have hsafeF := profile.core_small_safe v hv hXd hXe hmax {f, ell} hFc hFK
  apply three_path_menu_priority_contradiction v hnonneg X hXd hXe hmax p profile
    w t profile.c left middle [profile.c] pa pb (SimpleDirectedPath.single profile.c)
    hpaths _ _ Q D {f, ell} (hQT.mono_right hDT) hQF hDF hstock
    hsafeQ hsafeD hsafeF
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeQ hsafeD hsafeF w hactive.le)
    (accepts_three_of_old_floor v _ _ _ _ _ hsafeQ hsafeD hsafeF t hguard.le)
    (accepts_core_menu_of_favourite v hnonneg X p profile profile.c f
      {f, ell} Q D {f, ell} hfavorite (by simp) hQc hDc hFc hQK hDK hFK)
    w (fun _ => hactive.le) (fun _ => hguard.le)
    (fun hreverse => (lt_asymm hbefore hreverse).elim) (Or.inl ⟨rfl, hactive⟩)
  · intro i hiL hiC
    exact hcL ((List.mem_singleton.mp hiC) ▸ hiL)
  · intro i hiM hiC
    exact hcM ((List.mem_singleton.mp hiC) ▸ hiM)

end EFXExcessFour

#print axioms EFXExcessFour.foreign_favourite_ancestor_singleton_bound
#print axioms EFXExcessFour.foreign_favourite_separated_suffix_contradiction
#print axioms EFXExcessFour.foreign_favourite_guard_forces_completion
#print axioms EFXExcessFour.foreign_favourite_menu_completion
#print axioms EFXExcessFour.foreign_guard_region_exclusion
