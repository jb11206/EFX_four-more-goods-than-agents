module

public import EFXExcessFour.NoSecondBase

/-! Normalizing every actual private third-source entry in the no-second case. -/

@[expose] public section

namespace EFXExcessFour

private theorem disjoint_members_ne {Good : Type*} [DecidableEq Good]
    {A B : Finset Good} (h : Disjoint A B) {a b : Good} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
  intro hab
  exact Finset.disjoint_left.mp h ha (Eq.mp (congrArg (fun g : Good => g ∈ B) hab.symm) hb)

private theorem no_second_disjoint_physical_pairs {Good : Type*} [DecidableEq Good]
    (a b c d : Good) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset Good) {c, d} := by
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨hac, had⟩, ⟨hbc, hbd⟩⟩

theorem split_pair_from_three_goods {Good : Type*} [DecidableEq Good]
    (T H : Finset Good) (hTc : T.card = 3) (hHc : H.card = 2) (hH : H ⊆ T) :
    ∃ f t r : Good, f ≠ t ∧ f ≠ r ∧ t ≠ r ∧ H = {f, t} ∧ T = {f, t, r} := by
  classical
  obtain ⟨f, t, hft, hpair⟩ := Finset.card_eq_two.mp hHc
  have hdiff : (T \ H).card = 1 := by
    rw [Finset.card_sdiff_of_subset hH, hTc, hHc]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hdiff
  have hrDiff : r ∈ T \ H := by simp [hr]
  have hrNot : r ∉ H := (Finset.mem_sdiff.mp hrDiff).2
  have hfr : f ≠ r := by
    intro h
    apply hrNot
    rw [hpair, ← h]
    simp
  have htr : t ≠ r := by
    intro h
    apply hrNot
    rw [hpair, ← h]
    simp
  have hsplit : H ∪ {r} = T := by
    rw [← hr]
    exact Finset.union_sdiff_of_subset hH
  refine ⟨f, t, r, hft, hfr, htr, hpair, ?_⟩
  rw [← hsplit, hpair]
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem no_second_low_pair_partition {Good : Type*} [DecidableEq Good]
    (a b c d e f g h : Good) :
    ({a, b} : Finset Good) ∪ {c, d} ∪ {e, f} ∪ {g, h} =
      {c, d} ∪ {e, f} ∪ {a, b, h} ∪ {g} := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem no_second_high_pair_partition {Good : Type*} [DecidableEq Good]
    (a b c d e f g h : Good) :
    ({c, a} : Finset Good) ∪ {d, b} ∪ {e, f} ∪ {g, h} =
      {c, d} ∪ {e, f} ∪ {a, b, h} ∪ {g} := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem no_second_private_pair_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (rho f t r : Good) (hrho : rho ∉ profile.core)
    (hft : f ≠ t) (hfr : f ≠ r) (htr : t ≠ r)
    (hT : profile.guardComplement = {f, t, r}) :
    ({f, t} ∪ {p, profile.y} ∪ {profile.x, profile.beta} ∪ {rho, r} = profile.core ∪ {rho}) ∧
    (∀ k l : Fin 4, k ≠ l →
      Disjoint (![({f, t} : Finset Good), {p, profile.y}, {profile.x, profile.beta}, {rho, r}] k)
        (![({f, t} : Finset Good), {p, profile.y}, {profile.x, profile.beta}, {rho, r}] l)) ∧
    ({p, f} ∪ {profile.y, t} ∪ {profile.x, profile.beta} ∪ {rho, r} = profile.core ∪ {rho}) ∧
    (∀ k l : Fin 4, k ≠ l →
      Disjoint (![({p, f} : Finset Good), {profile.y, t}, {profile.x, profile.beta}, {rho, r}] k)
        (![({p, f} : Finset Good), {profile.y, t}, {profile.x, profile.beta}, {rho, r}] l)) := by
  have hfT : f ∈ profile.guardComplement := by rw [hT]; simp
  have htT : t ∈ profile.guardComplement := by rw [hT]; simp
  have hrT : r ∈ profile.guardComplement := by rw [hT]; simp
  have hTK := profile.guard_complement_geometry.2.2.1
  have hfK := hTK hfT
  have htK := hTK htT
  have hrK := hTK hrT
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hyK : profile.y ∈ profile.core := by simp [ThreePairProfile.core]
  have hJcore : ({profile.x, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [ThreePairProfile.core, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    tauto
  have hρne : ∀ g ∈ profile.core, g ≠ rho := by
    intro g hg h
    subst g
    exact hrho hg
  obtain ⟨hQJ, hQT, hJT⟩ := profile.anchor_guard_complement_disjoint
  have hpf := disjoint_members_ne hQT (by simp : p ∈ ({p, profile.y} : Finset Good)) hfT
  have hpt := disjoint_members_ne hQT (by simp : p ∈ ({p, profile.y} : Finset Good)) htT
  have hpr := disjoint_members_ne hQT (by simp : p ∈ ({p, profile.y} : Finset Good)) hrT
  have hyf := disjoint_members_ne hQT (by simp : profile.y ∈ ({p, profile.y} : Finset Good)) hfT
  have hyt := disjoint_members_ne hQT (by simp : profile.y ∈ ({p, profile.y} : Finset Good)) htT
  have hyr := disjoint_members_ne hQT (by simp : profile.y ∈ ({p, profile.y} : Finset Good)) hrT
  have hpy : p ≠ profile.y := profile.pool_ne_allocatedCore profile.y (by simp [ThreePairProfile.allocatedCore])
  have hpJ : p ∉ ({profile.x, profile.beta} : Finset Good) := fun h =>
    Finset.disjoint_left.mp hQJ (by simp) h
  have hyJ : profile.y ∉ ({profile.x, profile.beta} : Finset Good) := fun h =>
    Finset.disjoint_left.mp hQJ (by simp) h
  have hfJ : f ∉ ({profile.x, profile.beta} : Finset Good) := fun h => Finset.disjoint_left.mp hJT h hfT
  have htJ : t ∉ ({profile.x, profile.beta} : Finset Good) := fun h => Finset.disjoint_left.mp hJT h htT
  have hrJ : r ∉ ({profile.x, profile.beta} : Finset Good) := fun h => Finset.disjoint_left.mp hJT h hrT
  have hρJ : rho ∉ ({profile.x, profile.beta} : Finset Good) := fun h => hrho (hJcore h)
  have hJρr : Disjoint ({profile.x, profile.beta} : Finset Good) {rho, r} := by
    simpa only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] using And.intro hρJ hrJ
  have hK : profile.core = {p, profile.y} ∪ {profile.x, profile.beta} ∪ {f, t, r} := by
    rw [← hT]
    exact profile.guard_complement_geometry.2.2.2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK]
    exact no_second_low_pair_partition f t p profile.y profile.x profile.beta rho r
  · apply four_blocks_pairwise
    · exact no_second_disjoint_physical_pairs f t p profile.y hpf.symm hyf.symm hpt.symm hyt.symm
    · simpa only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using And.intro hfJ htJ
    · exact no_second_disjoint_physical_pairs f t rho r (hρne f hfK) hfr (hρne t htK) htr
    · exact hQJ
    · exact no_second_disjoint_physical_pairs p profile.y rho r (hρne p hpK) hpr (hρne profile.y hyK) hyr
    · exact hJρr
  · rw [hK]
    exact no_second_high_pair_partition f t p profile.y profile.x profile.beta rho r
  · apply four_blocks_pairwise
    · exact no_second_disjoint_physical_pairs p f profile.y t hpy hpt hyf.symm hft
    · simpa only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using And.intro hpJ hfJ
    · exact no_second_disjoint_physical_pairs p f rho r (hρne p hpK) hpr (hρne f hfK) hfr
    · simpa only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] using And.intro hyJ htJ
    · exact no_second_disjoint_physical_pairs profile.y t rho r (hρne profile.y hyK) hyr (hρne t htK) htr
    · exact hJρr

theorem core_and_entry_covered_of_allocated_favourite
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (i : Fin n) (rho : Good) (bound : ℝ)
    (hfavorite : ∀ g ∈ profile.allocatedCore, v i g ≤ v i profile.y)
    (hy : v i profile.y ≤ bound) (hp : v i p ≤ bound) (hrho : v i rho ≤ bound) :
    ∀ g ∈ profile.core ∪ {rho}, v i g ≤ bound := by
  intro g hg
  rcases Finset.mem_union.mp hg with hgK | hgR
  · have hcases : g = p ∨ g ∈ profile.allocatedCore := by
      simpa only [ThreePairProfile.core, ThreePairProfile.allocatedCore,
        Finset.mem_insert, Finset.mem_singleton] using hgK
    rcases hcases with hgp | hgA
    · subst g
      exact hp
    · exact (hfavorite g hgA).trans hy
  · have heq := Finset.mem_singleton.mp hgR
    subst g
    exact hrho

set_option maxHeartbeats 800000 in
theorem no_second_private_entry_at_anchor
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (cfg : NoSecondConfiguration v X p profile)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (he : Relation.ReflTransGen (Envy v X) entry cfg.j)
    (hprivate : ∀ i, i ≠ profile.c → v i rho ≤ value v i (X i))
    (hgainC : value v profile.c (X profile.c) < v profile.c rho)
    (H : Finset Good) (hH : H ⊆ profile.guardComplement) (hHc : H.card = 2) :
    value v cfg.q H ≤ value v cfg.q {rho, profile.y} := by
  classical
  by_contra hbad
  have hnonneg := positive_nonnegative v hv
  have hrhoK := profile.singleton_outside_core hXd entry rho hentry
  have hyK : profile.y ∈ profile.core := by simp [ThreePairProfile.core]
  have hρy : rho ≠ profile.y := by
    intro h
    exact hrhoK (Eq.mp (congrArg (fun g : Good => g ∈ profile.core) h.symm) hyK)
  have hsum : value v cfg.q {rho, profile.y} = v cfg.q rho + v cfg.q profile.y := by
    simp [value, hρy]
  have hlarge : v cfg.q rho + v cfg.q profile.y < value v cfg.q H := by
    simpa only [hsum] using lt_of_not_ge hbad
  have hj := no_second_guard_reach_c v hv X hXd hXe hmax p profile cfg
  have hfavoriteQ : ∀ g ∈ profile.allocatedCore, v cfg.q g ≤ v cfg.q profile.y := by
    have hstrict := (single_active_target_value_consequences v hv X hXd hXe hmax p profile
      hb hc cfg.q cfg.anchor_path.reachable cfg.anchor_gain cfg.anchor_before_b
      cfg.target_favourite cfg.j hj cfg.guard_gain).1
    intro g hg
    by_cases hgy : g = profile.y
    · subst g
      exact le_rfl
    · exact (hstrict g hg hgy).le
  have hcutB := no_second_private_entry_cut_bound v hv X hXd hXe hmax p profile ha hb hc
    cfg entry rho hentry he profile.b Relation.ReflTransGen.refl
  have hθB : priorityThreshold v X (profile.coreMaximum v) cfg.q profile.b =
      profile.coreMaximum v profile.b := by
    simp [priorityThreshold, not_lt_of_ge cfg.anchor_before_b.le]
  rw [hθB] at hcutB
  have hρB : v profile.b rho < v profile.b profile.y := hcutB.trans_le
    ((profile.coreMaximum_le_iff v profile.b _).mpr cfg.target_favourite)
  have hjc : cfg.j ≠ profile.c := by
    intro h
    obtain ⟨k, hk⟩ := cfg.guard_nonsource
    exact hc k (by simpa only [h] using hk)
  obtain ⟨f, t, r, hft, hfr, htr, hHpair, hT⟩ := split_pair_from_three_goods
    profile.guardComplement H profile.guard_complement_geometry.1 hHc hH
  obtain ⟨hpartLow, hdisjointLow, hpartHigh, hdisjointHigh⟩ :=
    no_second_private_pair_geometry profile rho f t r hrhoK hft hfr htr hT
  have hcoverJ : ∀ g ∈ profile.core ∪ {rho}, v cfg.j g ≤ value v cfg.j {profile.x, profile.beta} := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgK | hgR
    · exact (profile.core_individual_bound v hv hXd hXe hmax cfg.j g hgK).trans cfg.guard_gain.le
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact (hprivate cfg.j hjc).trans cfg.guard_gain.le
  have hcoverC : ∀ g ∈ profile.core ∪ {rho}, v profile.c g ≤ value v profile.c {rho, r} := by
    intro g hg
    have hρpair := individual_le_pair_left v hnonneg profile.c rho r
    rcases Finset.mem_union.mp hg with hgK | hgR
    · exact (profile.core_individual_bound v hv hXd hXe hmax profile.c g hgK).trans
        (hgainC.le.trans hρpair)
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact hρpair
  have hcoverB (s : Good) : ∀ g ∈ profile.core ∪ {rho},
      v profile.b g ≤ value v profile.b {profile.y, s} := by
    intro g hg
    have hyPair := individual_le_pair_left v hnonneg profile.b profile.y s
    rcases Finset.mem_union.mp hg with hgK | hgR
    · exact (cfg.target_favourite g hgK).trans hyPair
    · have heq := Finset.mem_singleton.mp hgR
      subst g
      exact hρB.le.trans hyPair
  have hpaircard (a b : Good) : ({a, b} : Finset Good).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le a ({b} : Finset Good)
  have hyH : v cfg.q profile.y ≤ value v cfg.q H := by linarith [hv cfg.q rho]
  have hρH : v cfg.q rho ≤ value v cfg.q H := by linarith [hv cfg.q profile.y]
  by_cases hpLow : v cfg.q p ≤ value v cfg.q H
  · have hqCover := core_and_entry_covered_of_allocated_favourite v X p profile cfg.q rho
      (value v cfg.q H) hfavoriteQ hyH hpLow hρH
    apply hnone
    apply private_four_small_menu_completion v hv X hXd hXe hmax p profile hc
      cfg.q profile.b entry cfg.j rho hentry cfg.anchor_path.reachable Relation.ReflTransGen.refl
      he cfg.anchor_not_b cfg.guard_not_a cfg.guard_not_b hprivate
      {f, t} {p, profile.y} {profile.x, profile.beta} {rho, r} hpartLow hdisjointLow
    · intro k
      fin_cases k
      · exact hpaircard f t
      · exact hpaircard p profile.y
      · exact hpaircard profile.x profile.beta
      · exact hpaircard rho r
    · intro k g hg
      fin_cases k
      · change v cfg.q g ≤ value v cfg.q {f, t}
        simpa only [hHpair] using hqCover g hg
      · change v profile.b g ≤ value v profile.b {p, profile.y}
        simpa only [Finset.pair_comm] using hcoverB p g hg
      · exact hcoverJ g hg
      · exact hcoverC g hg
  · have hHp : value v cfg.q H < v cfg.q p := lt_of_not_ge hpLow
    have hqCover := core_and_entry_covered_of_allocated_favourite v X p profile cfg.q rho
      (v cfg.q p) hfavoriteQ (hyH.trans hHp.le) le_rfl (hρH.trans hHp.le)
    apply hnone
    apply private_four_small_menu_completion v hv X hXd hXe hmax p profile hc
      cfg.q profile.b entry cfg.j rho hentry cfg.anchor_path.reachable Relation.ReflTransGen.refl
      he cfg.anchor_not_b cfg.guard_not_a cfg.guard_not_b hprivate
      {p, f} {profile.y, t} {profile.x, profile.beta} {rho, r} hpartHigh hdisjointHigh
    · intro k
      fin_cases k
      · exact hpaircard p f
      · exact hpaircard profile.y t
      · exact hpaircard profile.x profile.beta
      · exact hpaircard rho r
    · intro k g hg
      fin_cases k
      · exact (hqCover g hg).trans (individual_le_pair_left v hnonneg cfg.q p f)
      · exact hcoverB t g hg
      · exact hcoverJ g hg
      · exact hcoverC g hg

end EFXExcessFour

#print axioms EFXExcessFour.no_second_private_entry_at_anchor
