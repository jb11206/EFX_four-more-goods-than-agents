module

public import EFXExcessFour.DeadMenu
public import EFXExcessFour.PrivateTransfers

/-!
# The spoke cases of the asymmetric menu

Every preferred spoke is localized by actual regional exchanges and the
physical private-entry completion. Later assignments keep the complete
menu and singleton transfers explicit.
-/

@[expose] public section

namespace EFXExcessFour

private theorem disjoint_physical_pairs {Good : Type*} [DecidableEq Good]
    (a b c d : Good) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset Good) {c, d} := by
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨⟨hac, had⟩, ⟨hbc, hbd⟩⟩

/-- Every observer preferring either e-spoke has exclusive b ancestry.
The c-region is excluded by the three-path partial exchange; the a-region
is excluded by the complete private-entry pair construction. -/
theorem asymmetric_spoke_exclusive_b
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hdom : ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d)
    (i : Fin n) (z : Good) (hz : z ∈ X profile.b)
    (hgain : value v i (X i) < value v i {profile.e, z}) :
    Relation.ReflTransGen (Envy v X) profile.b i ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.a i ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
  have hnotC : ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
    intro hi
    exact (not_le_of_gt hgain) (asymmetric_third_region_spoke_bound v hv X hXd hXe hmax
      p profile config (hdom profile.a (Or.inr (Or.inl rfl))).2.1 i hi z hz)
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have hez : profile.e ≠ z := by
    intro hez
    exact Finset.disjoint_left.mp (hXd profile.bc) (hez.symm ▸ hz) heC
  have hDcard : ({profile.e, z} : Finset Good).card = 2 := by simp [hez]
  have hDcore : ({profile.e, z} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hge | hgz
    · subst g
      exact profile.pair_c_subset_core heC
    · subst g
      exact profile.pair_b_subset_core hz
  have hQD : Disjoint ({p, profile.x} : Finset Good) {profile.e, z} := by
    apply Finset.disjoint_left.mpr
    intro g hgQ hgD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgQ hgD
    rcases hgQ with hgp | hgx
    · subst g
      rcases hgD with hpe | hpz
      · exact profile.free profile.c
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.c) hpe.symm) heC)
      · exact profile.free profile.b
          (Eq.mp (congrArg (fun g : Good => g ∈ X profile.b) hpz.symm) hz)
    · subst g
      rcases hgD with hxe | hxz
      · exact Finset.disjoint_left.mp (hXd profile.ac) hxA (hxe.symm ▸ heC)
      · exact Finset.disjoint_left.mp (hXd profile.ab) hxA (hxz.symm ▸ hz)
  have hdD : profile.d ∉ ({profile.e, z} : Finset Good) := by
    intro hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hde | hdz
    · exact profile.pair_c_ne hde
    · exact Finset.disjoint_left.mp (hXd profile.bc) (hdz.symm ▸ hz) hdC
  have hnotA : ¬ Relation.ReflTransGen (Envy v X) profile.a i := by
    intro hi
    exact hnone (asymmetric_preferred_pair_completion v hv X hXd hXe hmax p profile config
      hdom i hi hnotC {profile.e, z} hDcore hDcard hQD hdD hgain)
  refine ⟨?_, hnotA, hnotC⟩
  rcases ThreePairProfile.region_cover v hv X hXd hXe hmax p profile i with ha | hb | hc
  · exact False.elim (hnotA ha)
  · exact hb
  · exact False.elim (hnotC hc)

/-- A third-region observer of the x-beta cross excludes every preferred
y-spoke. The two exclusive paths and the improving direct a-row give a
physical six-good partial Pareto improvement. -/
theorem asymmetric_third_cross_y_spoke_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hdom : ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (hcross : value v i (X i) < value v i {profile.x, profile.beta}) :
    ∀ s, value v s {profile.e, profile.y} ≤ value v s (X s) := by
  intro s
  by_contra hbad
  have hgain := lt_of_not_ge hbad
  have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  have hxA : profile.x ∈ X profile.a := by simp [profile.bundle_a]
  have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  have heC : profile.e ∈ X profile.c := by simp [profile.bundle_c]
  have hex := asymmetric_spoke_exclusive_b v hv X hXd hXe hmax p profile config hnone hdom
    s profile.y hyB hgain
  have hea := goods_ne_of_distinct_bundles X hXd profile.ac.symm heC haA
  have hyd := goods_ne_of_distinct_bundles X hXd profile.bc hyB hdC
  have hya := goods_ne_of_distinct_bundles X hXd profile.ab.symm hyB haA
  have hexg := goods_ne_of_distinct_bundles X hXd profile.ac.symm heC hxA
  have heb := goods_ne_of_distinct_bundles X hXd profile.bc.symm heC hbB
  have hyx := goods_ne_of_distinct_bundles X hXd profile.ab.symm hyB hxA
  have hdx := goods_ne_of_distinct_bundles X hXd profile.ac.symm hdC hxA
  have hdb := goods_ne_of_distinct_bundles X hXd profile.bc.symm hdC hbB
  have habg := goods_ne_of_distinct_bundles X hXd profile.ab haA hbB
  have hAB := disjoint_physical_pairs profile.e profile.y profile.d profile.alpha
    profile.pair_c_ne.symm hea hyd hya
  have hAC := disjoint_physical_pairs profile.e profile.y profile.x profile.beta
    hexg heb hyx profile.pair_b_ne
  have hBC := disjoint_physical_pairs profile.d profile.alpha profile.x profile.beta
    hdx hdb profile.pair_a_ne.symm habg
  have hyK := profile.pair_b_subset_core hyB
  have hbK := profile.pair_b_subset_core hbB
  have hxK := profile.pair_a_subset_core hxA
  have haK := profile.pair_a_subset_core haA
  have hdK := profile.pair_c_subset_core hdC
  have heK := profile.pair_c_subset_core heC
  have hsubset : ({profile.e, profile.y} : Finset Good) ∪ {profile.d, profile.alpha} ∪
      {profile.x, profile.beta} ⊆ profile.swapAB.core := by
    rw [profile.core_swapAB_eq]
    simp only [Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨⟨⟨heK, hyK⟩, ⟨hdK, haK⟩⟩, ⟨hxK, hbK⟩⟩
  have hgainA := asymmetric_dominant_a_gain v hv X hXd p profile profile.d profile.e
    profile.bundle_c (hdom profile.a (Or.inr (Or.inl rfl))).2.1
  exact two_paths_and_direct_source_improvement v (positive_nonnegative v hv) X hXd hXe hmax
    p profile.swapAB config.source_a s i hex.1 hi hex.2.2
    {profile.e, profile.y} {profile.d, profile.alpha} {profile.x, profile.beta}
    hAB hAC hBC hsubset
    (profile.core_pair_safe v hv hXd hXe hmax profile.e profile.y heK hyK)
    (profile.core_pair_safe v hv hXd hXe hmax profile.d profile.alpha hdK haK)
    (profile.core_pair_safe v hv hXd hXe hmax profile.x profile.beta hxK hbK)
    hgain hgainA.le hcross.le

/-- Every nonsource beta-spoke preference would release a high private
entry. It cannot meet the low entry path to xi; the two-entry transfer then
gives a complete EFX allocation. -/
theorem asymmetric_non_b_beta_spoke_exclusion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hdom : ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d)
    (z : Fin n) (hzb : z ≠ profile.b)
    (hgainZ : value v z (X z) < value v z {profile.e, profile.beta}) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  let q := profile.swapAB
  have hbB : profile.beta ∈ X profile.b := by simp [profile.bundle_b]
  obtain ⟨hBz, hnotAz, hnotCz⟩ := asymmetric_spoke_exclusive_b v hv X hXd hXe hmax p profile
    config hnone hdom z profile.beta hbB hgainZ
  have hzNonsource : ∃ i, Envy v X i z := by
    by_contra hzSource
    have hsource : ∀ i, ¬ Envy v X i z := fun i hi => hzSource ⟨i, hi⟩
    exact hzb (source_reachable_eq z hsource hBz).symm
  obtain ⟨entryS, sigma, hS, hgainS, hprivateS, hSz, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p q config.source_b config.source_a
      z hzNonsource hnotAz hnotCz
  have hdomZeta := hdom config.zeta (Or.inl rfl)
  have hdomA := hdom profile.a (Or.inr (Or.inl rfl))
  have hdomC := hdom profile.c (Or.inr (Or.inr rfl))
  have hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d := by
    obtain ⟨_, _, _, hpart⟩ := asymmetric_menu_inventory X hXd p profile
    exact dominant_menu_item_bounds_inventory v hnonneg profile.c
      (insert profile.alpha (X profile.b)) {p, profile.x} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using hpart) hdomC.1.le hdomC.2.1.le hdomC.2.2.le
  have hcoreQ : ∀ g ∈ q.core, v profile.c g ≤ v profile.c profile.d := by
    intro g hg
    exact hcoreC g (by simpa only [q, profile.core_swapAB_eq] using hg)
  obtain ⟨hspokeCard, hspokeCore, _, hdSpoke⟩ :=
    fork_a_spoke_geometry X hXd p q profile.beta hbB
  have hPcore : ({p, profile.y} : Finset Good) ⊆ q.core := by
    rw [show q.core = profile.core from profile.core_swapAB_eq]
    simp [ThreePairProfile.core]
  have hdP : profile.d ∉ ({p, profile.y} : Finset Good) := by
    intro hd
    exact Finset.disjoint_left.mp (profile.fork_disjoint hXd).2.2 hd
      (by simp [profile.bundle_c])
  have hSpokeP : Disjoint ({profile.e, profile.beta} : Finset Good) {p, profile.y} :=
    q.q_disjoint_alpha_spoke.symm
  have hSigmaHigh := private_entry_high_of_opposing_pairs v hv X hXd hXe hmax p q
    config.source_b hnone entryS z config.zeta sigma hS hprivateS hgainS hSz
    config.reach_a_zeta hnotAz hnotCz config.not_c_zeta {profile.e, profile.beta} {p, profile.y}
    hspokeCard profile.fork_pair_card hspokeCore hPcore hSpokeP hdSpoke hdP
    hgainZ config.gain_p hcoreQ
  obtain ⟨rxi, hrxi⟩ := config.xi_singleton
  obtain ⟨rzeta, hrzeta⟩ := config.zeta_singleton
  have hxi := singleton_has_envier v hv X hXd hXe hmax p profile.free config.xi rxi hrxi
  have hzeta := singleton_has_envier v hv X hXd hXe hmax p profile.free config.zeta rzeta hrzeta
  obtain ⟨entryR, rho, hR, hgainR, hprivateR, hRxi, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p q config.source_b config.source_a
      config.xi hxi config.not_a_xi config.not_c_xi
  have hedgeR : Envy v X profile.b entryR := by
    change value v profile.b (X profile.b) < v profile.b rho at hgainR
    simpa only [Envy, hR, value_singleton] using hgainR
  have hedgeS : Envy v X profile.b entryS := by
    change value v profile.b (X profile.b) < v profile.b sigma at hgainS
    simpa only [Envy, hS, value_singleton] using hgainS
  have hbR : Relation.ReflTransGen (Envy v X) profile.b entryR :=
    Relation.ReflTransGen.head hedgeR Relation.ReflTransGen.refl
  have hbS : Relation.ReflTransGen (Envy v X) profile.b entryS :=
    Relation.ReflTransGen.head hedgeS Relation.ReflTransGen.refl
  have low : ∀ entry r, X entry = {r} →
      Relation.ReflTransGen (Envy v X) profile.b entry →
      Relation.ReflTransGen (Envy v X) entry config.xi → v profile.c r < v profile.c profile.d := by
    intro entry r hr hbe hxiPath
    exact asymmetric_private_entry_low v hv X hXd hXe hmax p profile config.source_a
      config.source_b hnone config.xi config.zeta hzeta config.not_b_zeta config.not_c_xi
      config.not_c_zeta config.gain_q config.safe_triple profile.d profile.e profile.bundle_c
      hdomZeta.1.le hdomZeta.2.1.le hdomZeta.2.2.le hdomC.1.le hdomC.2.1.le hdomC.2.2.le
      entry r hr hbe hxiPath
  have hRhoLow := low entryR rho hR hbR hRxi
  have hSnotXi : ¬ Relation.ReflTransGen (Envy v X) entryS config.xi := by
    intro hSxi
    exact not_lt_of_ge (low entryS sigma hS hbS hSxi).le hSigmaHigh
  obtain ⟨left, pathR⟩ := exists_simple_directed_path (Envy v X) hRxi
  obtain ⟨right, pathS⟩ := exists_simple_directed_path (Envy v X) hSz
  have hpaths : ∀ i, i ∈ left → i ∈ right → False := by
    intro i hiL hiR
    exact simple_paths_disjoint_of_unreachable pathS pathR hSnotXi i hiR hiL
  have hentries : entryR ≠ entryS := by
    intro heq
    exact hpaths entryR pathR.start_mem (heq.symm ▸ pathS.start_mem)
  have hrs : rho ≠ sigma := by simpa [hR, hS] using hXd hentries
  obtain ⟨hra, hrb, _⟩ := profile.singleton_owner_distinct entryR rho hR
  obtain ⟨hsa, hsb, _⟩ := profile.singleton_owner_distinct entryS sigma hS
  have hBorder : X q.a = {profile.beta, profile.y} := by
    rw [Finset.pair_comm profile.beta profile.y]
    exact profile.bundle_b
  obtain ⟨hpart, hdisjoint⟩ := fork_private_spoke_partition X hXd p q profile.beta profile.y
    rho sigma profile.pair_b_ne.symm hBorder
    (q.singleton_outside_core hXd entryR rho hR) (q.singleton_outside_core hXd entryS sigma hS) hrs
  have hQcore : ({p, profile.x} : Finset Good) ⊆ q.core := by simp [q, ThreePairProfile.core, ThreePairProfile.swapAB]
  have hAcore : ({profile.d, profile.alpha} : Finset Good) ⊆ q.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      simp [q, ThreePairProfile.core, ThreePairProfile.swapAB]
    · subst g
      simp [q, ThreePairProfile.core, ThreePairProfile.swapAB]
  have hyCore : profile.y ∈ q.core := by simp [q, ThreePairProfile.core, ThreePairProfile.swapAB]
  have hgainA := asymmetric_dominant_a_gain v hv X hXd p profile profile.d profile.e
    profile.bundle_c hdomA.2.1
  exact hnone (same_source_private_transfer_paths_completion v hv X hXd hXe hmax p q
    entryR entryS config.xi z rho sigma profile.y hR hS {p, profile.x} {profile.e, profile.beta}
    {profile.d, profile.alpha} Finset.card_le_two Finset.card_le_two Finset.card_le_two
    hQcore hspokeCore hAcore hyCore hpart hdisjoint hprivateR
    (hgainR.le.trans (individual_le_pair_left v hnonneg profile.b rho profile.y))
    config.gain_q.le hgainZ.le hgainA.le
    (fun g hg => (hcoreQ g hg).trans hSigmaHigh.le) (hRhoLow.le.trans hSigmaHigh.le)
    left right pathR pathS hedgeR
    (simple_path_avoids_distinct_source pathR config.source_b hrb)
    (simple_path_avoids_distinct_source pathS config.source_b hsb)
    (simple_path_avoids_distinct_source pathR config.source_a hra)
    (simple_path_avoids_distinct_source pathS config.source_a hsa)
    (simple_path_avoids_unreachable pathR config.not_c_xi)
    (simple_path_avoids_unreachable pathS hnotCz) hpaths)

/-- The final asymmetric source triple is complete EFX whenever the c-row
covers both spoke deletions. The b-row receives the triple itself, so no
old-floor safety at b is imposed. -/
theorem asymmetric_final_triple_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hYspoke : ∀ i, value v i {profile.e, profile.y} ≤ value v i (X i))
    (hBetaSpoke : ∀ i, i ≠ profile.b → value v i {profile.e, profile.beta} ≤ value v i (X i))
    (hdomC : value v profile.c (insert profile.alpha (X profile.b)) < v profile.c profile.d ∧
      value v profile.c {p, profile.x} < v profile.c profile.d ∧
      v profile.c profile.e < v profile.c profile.d)
    (hSpokesC : ∀ z ∈ X profile.b,
      value v profile.c {profile.e, z} ≤ value v profile.c {profile.d, p}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d := by
    obtain ⟨_, _, _, hpart⟩ := asymmetric_menu_inventory X hXd p profile
    exact dominant_menu_item_bounds_inventory v hnonneg profile.c
      (insert profile.alpha (X profile.b)) {p, profile.x} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using hpart)
      hdomC.1.le hdomC.2.1.le hdomC.2.2.le
  have hBvalueC : value v profile.c (X profile.b) ≤ v profile.c profile.d :=
    (value_mono v hnonneg profile.c (Finset.subset_insert profile.alpha (X profile.b))).trans hdomC.1.le
  apply source_spoke_triple_completion v hv X hXd hXe hmax p profile hbSource
    ?_ hcoreC hBvalueC hSpokesC
  intro i hib z hz
  have hz' : z = profile.y ∨ z = profile.beta := by
    simpa only [profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] using hz
  rcases hz' with hzy | hzb
  · subst z
    exact hYspoke i
  · subst z
    exact hBetaSpoke i hib

/-- If the c-row fails the final source-triple comparison, a low private
entry and four physical pairs give a complete EFX allocation instead. -/
theorem asymmetric_final_pair_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hdom : ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d)
    (h ell : Good) (hB : X profile.b = {h, ell}) (hhl : h ≠ ell)
    (hhigh : value v profile.c {profile.d, p} < value v profile.c {profile.e, h}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  obtain ⟨rxi, hrxi⟩ := config.xi_singleton
  obtain ⟨rzeta, hrzeta⟩ := config.zeta_singleton
  have hxi := singleton_has_envier v hv X hXd hXe hmax p profile.free config.xi rxi hrxi
  have hzeta := singleton_has_envier v hv X hXd hXe hmax p profile.free config.zeta rzeta hrzeta
  obtain ⟨entry, rho, hentry, hgainB, hprivate, hentryXi, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile.swapAB
      config.source_b config.source_a config.xi hxi config.not_a_xi config.not_c_xi
  have hedge : Envy v X profile.b entry := by
    change value v profile.b (X profile.b) < v profile.b rho at hgainB
    simpa only [Envy, hentry, value_singleton] using hgainB
  have hbEntry : Relation.ReflTransGen (Envy v X) profile.b entry :=
    Relation.ReflTransGen.head hedge Relation.ReflTransGen.refl
  have hdomZeta := hdom config.zeta (Or.inl rfl)
  have hdomA := hdom profile.a (Or.inr (Or.inl rfl))
  have hdomC := hdom profile.c (Or.inr (Or.inr rfl))
  have hrhoLow := asymmetric_private_entry_low v hv X hXd hXe hmax p profile
    config.source_a config.source_b hnone config.xi config.zeta hzeta
    config.not_b_zeta config.not_c_xi config.not_c_zeta config.gain_q config.safe_triple
    profile.d profile.e profile.bundle_c hdomZeta.1.le hdomZeta.2.1.le hdomZeta.2.2.le
    hdomC.1.le hdomC.2.1.le hdomC.2.2.le entry rho hentry hbEntry hentryXi
  have hdominantC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d := by
    obtain ⟨_, _, _, hpart⟩ := asymmetric_menu_inventory X hXd p profile
    exact dominant_menu_item_bounds_inventory v hnonneg profile.c
      (insert profile.alpha (X profile.b)) {p, profile.x} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using hpart)
      hdomC.1.le hdomC.2.1.le hdomC.2.2.le
  have hdF : v profile.c profile.d ≤ value v profile.c {profile.e, h} :=
    (individual_le_pair_left v hnonneg profile.c profile.d p).trans hhigh.le
  have hcoreF : ∀ g ∈ profile.swapAB.core, v profile.c g ≤ value v profile.c {profile.e, h} := by
    intro g hg
    have hgCore : g ∈ profile.core := by simpa only [profile.core_swapAB_eq] using hg
    exact (hdominantC g hgCore).trans hdF
  have hrhoF : v profile.c rho ≤ value v profile.c {profile.e, h} := hrhoLow.le.trans hdF
  have hgainA := asymmetric_dominant_a_gain v hv X hXd p profile profile.d profile.e
    profile.bundle_c hdomA.2.1
  have hrhoNot := profile.singleton_outside_core hXd entry rho hentry
  obtain ⟨hpart, hdisjoint⟩ := asymmetric_final_pair_geometry X hXd p profile h ell rho hB hhl hrhoNot
  have hpartQ : ({rho, ell} : Finset Good) ∪ {p, profile.x} ∪ {profile.d, profile.alpha} ∪
      {profile.e, h} = profile.swapAB.core ∪ {rho} := by
    simpa only [profile.core_swapAB_eq] using hpart
  have toSwap : ∀ g ∈ profile.core, g ∈ profile.swapAB.core := by
    intro g hg
    simpa only [profile.core_swapAB_eq] using hg
  have hpCore : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hxCore : profile.x ∈ profile.core := by simp [ThreePairProfile.core]
  have hdCore : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have haCore : profile.alpha ∈ profile.core := by simp [ThreePairProfile.core]
  have heCore : profile.e ∈ profile.core := by simp [ThreePairProfile.core]
  have hhCore : h ∈ profile.core := profile.pair_b_subset_core (by simp [hB])
  have hellCore : ell ∈ profile.core := profile.pair_b_subset_core (by simp [hB])
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hentryXi
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry rho hentry
  have ha := simple_path_avoids_distinct_source path config.source_a hea
  have hb := simple_path_avoids_distinct_source path config.source_b heb
  have hc := simple_path_avoids_distinct_source path config.source_c hec
  exact hnone (one_private_path_four_pair_completion v hv X hXd hXe hmax p profile.swapAB
    entry config.xi rho ell {p, profile.x} {profile.d, profile.alpha} {profile.e, h}
    hentry hprivate hgainB config.gain_q hgainA.le (toSwap ell hellCore)
    ⟨p, profile.x, toSwap p hpCore, toSwap profile.x hxCore, rfl⟩
    ⟨profile.d, profile.alpha, toSwap profile.d hdCore, toSwap profile.alpha haCore, rfl⟩
    ⟨profile.e, h, toSwap profile.e heCore, toSwap h hhCore, rfl⟩
    hpartQ hdisjoint hcoreF hrhoF vertices path hb ha hc)

/-- The last source comparison is exhaustive: either the source triple
passes at c, or a low private-entry four-pair allocation completes the instance. -/
theorem asymmetric_final_source_comparison
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hdom : ∀ i, i = config.zeta ∨ i = profile.a ∨ i = profile.c →
      value v i (insert profile.alpha (X profile.b)) < v i profile.d ∧
      value v i {p, profile.x} < v i profile.d ∧ v i profile.e < v i profile.d)
    (hYspoke : ∀ i, value v i {profile.e, profile.y} ≤ value v i (X i))
    (hBetaSpoke : ∀ i, i ≠ profile.b → value v i {profile.e, profile.beta} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  by_cases hy : value v profile.c {profile.e, profile.y} ≤ value v profile.c {profile.d, p}
  · by_cases hb : value v profile.c {profile.e, profile.beta} ≤ value v profile.c {profile.d, p}
    · apply asymmetric_final_triple_completion v hv X hXd hXe hmax p profile config.source_b
        hYspoke hBetaSpoke (hdom profile.c (Or.inr (Or.inr rfl)))
      intro z hz
      have hz' : z = profile.y ∨ z = profile.beta := by
        simpa only [profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] using hz
      rcases hz' with hzy | hzb
      · subst z
        exact hy
      · subst z
        exact hb
    · exact asymmetric_final_pair_completion v hv X hXd hXe hmax p profile config hdom
        profile.beta profile.y (by simpa only [Finset.pair_comm profile.beta profile.y]
          using profile.bundle_b) profile.pair_b_ne.symm (lt_of_not_ge hb)
  · exact asymmetric_final_pair_completion v hv X hXd hXe hmax p profile config hdom
      profile.y profile.beta profile.bundle_b profile.pair_b_ne (lt_of_not_ge hy)

namespace AsymmetricMenuConfiguration

def swapWithinC
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (config : AsymmetricMenuConfiguration v X p profile) :
    AsymmetricMenuConfiguration v X p profile.swapWithinC where
  xi := config.xi
  zeta := config.zeta
  source_a := config.source_a
  source_b := config.source_b
  source_c := config.source_c
  xi_singleton := config.xi_singleton
  zeta_singleton := config.zeta_singleton
  reach_b_xi := config.reach_b_xi
  reach_a_zeta := config.reach_a_zeta
  not_a_xi := config.not_a_xi
  not_c_xi := config.not_c_xi
  not_b_zeta := config.not_b_zeta
  not_c_zeta := config.not_c_zeta
  gain_q := config.gain_q
  gain_p := config.gain_p
  alpha_regional := config.alpha_regional
  beta_regional := config.beta_regional
  safe_triple := config.safe_triple

end AsymmetricMenuConfiguration

/-- With the favourite fixed, the asymmetric interface is exhausted by
the fully swapped ordinary fork or by a third-region cross followed by
the spoke and final-source comparisons. -/
theorem asymmetric_menu_completion_with_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile)
    (hfav : v config.zeta profile.e < v config.zeta profile.d) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hdom := asymmetric_menu_dominance_at_d v hv hgeneric X hXd hXe hmax p profile
    hnone config hfav
  by_cases hcross : ∃ i, Relation.ReflTransGen (Envy v X) profile.c i ∧
      value v i (X i) < value v i {profile.beta, profile.x}
  · obtain ⟨i, hi, hprefer⟩ := hcross
    have hprefer' : value v i (X i) < value v i {profile.x, profile.beta} := by
      simpa only [Finset.pair_comm profile.beta profile.x] using hprefer
    have hYspoke := asymmetric_third_cross_y_spoke_bound v hv X hXd hXe hmax p profile
      config hnone hdom i hi hprefer'
    have hBetaSpoke : ∀ j, j ≠ profile.b →
        value v j {profile.e, profile.beta} ≤ value v j (X j) := by
      intro j hj
      by_contra hbad
      exact asymmetric_non_b_beta_spoke_exclusion v hv X hXd hXe hmax p profile config
        hnone hdom j hj (lt_of_not_ge hbad)
    exact hnone (asymmetric_final_source_comparison v hv X hXd hXe hmax p profile
      config hdom hYspoke hBetaSpoke)
  · have hnotC : ∀ i, value v i (X i) < value v i {profile.beta, profile.x} →
        ¬ Relation.ReflTransGen (Envy v X) profile.c i := by
      intro i hprefer hi
      exact hcross ⟨i, hi, hprefer⟩
    have cfg := asymmetric_no_third_cross_swapped_fork v hv X hXd hXe hmax p profile config hnotC
    exact hnone (fork_menu_completion v hv hgeneric X hXd hXe hmax p profile.swapAB cfg)

/-- The full asymmetric menu interface. It requires neither a marked
witness nor deadness nor an ordering comparison with c. -/
theorem asymmetric_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (config : AsymmetricMenuConfiguration v X p profile) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  rcases lt_or_gt_of_ne (generic_individual_values_ne v hgeneric config.zeta
    profile.d profile.e profile.pair_c_ne) with hother | hfavourite
  · exact asymmetric_menu_completion_with_favourite v hv hgeneric X hXd hXe hmax p
      profile.swapWithinC config.swapWithinC hother
  · exact asymmetric_menu_completion_with_favourite v hv hgeneric X hXd hXe hmax p
      profile config hfavourite

end EFXExcessFour

#print axioms EFXExcessFour.asymmetric_spoke_exclusive_b
#print axioms EFXExcessFour.asymmetric_non_b_beta_spoke_exclusion
#print axioms EFXExcessFour.asymmetric_menu_completion
