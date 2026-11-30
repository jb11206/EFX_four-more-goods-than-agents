module

public import EFXExcessFour.ForkCompletion
public import EFXExcessFour.PrivateTransfers

/-!
# Exhausting the opposing-path fork

The constructions in this file use the physical menu and private-entry
lemmas to close the crossed-pair and spoke cases. The third pair owner is
not assumed to be a source.
-/

@[expose] public section

namespace EFXExcessFour

namespace ForkConfiguration

def swapWithinC
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (cfg : ForkConfiguration v X p profile) : ForkConfiguration v X p profile.swapWithinC where
  xi := cfg.xi
  zeta := cfg.zeta
  source_a := cfg.source_a
  source_b := cfg.source_b
  xi_singleton := cfg.xi_singleton
  zeta_singleton := cfg.zeta_singleton
  reach_b_xi := cfg.reach_b_xi
  reach_a_zeta := cfg.reach_a_zeta
  not_a_xi := cfg.not_a_xi
  not_c_xi := cfg.not_c_xi
  not_b_zeta := cfg.not_b_zeta
  not_c_zeta := cfg.not_c_zeta
  gain_q := cfg.gain_q
  gain_p := cfg.gain_p
  safe_triple := cfg.safe_triple
  cross_observer := cfg.cross_observer

end ForkConfiguration

/-- The common favourite can be normalized using the unchanged observer
`c`. If the opposing endpoint favoured the other good, its common-favourite
deduction would contradict the already specified strict favourite at `c`. -/
theorem fork_common_dominance_from_c
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hcFav : v profile.c profile.e < v profile.c profile.d) :
    AcceptsThree v cfg.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c) ∧
    (∀ i, i = cfg.xi ∨ i = profile.b ∨ i = profile.c →
      value v i profile.forkTriple < v i profile.d ∧
      value v i {p, profile.y} < v i profile.d ∧ v i profile.e < v i profile.d) := by
  rcases lt_or_gt_of_ne
      (generic_individual_values_ne v hgeneric cfg.xi profile.d profile.e profile.pair_c_ne)
      with hother | hdesired
  · have hswapped := fork_common_dominance v hv hgeneric X hXd hXe hmax p
      profile.swapWithinC cfg.swapWithinC hnone hother
    have hbad : v profile.c profile.d < v profile.c profile.e :=
      (hswapped.2 profile.c (Or.inr (Or.inr rfl))).2.2
    exact (not_lt_of_ge hcFav.le hbad).elim
  · exact fork_common_dominance v hv hgeneric X hXd hXe hmax p profile cfg hnone hdesired

/-- The two crossed pairs are actual deletions from the safe physical
triple. The result is uniform over all observers. -/
theorem safe_triple_cross_bounds
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (a b c : Good)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsafe : DeletionSafe v floor {a, b, c}) :
    (∀ i, value v i {a, c} ≤ floor i) ∧ (∀ i, value v i {b, c} ≤ floor i) := by
  have hdelA : ({a, b, c} : Finset Good).erase a = {b, c} := by
    ext g
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hdelB : ({a, b, c} : Finset Good).erase b = {a, c} := by
    ext g
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  constructor
  · intro i
    simpa only [hdelB] using hsafe i b (by simp)
  · intro i
    simpa only [hdelA] using hsafe i a (by simp)

theorem fork_cross_bounds
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) (cfg : ForkConfiguration v X p profile) :
    (∀ i, value v i {profile.x, profile.beta} ≤ value v i (X i)) ∧
    (∀ i, value v i {profile.alpha, profile.beta} ≤ value v i (X i)) := by
  have hxb : profile.x ≠ profile.beta := by
    intro heq
    have hnames := profile.distinct
    simp [heq] at hnames
  have hab : profile.alpha ≠ profile.beta := by
    intro heq
    have hnames := profile.distinct
    simp [heq] at hnames
  have hT : profile.forkTriple = {profile.x, profile.alpha, profile.beta} := by
    ext g
    simp only [ThreePairProfile.forkTriple, profile.bundle_a,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  apply safe_triple_cross_bounds v _ profile.x profile.alpha profile.beta
    profile.pair_a_ne hxb hab
  simpa only [hT] using cfg.safe_triple

/-- If the complementary crossed pair is unenvied, all roles can be
exchanged. The safe swapped triple is derived from its three actual
deletions; the swapped complementary pair is already an old safe deletion. -/
def ForkConfiguration.swapABOfUnenviedCross
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
    {p : Good} {profile : ThreePairProfile X p}
    (cfg : ForkConfiguration v X p profile)
    (hH : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i)) :
    ForkConfiguration v X p profile.swapAB := by
  obtain ⟨hXB, hAB⟩ := fork_cross_bounds v X p profile cfg
  have hya : profile.y ≠ profile.alpha := by
    intro heq
    have hnames := profile.distinct
    simp [heq] at hnames
  have hba : profile.beta ≠ profile.alpha := by
    intro heq
    have hnames := profile.distinct
    simp [heq] at hnames
  have hT : profile.swapAB.forkTriple = {profile.y, profile.beta, profile.alpha} := by
    ext g
    change g ∈ X profile.b ∪ {profile.alpha} ↔ g ∈ {profile.y, profile.beta, profile.alpha}
    simp only [profile.bundle_b, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hsafe : DeletionSafe v (fun i => value v i (X i)) profile.swapAB.forkTriple := by
    rw [hT]
    apply triple_safe v _ profile.y profile.beta profile.alpha profile.pair_b_ne hya hba
    · intro i
      simpa only [profile.bundle_b] using le_of_not_gt (cfg.source_b i)
    · intro i
      simpa only [Finset.pair_comm profile.y profile.alpha] using hH i
    · intro i
      simpa only [Finset.pair_comm profile.beta profile.alpha] using hAB i
  refine {
    xi := cfg.zeta, zeta := cfg.xi,
    source_a := cfg.source_b, source_b := cfg.source_a,
    xi_singleton := cfg.zeta_singleton, zeta_singleton := cfg.xi_singleton,
    reach_b_xi := cfg.reach_a_zeta, reach_a_zeta := cfg.reach_b_xi,
    not_a_xi := cfg.not_b_zeta, not_c_xi := cfg.not_c_zeta,
    not_b_zeta := cfg.not_a_xi, not_c_zeta := cfg.not_c_xi,
    gain_q := cfg.gain_p, gain_p := cfg.gain_q,
    safe_triple := hsafe, cross_observer := ?_ }
  rintro ⟨i, hi⟩
  have hbound : value v i {profile.beta, profile.x} ≤ value v i (X i) := by
    simpa only [Finset.pair_comm profile.beta profile.x] using hXB i
  exact (not_lt_of_ge hbound hi).elim

theorem ThreePairProfile.y_spoke_menu_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint profile.forkTriple {profile.e, profile.y} ∧
    Disjoint profile.forkTriple {profile.d, p} ∧
    Disjoint ({profile.e, profile.y} : Finset Good) {profile.d, p} ∧
    profile.forkTriple ∪ {profile.e, profile.y} ∪ {profile.d, p} = profile.core := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ThreePairProfile.forkTriple, profile.bundle_a, Finset.disjoint_union_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [ThreePairProfile.forkTriple, profile.bundle_a, Finset.disjoint_union_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    aesop
  · clear hnames
    ext g
    simp only [ThreePairProfile.forkTriple, profile.bundle_a, ThreePairProfile.core,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The spoke using the `b` good already occurring in the preferred pool
pair has a direct complete split. This is the branch not covered by the
disjoint-pair gadget. -/
theorem fork_y_spoke_exit
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hTc : value v profile.c profile.forkTriple < v profile.c profile.d)
    (hPc : value v profile.c {p, profile.y} < v profile.c profile.d)
    (hec : v profile.c profile.e < v profile.c profile.d)
    (t : Fin n) (hBt : Relation.ReflTransGen (Envy v X) profile.b t)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (hgain : value v t (X t) < value v t {profile.e, profile.y}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d :=
    dominant_menu_item_bounds_inventory v hnonneg profile.c profile.forkTriple
      {p, profile.y} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using profile.fork_partition) hTc.le hPc.le hec.le
  have hyK : profile.y ∈ profile.core := by simp [ThreePairProfile.core]
  have heK : profile.e ∈ profile.core := by simp [ThreePairProfile.core]
  have hdK : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have hpK : p ∈ profile.core := by simp [ThreePairProfile.core]
  have hsafeEY := profile.core_pair_safe v hv hXd hXe hmax profile.e profile.y heK hyK
  have hsafeDP := profile.core_pair_safe v hv hXd hXe hmax profile.d p hdK hpK
  have hgainA : value v profile.a (X profile.a) ≤ value v profile.a profile.forkTriple :=
    value_mono v hnonneg profile.a (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)
  have haccC0 := dominant_item_accepts_pair_split v hnonneg profile.c profile.forkTriple
    profile.d p profile.e profile.y hTc.le hec.le (hcoreC profile.y hyK)
  have haccC : AcceptsThree v profile.c {profile.d, p}
      profile.forkTriple {profile.e, profile.y} {profile.d, p} :=
    accepts_three_reorder v profile.c {profile.d, p}
      profile.forkTriple {profile.d, p} {profile.e, profile.y}
      profile.forkTriple {profile.e, profile.y} {profile.d, p} haccC0 (by
        intro A hA
        rcases hA with hA | hA | hA
        · exact Or.inl hA
        · exact Or.inr (Or.inr hA)
        · exact Or.inr (Or.inl hA))
  obtain ⟨right, pathB⟩ := exists_simple_directed_path (Envy v X) hBt
  have haR := simple_path_avoids_distinct_source pathB cfg.source_a profile.ab.symm
  have hcR := simple_path_avoids_unreachable pathB hnotCt
  obtain ⟨hAB, hAC, hBC, hpart⟩ := profile.y_spoke_menu_geometry
  apply two_path_menu_completion v hnonneg X hXd hXe p profile profile.a t
    [profile.a] right (SimpleDirectedPath.single profile.a) pathB _ _ hcR
    profile.forkTriple {profile.e, profile.y} {profile.d, p} hAB hAC hBC hpart
    cfg.safe_triple hsafeEY hsafeDP
    (accepts_three_of_old_floor v _ _ _ _ _ cfg.safe_triple hsafeEY hsafeDP profile.a hgainA)
    (accepts_three_of_old_floor v _ _ _ _ _ cfg.safe_triple hsafeEY hsafeDP t hgain.le) haccC
  · intro i hiA hiR
    exact haR ((List.mem_singleton.mp hiA) ▸ hiR)
  · simpa using profile.ac.symm

theorem ThreePairProfile.q_disjoint_alpha_spoke
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint ({p, profile.x} : Finset Good) {profile.e, profile.alpha} := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  aesop

/-- Complete exhaustion when both crossed pairs are unenvied. The original
and fully swapped forks force opposite exclusive ancestry for their spokes;
the remaining two possible spokes have actual complete exits. -/
theorem fork_unenvied_cross_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hcFav : v profile.c profile.e < v profile.c profile.d)
    (hH : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  obtain ⟨hacc, hdom⟩ := fork_common_dominance_from_c v hv hgeneric X hXd hXe hmax p
    profile cfg hnone hcFav
  let swapped := cfg.swapABOfUnenviedCross hH
  obtain ⟨haccS, hdomS⟩ := fork_common_dominance_from_c v hv hgeneric X hXd hXe hmax p
    profile.swapAB swapped hnone hcFav
  obtain ⟨hTc, hPc, hec⟩ := hdom profile.c (Or.inr (Or.inr rfl))
  have hPb := (hdom profile.b (Or.inr (Or.inl rfl))).2.1
  obtain ⟨hTcS, hPcS, hecS⟩ := hdomS profile.c (Or.inr (Or.inr rfl))
  obtain ⟨g, hgA, t, hgain⟩ := fork_exists_preferred_a_spoke v hv X hXd hXe hmax p profile
    cfg hnone hTc hPc hec hPb
  obtain ⟨hAt, _, hnotCt⟩ := fork_a_spoke_exclusive v hv X hXd hXe hmax p profile
    cfg hnone hacc hTc hPc hec hPb g hgA t hgain
  simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hgA
  rcases hgA with hgx | hga
  · subst g
    exact hnone (fork_y_spoke_exit v hv X hXd hXe hmax p profile.swapAB swapped
      hTcS hPcS hecS t hAt hnotCt hgain)
  · subst g
    obtain ⟨hcard, _, _, hdNot⟩ := fork_a_spoke_geometry X hXd p profile profile.alpha
      (by simp [profile.bundle_a])
    have hcore : ({profile.e, profile.alpha} : Finset Good) ⊆ profile.swapAB.core := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hg | hg
      · subst g
        simp [ThreePairProfile.core, ThreePairProfile.swapAB]
      · subst g
        simp [ThreePairProfile.core, ThreePairProfile.swapAB]
    exact hnone (fork_preferred_pair_exit v hv X hXd hXe hmax p profile.swapAB swapped
      haccS hTcS hPcS hecS t hAt hnotCt {profile.e, profile.alpha} hcore hcard
      profile.q_disjoint_alpha_spoke hdNot hgain)

/-- A private entry leading to one preferred pair must exceed the dominant
core good at `c` whenever a disjoint opposing preferred pair is available.
Otherwise the actual residual-pair low assignment would be complete EFX. -/
theorem private_entry_high_of_opposing_pairs
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ i, ¬ Envy v X i profile.a)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (entry z t : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainR : value v profile.a (X profile.a) < v profile.a rho)
    (hentryZ : Relation.ReflTransGen (Envy v X) entry z)
    (hBt : Relation.ReflTransGen (Envy v X) profile.b t)
    (hnotBz : ¬ Relation.ReflTransGen (Envy v X) profile.b z)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c z)
    (hnotCt : ¬ Relation.ReflTransGen (Envy v X) profile.c t)
    (P D : Finset Good) (hPcard : P.card = 2) (hDcard : D.card = 2)
    (hPcore : P ⊆ profile.core) (hDcore : D ⊆ profile.core)
    (hPD : Disjoint P D) (hdP : profile.d ∉ P) (hdD : profile.d ∉ D)
    (hgainP : value v z (X z) < value v z P)
    (hgainD : value v t (X t) < value v t D)
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d) :
    v profile.c profile.d < v profile.c rho := by
  by_contra hbad
  have hrhoLow : v profile.c rho ≤ v profile.c profile.d := le_of_not_gt hbad
  have hdcore : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  obtain ⟨m, ell, hmell, hresidual⟩ := seven_goods_residual_pair profile.core P D
    profile.d profile.core_card hPcard hDcard hPcore hDcore hdcore hPD hdP hdD
  obtain ⟨hmcore, hellcore, hpart, hdisjoint⟩ := private_pair_partition_from_residual
    profile.core P D profile.d m ell rho hPcore hDcore hdcore hPD hdP hdD hmell hresidual
    (profile.singleton_outside_core hXd entry rho hentry)
  have hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w} := by
    obtain ⟨u, w, _, hpair⟩ := Finset.card_eq_two.mp hPcard
    exact ⟨u, w, hPcore (by simp [hpair]), hPcore (by simp [hpair]), hpair⟩
  have hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w} := by
    obtain ⟨u, w, _, hpair⟩ := Finset.card_eq_two.mp hDcard
    exact ⟨u, w, hDcore (by simp [hpair]), hDcore (by simp [hpair]), hpair⟩
  obtain ⟨left, pathR⟩ := exists_simple_directed_path (Envy v X) hentryZ
  obtain ⟨right, pathB⟩ := exists_simple_directed_path (Envy v X) hBt
  exact hnone (low_private_entry_paths_completion v hv X hXd hXe hmax p profile ha
    entry z t rho ell profile.d m P D hentry hprivate hgainR hgainP hgainD hnotBz hnotCz
    hnotCt left right pathR pathB hellcore hdcore hmcore hPshape hDshape hpart hdisjoint
    hcoreC (hrhoLow.trans (individual_le_pair_left v (positive_nonnegative v hv) profile.c profile.d m)))

theorem ThreePairProfile.x_spoke_cross_geometry
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    Disjoint ({profile.e, profile.x} : Finset Good) {profile.d, profile.beta} ∧
    Disjoint ({profile.e, profile.x} : Finset Good) {profile.alpha, profile.y} ∧
    Disjoint ({profile.d, profile.beta} : Finset Good) {profile.alpha, profile.y} := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  aesop

/-- The crossed-pair witness used opposite the `x`-spoke cannot have `c`
ancestry. Otherwise the two disjoint preference paths and the direct gain
at `b` form an actual partial EFX improvement. -/
theorem fork_cross_witness_not_c_reached
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hPb : value v profile.b {p, profile.y} < v profile.b profile.d)
    (z t : Fin n)
    (hAz : Relation.ReflTransGen (Envy v X) profile.a z)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c z)
    (hgainZ : value v z (X z) < value v z {profile.e, profile.x})
    (hgainT : value v t (X t) < value v t {profile.alpha, profile.y}) :
    ¬ Relation.ReflTransGen (Envy v X) profile.c t := by
  intro hCt
  have hnonneg := positive_nonnegative v hv
  have heK : profile.e ∈ profile.core := by simp [ThreePairProfile.core]
  have hxK : profile.x ∈ profile.core := by simp [ThreePairProfile.core]
  have hdK : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have hbK : profile.beta ∈ profile.core := by simp [ThreePairProfile.core]
  have haK : profile.alpha ∈ profile.core := by simp [ThreePairProfile.core]
  have hyK : profile.y ∈ profile.core := by simp [ThreePairProfile.core]
  obtain ⟨hAB, hAC, hBC⟩ := profile.x_spoke_cross_geometry
  have hsubset : ({profile.e, profile.x} : Finset Good) ∪ {profile.d, profile.beta} ∪
      {profile.alpha, profile.y} ⊆ profile.core := by
    simp only [Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨⟨⟨heK, hxK⟩, ⟨hdK, hbK⟩⟩, ⟨haK, hyK⟩⟩
  exact two_paths_and_direct_source_improvement v hnonneg X hXd hXe hmax p profile
    cfg.source_b z t hAz hCt hnotCz {profile.e, profile.x} {profile.d, profile.beta}
    {profile.alpha, profile.y} hAB hAC hBC hsubset
    (profile.core_pair_safe v hv hXd hXe hmax profile.e profile.x heK hxK)
    (profile.core_pair_safe v hv hXd hXe hmax profile.d profile.beta hdK hbK)
    (profile.core_pair_safe v hv hXd hXe hmax profile.alpha profile.y haK hyK)
    hgainZ (fork_b_pair_gain v hnonneg X p profile hPb).le hgainT.le

theorem ThreePairProfile.pair_a_order_cases
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (g ell : Good) (hne : g ≠ ell) (hA : X profile.a = {g, ell}) :
    (g = profile.x ∧ ell = profile.alpha) ∨ (g = profile.alpha ∧ ell = profile.x) := by
  have hg : g ∈ X profile.a := by simp [hA]
  have hell : ell ∈ X profile.a := by simp [hA]
  simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hg hell
  rcases hg with hg | hg <;> rcases hell with hell | hell
  · exact (hne (hg.trans hell.symm)).elim
  · exact Or.inl ⟨hg, hell⟩
  · exact Or.inr ⟨hg, hell⟩
  · exact (hne (hg.trans hell.symm)).elim

theorem ThreePairProfile.other_a_good
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (g : Good) (hg : g ∈ X profile.a) :
    ∃ ell, g ≠ ell ∧ X profile.a = {g, ell} := by
  simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with hg | hg
  · subst g
    exact ⟨profile.alpha, profile.pair_a_ne, profile.bundle_a⟩
  · subst g
    exact ⟨profile.x, profile.pair_a_ne.symm, profile.bundle_a.trans (Finset.pair_comm _ _)⟩

theorem append_singleton_to_four_disjoint
    {Good : Type*} [DecidableEq Good]
    (A B C D : Finset Good) (s : Good)
    (hfour : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![A, B, C, D] i) (![A, B, C, D] j))
    (hs : s ∉ A ∪ B ∪ C ∪ D) :
    ∀ i j : Fin 5, i ≠ j →
      Disjoint (![A, B, C, D, {s}] i) (![A, B, C, D, {s}] j) := by
  have hsA : Disjoint A ({s} : Finset Good) := Finset.disjoint_singleton_right.mpr
    (fun h => hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  have hsB : Disjoint B ({s} : Finset Good) := Finset.disjoint_singleton_right.mpr
    (fun h => hs (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
  have hsC : Disjoint C ({s} : Finset Good) := Finset.disjoint_singleton_right.mpr
    (fun h => hs (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hsD : Disjoint D ({s} : Finset Good) := Finset.disjoint_singleton_right.mpr
    (fun h => hs (Finset.mem_union_right _ h))
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hfour 0 1 (by decide)
    | exact hfour 0 2 (by decide)
    | exact hfour 0 3 (by decide)
    | exact hfour 1 0 (by decide)
    | exact hfour 1 2 (by decide)
    | exact hfour 1 3 (by decide)
    | exact hfour 2 0 (by decide)
    | exact hfour 2 1 (by decide)
    | exact hfour 2 3 (by decide)
    | exact hfour 3 0 (by decide)
    | exact hfour 3 1 (by decide)
    | exact hfour 3 2 (by decide)
    | exact hsA
    | exact hsB
    | exact hsC
    | exact hsD
    | exact hsA.symm
    | exact hsB.symm
    | exact hsC.symm
    | exact hsD.symm

set_option maxHeartbeats 400000 in
theorem ThreePairProfile.spoke_residual_pair
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p)
    (g ell : Good) (hne : g ≠ ell) (hA : X profile.a = {g, ell}) :
    profile.beta ≠ ell ∧
    profile.core \ ({p, profile.y} ∪ {profile.e, g} ∪ {profile.d}) = {profile.beta, ell} := by
  have hnames := profile.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, and_true] at hnames
  rcases profile.pair_a_order_cases g ell hne hA with ⟨hg, hell⟩ | ⟨hg, hell⟩
  all_goals subst g; subst ell
  all_goals constructor
  · aesop
  · ext z
    simp only [ThreePairProfile.core, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    aesop
  · aesop
  · ext z
    simp only [ThreePairProfile.core, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    aesop

/-- The exact nine-good menu used to eliminate a nonsource spoke observer.
The two released private goods remain physical: one is enlarged, the other
is transferred alone to `c`. -/
theorem fork_private_spoke_partition
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (g ell rho sigma : Good) (hne : g ≠ ell) (hA : X profile.a = {g, ell})
    (hrho : rho ∉ profile.core) (hsigma : sigma ∉ profile.core) (hrs : rho ≠ sigma) :
    {rho, ell} ∪ {p, profile.y} ∪ {profile.e, g} ∪ {profile.d, profile.beta} ∪ {sigma} =
      profile.core ∪ {rho, sigma} ∧
    (∀ i j : Fin 5, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), {p, profile.y}, {profile.e, g},
        {profile.d, profile.beta}, {sigma}] i)
      (![({rho, ell} : Finset Good), {p, profile.y}, {profile.e, g},
        {profile.d, profile.beta}, {sigma}] j)) := by
  have hgA : g ∈ X profile.a := by simp [hA]
  obtain ⟨_, hDcore, hPD, hdD⟩ := fork_a_spoke_geometry X hXd p profile g hgA
  have hPcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by simp [ThreePairProfile.core]
  have hdcore : profile.d ∈ profile.core := by simp [ThreePairProfile.core]
  have hdP : profile.d ∉ ({p, profile.y} : Finset Good) := by
    intro hd
    exact Finset.disjoint_left.mp (profile.fork_disjoint hXd).2.2 hd (by simp [profile.bundle_c])
  obtain ⟨hbetaEll, hresidual⟩ := profile.spoke_residual_pair g ell hne hA
  obtain ⟨_, _, hpart, hfour⟩ := private_pair_partition_from_residual profile.core
    {p, profile.y} {profile.e, g} profile.d profile.beta ell rho hPcore hDcore hdcore
    hPD hdP hdD hbetaEll hresidual hrho
  have hsOut : sigma ∉ ({rho, ell} : Finset Good) ∪ {p, profile.y} ∪ {profile.e, g} ∪
      {profile.d, profile.beta} := by
    rw [hpart]
    simpa only [Finset.mem_union, Finset.mem_singleton, not_or] using And.intro hsigma hrs.symm
  refine ⟨?_, append_singleton_to_four_disjoint _ _ _ _ sigma hfour hsOut⟩
  rw [hpart]
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]

/-- Select the actual opposing pair for either `a`-spoke. The original pool
pair opposes the alpha-spoke; the assumed crossed-pair witness opposes the
x-spoke, and its possible `c` ancestry is eliminated by a physical exchange. -/
theorem fork_opposing_pair_for_spoke
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hPb : value v profile.b {p, profile.y} < v profile.b profile.d)
    (hH : ∃ i, value v i (X i) < value v i {profile.alpha, profile.y})
    (g : Good) (hgA : g ∈ X profile.a) (z : Fin n)
    (hAz : Relation.ReflTransGen (Envy v X) profile.a z)
    (hnotCz : ¬ Relation.ReflTransGen (Envy v X) profile.c z)
    (hgainZ : value v z (X z) < value v z {profile.e, g}) :
    ∃ (t : Fin n) (W : Finset Good), Relation.ReflTransGen (Envy v X) profile.b t ∧
      ¬ Relation.ReflTransGen (Envy v X) profile.c t ∧
      value v t (X t) < value v t W ∧ W.card = 2 ∧ W ⊆ profile.core ∧
      Disjoint ({profile.e, g} : Finset Good) W ∧ profile.d ∉ W := by
  have hdC : profile.d ∈ X profile.c := by simp [profile.bundle_c]
  simp only [profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] at hgA
  rcases hgA with hgx | hga
  · subst g
    obtain ⟨t, hBt, _, hgainT⟩ := cfg.cross_observer hH
    have hnotCt := fork_cross_witness_not_c_reached v hv X hXd hXe hmax p profile cfg
      hPb z t hAz hnotCz hgainZ hgainT
    have haA : profile.alpha ∈ X profile.a := by simp [profile.bundle_a]
    have hyB : profile.y ∈ X profile.b := by simp [profile.bundle_b]
    have hay := goods_ne_of_distinct_bundles X hXd profile.ab haA hyB
    have had := goods_ne_of_distinct_bundles X hXd profile.ac haA hdC
    have hyd := goods_ne_of_distinct_bundles X hXd profile.bc hyB hdC
    have hcore : ({profile.alpha, profile.y} : Finset Good) ⊆ profile.core := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with hga | hgy
      · subst g
        simp [ThreePairProfile.core]
      · subst g
        simp [ThreePairProfile.core]
    refine ⟨t, {profile.alpha, profile.y}, hBt, hnotCt, hgainT,
      by simp [hay], hcore, profile.x_spoke_cross_geometry.2.1, ?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro had.symm hyd.symm
  · subst g
    refine ⟨cfg.xi, {p, profile.x}, cfg.reach_b_xi, cfg.not_c_xi, cfg.gain_q,
      profile.swapAB.fork_pair_card, by simp [ThreePairProfile.core],
      profile.q_disjoint_alpha_spoke.symm, ?_⟩
    intro hdQ
    exact Finset.disjoint_left.mp (profile.swapAB.fork_disjoint hXd).2.2 hdQ hdC

theorem fork_all_private_entries_low
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hacc : AcceptsThree v cfg.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c))
    (hTc : value v profile.c profile.forkTriple < v profile.c profile.d)
    (hPc : value v profile.c {p, profile.y} < v profile.c profile.d)
    (hec : v profile.c profile.e < v profile.c profile.d)
    (entry : Fin n) (rho : Good) (hentry : X entry = {rho})
    (hAentry : Relation.ReflTransGen (Envy v X) profile.a entry)
    (hentryZ : Relation.ReflTransGen (Envy v X) entry cfg.zeta) :
    v profile.c rho < v profile.c profile.d := by
  obtain ⟨rx, hrx⟩ := cfg.xi_singleton
  have hxi := singleton_has_envier v hv X hXd hXe hmax p profile.free cfg.xi rx hrx
  obtain ⟨hTP, hTC, hPC⟩ := profile.fork_disjoint hXd
  have hPsafe := profile.core_pair_safe v hv hXd hXe hmax p profile.y
    (by simp [ThreePairProfile.core]) (by simp [ThreePairProfile.core])
  have hgainA : value v profile.a (X profile.a) ≤ value v profile.a profile.forkTriple :=
    value_mono v (positive_nonnegative v hv) profile.a
      (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)
  exact universal_private_entry_bound v hv X hXd hXe hmax p profile cfg.source_a cfg.source_b
    cfg.zeta cfg.xi hxi cfg.not_a_xi cfg.not_c_zeta cfg.not_c_xi profile.forkTriple
    {p, profile.y} hTP hTC hPC profile.fork_partition cfg.safe_triple hPsafe
    (old_bundle_safe v X hXe profile.c) hgainA cfg.gain_p.le hacc hTc.le hPc.le hec.le
    hnone entry rho hentry hAentry hentryZ

/-- In the preferred-cross branch, every spoke observer other than `a`
would release a high private entry. Its suffix is disjoint from every low
entry suffix leading to `zeta`; the resulting nine-good assignment is an
actual complete EFX allocation. -/
theorem fork_non_a_spoke_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hacc : AcceptsThree v cfg.xi (X profile.c) profile.forkTriple {p, profile.y} (X profile.c))
    (hTc : value v profile.c profile.forkTriple < v profile.c profile.d)
    (hPc : value v profile.c {p, profile.y} < v profile.c profile.d)
    (hec : v profile.c profile.e < v profile.c profile.d)
    (hPb : value v profile.b {p, profile.y} < v profile.b profile.d)
    (hH : ∃ i, value v i (X i) < value v i {profile.alpha, profile.y})
    (g : Good) (hgA : g ∈ X profile.a) (z : Fin n) (hza : z ≠ profile.a)
    (hgainZ : value v z (X z) < value v z {profile.e, g}) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hAz, hnotBz, hnotCz⟩ := fork_a_spoke_exclusive v hv X hXd hXe hmax p profile
    cfg hnone hacc hTc hPc hec hPb g hgA z hgainZ
  have hzNonsource : ∃ w, Envy v X w z := by
    by_contra hzSource
    have hsource : ∀ w, ¬ Envy v X w z := fun w hw => hzSource ⟨w, hw⟩
    exact hza (source_reachable_eq z hsource hAz).symm
  obtain ⟨entryS, sigma, hS, hgainS, hprivateS, hSz, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile cfg.source_a cfg.source_b
      z hzNonsource hnotBz hnotCz
  obtain ⟨t, W, hBt, hnotCt, hgainW, hWcard, hWcore, hspokeW, hdW⟩ :=
    fork_opposing_pair_for_spoke v hv X hXd hXe hmax p profile cfg hPb hH g hgA z hAz hnotCz hgainZ
  obtain ⟨hspokeCard, hspokeCore, _, hdSpoke⟩ := fork_a_spoke_geometry X hXd p profile g hgA
  have hcoreC : ∀ f ∈ profile.core, v profile.c f ≤ v profile.c profile.d :=
    dominant_menu_item_bounds_inventory v hnonneg profile.c profile.forkTriple
      {p, profile.y} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using profile.fork_partition) hTc.le hPc.le hec.le
  have hSigmaHigh := private_entry_high_of_opposing_pairs v hv X hXd hXe hmax p profile
    cfg.source_a hnone entryS z t sigma hS hprivateS hgainS hSz hBt hnotBz hnotCz hnotCt
    {profile.e, g} W hspokeCard hWcard hspokeCore hWcore hspokeW hdSpoke hdW hgainZ hgainW hcoreC
  obtain ⟨rz, hrz⟩ := cfg.zeta_singleton
  have hzetaNonsource := singleton_has_envier v hv X hXd hXe hmax p profile.free cfg.zeta rz hrz
  obtain ⟨entryR, rho, hR, hgainR, hprivateR, hRzeta, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile cfg.source_a cfg.source_b
      cfg.zeta hzetaNonsource cfg.not_b_zeta cfg.not_c_zeta
  have hedgeR : Envy v X profile.a entryR := by simpa [Envy, hR] using hgainR
  have hedgeS : Envy v X profile.a entryS := by simpa [Envy, hS] using hgainS
  have haR : Relation.ReflTransGen (Envy v X) profile.a entryR :=
    Relation.ReflTransGen.head hedgeR Relation.ReflTransGen.refl
  have haS : Relation.ReflTransGen (Envy v X) profile.a entryS :=
    Relation.ReflTransGen.head hedgeS Relation.ReflTransGen.refl
  have hRhoLow := fork_all_private_entries_low v hv X hXd hXe hmax p profile cfg hnone
    hacc hTc hPc hec entryR rho hR haR hRzeta
  have hSnotZeta : ¬ Relation.ReflTransGen (Envy v X) entryS cfg.zeta := by
    intro hSzeta
    have hSigmaLow := fork_all_private_entries_low v hv X hXd hXe hmax p profile cfg hnone
      hacc hTc hPc hec entryS sigma hS haS hSzeta
    exact not_lt_of_ge hSigmaLow.le hSigmaHigh
  obtain ⟨left, pathR⟩ := exists_simple_directed_path (Envy v X) hRzeta
  obtain ⟨right, pathS⟩ := exists_simple_directed_path (Envy v X) hSz
  have hpaths : ∀ i, i ∈ left → i ∈ right → False := by
    intro i hiL hiR
    exact simple_paths_disjoint_of_unreachable pathS pathR hSnotZeta i hiR hiL
  have hentries : entryR ≠ entryS := by
    intro heq
    exact hpaths entryR pathR.start_mem (heq.symm ▸ pathS.start_mem)
  have hrs : rho ≠ sigma := by simpa [hR, hS] using hXd hentries
  obtain ⟨hra, hrb, _⟩ := profile.singleton_owner_distinct entryR rho hR
  obtain ⟨hsa, hsb, _⟩ := profile.singleton_owner_distinct entryS sigma hS
  obtain ⟨ell, hgell, hA⟩ := profile.other_a_good g hgA
  obtain ⟨hpart, hdisjoint⟩ := fork_private_spoke_partition X hXd p profile g ell rho sigma
    hgell hA (profile.singleton_outside_core hXd entryR rho hR)
    (profile.singleton_outside_core hXd entryS sigma hS) hrs
  have hPcore : ({p, profile.y} : Finset Good) ⊆ profile.core := by simp [ThreePairProfile.core]
  have hBcore : ({profile.d, profile.beta} : Finset Good) ⊆ profile.core := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with hgd | hgb
    · subst g
      simp [ThreePairProfile.core]
    · subst g
      simp [ThreePairProfile.core]
  have hellcore : ell ∈ profile.core := profile.pair_a_subset_core (by simp [hA])
  exact hnone (same_source_private_transfer_paths_completion v hv X hXd hXe hmax p profile
    entryR entryS cfg.zeta z rho sigma ell hR hS {p, profile.y} {profile.e, g}
    {profile.d, profile.beta} Finset.card_le_two Finset.card_le_two Finset.card_le_two
    hPcore hspokeCore hBcore hellcore hpart hdisjoint hprivateR
    (hgainR.le.trans (individual_le_pair_left v hnonneg profile.a rho ell))
    cfg.gain_p.le hgainZ.le (fork_b_pair_gain v hnonneg X p profile hPb).le
    (fun f hf => (hcoreC f hf).trans hSigmaHigh.le) (hRhoLow.le.trans hSigmaHigh.le)
    left right pathR pathS hedgeR
    (simple_path_avoids_distinct_source pathR cfg.source_a hra)
    (simple_path_avoids_distinct_source pathS cfg.source_a hsa)
    (simple_path_avoids_distinct_source pathR cfg.source_b hrb)
    (simple_path_avoids_distinct_source pathS cfg.source_b hsb)
    (simple_path_avoids_unreachable pathR cfg.not_c_zeta)
    (simple_path_avoids_unreachable pathS hnotCz) hpaths)

/-- Complete exhaustion of the preferred complementary-cross case. The
nine-good transfer excludes every non-a spoke preference, after which the
actual source-triple/private-pair comparison completes the allocation. -/
theorem fork_preferred_cross_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hcFav : v profile.c profile.e < v profile.c profile.d)
    (hH : ∃ i, value v i (X i) < value v i {profile.alpha, profile.y}) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_contra hnone
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hacc, hdom⟩ := fork_common_dominance_from_c v hv hgeneric X hXd hXe hmax p
    profile cfg hnone hcFav
  obtain ⟨hTc, hPc, hec⟩ := hdom profile.c (Or.inr (Or.inr rfl))
  have hPb := (hdom profile.b (Or.inr (Or.inl rfl))).2.1
  have hSpokes : ∀ i, i ≠ profile.a → ∀ g ∈ X profile.a,
      value v i {profile.e, g} ≤ value v i (X i) := by
    intro i hia g hg
    apply le_of_not_gt
    intro hgain
    exact fork_non_a_spoke_impossible v hv X hXd hXe hmax p profile cfg hnone hacc
      hTc hPc hec hPb hH g hg i hia hgain
  have hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c profile.d :=
    dominant_menu_item_bounds_inventory v hnonneg profile.c profile.forkTriple
      {p, profile.y} profile.core profile.d profile.e
      (by simpa only [profile.bundle_c] using profile.fork_partition) hTc.le hPc.le hec.le
  have hAvalueC : value v profile.c (X profile.a) ≤ v profile.c profile.d :=
    (value_mono v hnonneg profile.c
      (Finset.subset_union_left : X profile.a ⊆ profile.forkTriple)).trans hTc.le
  obtain ⟨rz, hrz⟩ := cfg.zeta_singleton
  have hzeta := singleton_has_envier v hv X hXd hXe hmax p profile.free cfg.zeta rz hrz
  obtain ⟨entry, rho, hentry, hgainR, hprivate, hentryZeta, _⟩ :=
    private_entry_in_three_pair_profile v hv X hXd hXe hmax p profile cfg.source_a cfg.source_b
      cfg.zeta hzeta cfg.not_b_zeta cfg.not_c_zeta
  have hedge : Envy v X profile.a entry := by simpa [Envy, hentry] using hgainR
  have haEntry : Relation.ReflTransGen (Envy v X) profile.a entry :=
    Relation.ReflTransGen.head hedge Relation.ReflTransGen.refl
  have hrhoLow := fork_all_private_entries_low v hv X hXd hXe hmax p profile cfg hnone
    hacc hTc hPc hec entry rho hentry haEntry hentryZeta
  exact hnone (private_source_final_comparison v hv X hXd hXe hmax p profile
    cfg.source_a cfg.source_b entry cfg.zeta rho hentry hprivate hgainR hentryZeta
    cfg.gain_p cfg.not_c_zeta hSpokes hcoreC hAvalueC hrhoLow.le
    (fork_b_pair_gain v hnonneg X p profile hPb).le)

theorem fork_menu_completion_with_c_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile)
    (hcFav : v profile.c profile.e < v profile.c profile.d) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  by_cases hH : ∃ i, value v i (X i) < value v i {profile.alpha, profile.y}
  · exact fork_preferred_cross_completion v hv hgeneric X hXd hXe hmax p profile cfg hcFav hH
  · have hbound : ∀ i, value v i {profile.alpha, profile.y} ≤ value v i (X i) := by
      intro i
      exact le_of_not_gt (fun h => hH ⟨i, h⟩)
    exact fork_unenvied_cross_completion v hv hgeneric X hXd hXe hmax p profile cfg hcFav hbound

/-- The full opposing-path fork lemma. All menu exits, private-entry
transfers, crossed-pair cases and final source comparisons are discharged.
The third pair owner is not assumed to be a source. -/
theorem fork_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (cfg : ForkConfiguration v X p profile) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  rcases lt_or_gt_of_ne
      (generic_individual_values_ne v hgeneric profile.c profile.d profile.e profile.pair_c_ne)
      with hother | hfavourite
  · exact fork_menu_completion_with_c_favourite v hv hgeneric X hXd hXe hmax p
      profile.swapWithinC cfg.swapWithinC hother
  · exact fork_menu_completion_with_c_favourite v hv hgeneric X hXd hXe hmax p
      profile cfg hfavourite

end EFXExcessFour

#print axioms EFXExcessFour.fork_common_dominance_from_c
#print axioms EFXExcessFour.ForkConfiguration.swapABOfUnenviedCross
#print axioms EFXExcessFour.fork_unenvied_cross_completion
#print axioms EFXExcessFour.private_entry_high_of_opposing_pairs
#print axioms EFXExcessFour.fork_cross_witness_not_c_reached
#print axioms EFXExcessFour.fork_private_spoke_partition
#print axioms EFXExcessFour.fork_opposing_pair_for_spoke
#print axioms EFXExcessFour.fork_non_a_spoke_impossible
#print axioms EFXExcessFour.fork_preferred_cross_completion
#print axioms EFXExcessFour.fork_menu_completion
