module

public import EFXExcessFour.Terminal
public import EFXExcessFour.OpposingPaths

/-!
# Naming the counted terminal profile

The seven distinct physical goods and three distinct pair owners are chosen
from the actual cardinality conclusions. No source property of the third
pair owner is assumed in this construction.
-/

@[expose] public section

namespace EFXExcessFour

theorem goods_ne_of_distinct_bundles {Agent Good : Type*} [DecidableEq Good]
    (X : Allocation Agent Good) (hXd : DisjointBundles X)
    {i j : Agent} (hij : i ≠ j) {g h : Good} (hg : g ∈ X i) (hh : h ∈ X j) :
    g ≠ h := by
  intro hgh
  subst h
  exact Finset.disjoint_left.mp (hXd hij) hg hh

/-- The terminal counts provide all names and physical distinctness fields
of a three-pair profile. -/
theorem named_profile_of_terminal_counts {n : ℕ} {Good : Type*}
    [Fintype Good] [DecidableEq Good]
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (hpoolcard : (pool X).card = 1)
    (hownerCard : (nonsingletonOwners X).card = 3)
    (hsizes : ∀ i, (X i).card = 1 ∨ (X i).card = 2) :
    ∃ p, Nonempty (ThreePairProfile X p) := by
  classical
  obtain ⟨p, hpool⟩ := Finset.card_eq_one.mp hpoolcard
  have hp : Free X p := (mem_pool X p).mp (by simp [hpool])
  obtain ⟨a, b, c, hab, hac, hbc, howners⟩ := Finset.card_eq_three.mp hownerCard
  have hcard (i : Fin n) (hi : i ∈ ({a, b, c} : Finset (Fin n))) :
      (X i).card = 2 := by
    have hnsi : i ∈ nonsingletonOwners X := by simpa only [howners] using hi
    have hlarge := (mem_nonsingletonOwners X i).mp hnsi
    rcases hsizes i with hone | htwo
    · omega
    · exact htwo
  obtain ⟨x, alpha, hxa, hXa⟩ := Finset.card_eq_two.mp (hcard a (by simp))
  obtain ⟨y, beta, hyb, hXb⟩ := Finset.card_eq_two.mp (hcard b (by simp))
  obtain ⟨d, e, hde, hXc⟩ := Finset.card_eq_two.mp (hcard c (by simp))
  have hpne (i : Fin n) (g : Good) (hg : g ∈ X i) : p ≠ g := by
    intro heq
    subst g
    exact hp i hg
  have hpx := hpne a x (by simp [hXa])
  have hpa := hpne a alpha (by simp [hXa])
  have hpy := hpne b y (by simp [hXb])
  have hpb := hpne b beta (by simp [hXb])
  have hpd := hpne c d (by simp [hXc])
  have hpe := hpne c e (by simp [hXc])
  have hxy : x ≠ y := goods_ne_of_distinct_bundles X hXd hab
    (by simp [hXa]) (by simp [hXb])
  have hxb : x ≠ beta := goods_ne_of_distinct_bundles X hXd hab
    (by simp [hXa]) (by simp [hXb])
  have hxd : x ≠ d := goods_ne_of_distinct_bundles X hXd hac
    (by simp [hXa]) (by simp [hXc])
  have hxe : x ≠ e := goods_ne_of_distinct_bundles X hXd hac
    (by simp [hXa]) (by simp [hXc])
  have hay : alpha ≠ y := goods_ne_of_distinct_bundles X hXd hab
    (by simp [hXa]) (by simp [hXb])
  have habeta : alpha ≠ beta := goods_ne_of_distinct_bundles X hXd hab
    (by simp [hXa]) (by simp [hXb])
  have had : alpha ≠ d := goods_ne_of_distinct_bundles X hXd hac
    (by simp [hXa]) (by simp [hXc])
  have hae : alpha ≠ e := goods_ne_of_distinct_bundles X hXd hac
    (by simp [hXa]) (by simp [hXc])
  have hyd : y ≠ d := goods_ne_of_distinct_bundles X hXd hbc
    (by simp [hXb]) (by simp [hXc])
  have hye : y ≠ e := goods_ne_of_distinct_bundles X hXd hbc
    (by simp [hXb]) (by simp [hXc])
  have hbd : beta ≠ d := goods_ne_of_distinct_bundles X hXd hbc
    (by simp [hXb]) (by simp [hXc])
  have hbe : beta ≠ e := goods_ne_of_distinct_bundles X hXd hbc
    (by simp [hXb]) (by simp [hXc])
  have hdistinct : [p, x, alpha, y, beta, d, e].Nodup := by
    simp [List.nodup_cons, hpx, hpa, hpy, hpb, hpd, hpe, hxa, hxy, hxb, hxd, hxe,
      hay, habeta, had, hae, hyb, hyd, hye, hbd, hbe, hde]
  refine ⟨p, ⟨{
    a := a, b := b, c := c, ab := hab, ac := hac, bc := hbc,
    x := x, alpha := alpha, y := y, beta := beta, d := d, e := e,
    distinct := hdistinct, bundle_a := hXa, bundle_b := hXb, bundle_c := hXc,
    singletons := ?_, free_iff := ?_ }⟩⟩
  · intro i hia hib hic
    have hnot : i ∉ nonsingletonOwners X := by simp [howners, hia, hib, hic]
    have hsmall : ¬ 2 ≤ (X i).card := by simpa only [mem_nonsingletonOwners] using hnot
    apply Finset.card_eq_one.mp
    rcases hsizes i with hone | htwo
    · exact hone
    · omega
  · intro g
    rw [← mem_pool X g, hpool, Finset.mem_singleton]

/-- The actual positive generic maximal allocation has a named terminal
profile as soon as it is incomplete. -/
theorem positive_generic_named_terminal_profile {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation (Fin n) (Fin (n + 4))) (hv : Positive v) (hgen : Generic v)
    (X : Allocation (Fin n) (Fin (n + 4)))
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hinc : ¬ Complete X) : ∃ p, Nonempty (ThreePairProfile X p) := by
  obtain ⟨hpool, howners, hsizes⟩ :=
    positive_generic_terminal_profile hn v hv hgen X hXd hXe hmax hinc
  exact named_profile_of_terminal_counts X hXd hpool howners hsizes

namespace ThreePairProfile

/-- All old sources are among the three pair owners, even before the third
pair owner has itself been proved to be a source. -/
theorem source_eq_one_of {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (s : Fin n) (hs : ∀ i, ¬ Envy v X i s) :
    s = profile.a ∨ s = profile.b ∨ s = profile.c := by
  by_cases hsa : s = profile.a
  · exact Or.inl hsa
  · by_cases hsb : s = profile.b
    · exact Or.inr (Or.inl hsb)
    · by_cases hsc : s = profile.c
      · exact Or.inr (Or.inr hsc)
      · have hlarge := source_has_at_least_two_goods v hv X hXd hXe hmax p profile.free s hs
        obtain ⟨g, hsg⟩ := profile.singletons s hsa hsb hsc
        have hone : (X s).card = 1 := by simp [hsg]
        omega

/-- Every old vertex is reached from one of the three actual pair owners. -/
theorem region_cover {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (i : Fin n) :
    Relation.ReflTransGen (Envy v X) profile.a i ∨
    Relation.ReflTransGen (Envy v X) profile.b i ∨
    Relation.ReflTransGen (Envy v X) profile.c i := by
  obtain ⟨s, hs, hpath⟩ := maximal_source_ancestor v X hXd hXe hmax i
  rcases source_eq_one_of v hv X hXd hXe hmax p profile s hs with hsa | hsb | hsc
  · exact Or.inl (hsa ▸ hpath)
  · exact Or.inr (Or.inl (hsb ▸ hpath))
  · exact Or.inr (Or.inr (hsc ▸ hpath))

end ThreePairProfile

end EFXExcessFour

#print axioms EFXExcessFour.positive_generic_named_terminal_profile
#print axioms EFXExcessFour.ThreePairProfile.region_cover
