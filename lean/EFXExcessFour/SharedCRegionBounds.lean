module

public import EFXExcessFour.SharedGuardBounds

/-! The opposite private active target excludes every A/e pair in the c region. -/

@[expose] public section

namespace EFXExcessFour

theorem shared_c_a_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i)
    (z : Good) (hzA : z ∈ X profile.a) : value v i {z, profile.e} ≤ value v i (X i) := by
  have hsub : ({z, profile.e} : Finset Good) ⊆ X profile.c ∪ X profile.a := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hgz | hge
    · subst g
      exact Finset.mem_union_right _ hzA
    · have heq := Finset.mem_singleton.mp hge
      subst g
      exact Finset.mem_union_left _ (by simp [profile.bundle_c])
  have hdz : profile.d ≠ z := by
    intro heq
    exact Finset.disjoint_left.mp (hXd profile.ac) (heq.symm ▸ hzA)
      (show profile.d ∈ X profile.c by simp [profile.bundle_c])
  have hnotD : profile.d ∉ ({z, profile.e} : Finset Good) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hdz profile.pair_c_ne
  exact regional_residual_pair_bound_without_third_source v hv X hXd hXe hmax p
    profile.rotate.rotate data.s data.a_reaches_holder profile.d (by
      change profile.d ∈ X profile.c
      simp [profile.bundle_c]) data.gain_s i hi {z, profile.e} hsub Finset.card_le_two hnotD

theorem shared_c_x_e_bound
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (i : Fin n) (hi : Relation.ReflTransGen (Envy v X) profile.c i) :
    value v i {profile.x, profile.e} ≤ value v i (X i) :=
  shared_c_a_e_bound v hv X hXd hXe hmax p profile data i hi profile.x (by simp [profile.bundle_a])

end EFXExcessFour

#print axioms EFXExcessFour.shared_c_x_e_bound
