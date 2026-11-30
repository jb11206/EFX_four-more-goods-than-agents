module

public import EFXExcessFour.SingleTarget

/-!
# Actual path exchanges used by the nondead anchor

These wrappers choose simple paths from the stated old reachability facts.
All menu safety, disjointness, and priority comparisons are supplied for the
actual new bundles; the allocation itself is built by the path constructor.
-/

@[expose] public section

namespace EFXExcessFour

theorem reachable_three_core_menu_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ra rb rc : Fin n)
    (ha : Relation.ReflTransGen (Envy v X) profile.a ra)
    (hb : Relation.ReflTransGen (Envy v X) profile.b rb)
    (hc : Relation.ReflTransGen (Envy v X) profile.c rc)
    (hab : (¬ Relation.ReflTransGen (Envy v X) profile.b ra) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.a rb))
    (hac : (¬ Relation.ReflTransGen (Envy v X) profile.c ra) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.a rc))
    (hbc : (¬ Relation.ReflTransGen (Envy v X) profile.c rb) ∨
      (¬ Relation.ReflTransGen (Envy v X) profile.b rc))
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAK : A ⊆ profile.core) (hBK : B ⊆ profile.core) (hCK : C ⊆ profile.core)
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2) (hCc : C.card ≤ 2)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (gain : Fin n)
    (hpriorA : ra < gain → value v ra (X ra) ≤ value v ra A)
    (hpriorB : rb < gain → value v rb (X rb) ≤ value v rb B)
    (hpriorC : rc < gain → value v rc (X rc) ≤ value v rc C)
    (hgain : (gain = ra ∧ value v ra (X ra) < value v ra A) ∨
      (gain = rb ∧ value v rb (X rb) < value v rb B) ∨
      (gain = rc ∧ value v rc (X rc) < value v rc C)) : False := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) ha
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hb
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hc
  have hab' : ∀ i, i ∈ left → i ∈ middle → False := by
    rcases hab with h | h
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pb pa h i hj hi
    · exact simple_paths_disjoint_of_unreachable pa pb h
  have hac' : ∀ i, i ∈ left → i ∈ right → False := by
    rcases hac with h | h
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pc pa h i hj hi
    · exact simple_paths_disjoint_of_unreachable pa pc h
  have hbc' : ∀ i, i ∈ middle → i ∈ right → False := by
    rcases hbc with h | h
    · exact fun i hi hj => simple_paths_disjoint_of_unreachable pc pb h i hj hi
    · exact simple_paths_disjoint_of_unreachable pb pc h
  have hstock : A ∪ B ∪ C ⊆ profile.core :=
    Finset.union_subset (Finset.union_subset hAK hBK) hCK
  apply three_path_menu_priority_contradiction v (positive_nonnegative v hv) X hXd hXe hmax
    p profile ra rb rc left middle right pa pb pc hab' hac' hbc' A B C hAB hAC hBC
    hstock (profile.core_small_safe v hv hXd hXe hmax A hAc hAK)
    (profile.core_small_safe v hv hXd hXe hmax B hBc hBK)
    (profile.core_small_safe v hv hXd hXe hmax C hCc hCK)
    haccA haccB haccC gain hpriorA hpriorB hpriorC
  rcases hgain with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- Two independent old paths, one gaining endpoint, and one endpoint whose
actual bundle covers all core tails. The third source retains its old pair. -/
theorem active_two_path_exceptional_row_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (q w : Fin n)
    (hq : Relation.ReflTransGen (Envy v X) profile.a q)
    (hw : Relation.ReflTransGen (Envy v X) profile.b w)
    (hnotBq : ¬ Relation.ReflTransGen (Envy v X) profile.b q) (hbefore : q < w)
    (A B : Finset Good) (hAB : Disjoint A B)
    (hAC : Disjoint A (X profile.c)) (hBC : Disjoint B (X profile.c))
    (hAK : A ⊆ profile.core) (hBK : B ⊆ profile.core)
    (hAc : A.card ≤ 2) (hBc : B.card ≤ 2)
    (hgain : value v q (X q) < value v q A)
    (hcover : ∀ g ∈ profile.core, v w g ≤ value v w B) : False := by
  have hnonneg := positive_nonnegative v hv
  have hCc : (X profile.c).card ≤ 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  have hsafeA := profile.core_small_safe v hv hXd hXe hmax A hAc hAK
  have hsafeB := profile.core_small_safe v hv hXd hXe hmax B hBc hBK
  have hsafeC := old_bundle_safe v X hXe profile.c
  have hnotAc : ¬ Relation.ReflTransGen (Envy v X) profile.a profile.c :=
    fun h => profile.ac (source_reachable_eq profile.c hcSource h)
  have hnotBc : ¬ Relation.ReflTransGen (Envy v X) profile.b profile.c :=
    fun h => profile.bc (source_reachable_eq profile.c hcSource h)
  exact reachable_three_core_menu_contradiction v hv X hXd hXe hmax p profile
    q w profile.c hq hw Relation.ReflTransGen.refl (Or.inl hnotBq)
    (Or.inr hnotAc) (Or.inr hnotBc) A B (X profile.c) hAB hAC hBC
    hAK hBK profile.pair_c_subset_core hAc hBc hCc
    (accepts_three_of_old_floor v _ A B (X profile.c) A hsafeA hsafeB hsafeC q hgain.le)
    (accepts_three_of_core_coverage v hnonneg w profile.core B A B (X profile.c)
      hcover hAc hBc hCc hAK hBK profile.pair_c_subset_core)
    (accepts_three_of_old_floor v _ A B (X profile.c) (X profile.c)
      hsafeA hsafeB hsafeC profile.c le_rfl)
    q (fun _ => hgain.le) (fun h => (lt_asymm hbefore h).elim)
    (fun _ => le_rfl) (Or.inl ⟨rfl, hgain⟩)

end EFXExcessFour

#print axioms EFXExcessFour.reachable_three_core_menu_contradiction
#print axioms EFXExcessFour.active_two_path_exceptional_row_contradiction
