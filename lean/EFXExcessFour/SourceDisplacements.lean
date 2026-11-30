module

public import EFXExcessFour.MultiPathMenus

/-!
# An old path with two direct source assignments

All nonterminal path rows improve. The two direct sources may lose if the
specified priority comparison protects each such loss; their actual menu
acceptance is still checked independently of that priority comparison.
-/

@[expose] public section

namespace EFXExcessFour

theorem one_path_menu_priority_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (hactive : value v w (X w) < value v w A)
    (haccB : AcceptsThree v profile.b B A B C)
    (haccC : AcceptsThree v profile.c C A B C)
    (hpriorB : profile.b < w → value v profile.b (X profile.b) ≤ value v profile.b B)
    (hpriorC : profile.c < w → value v profile.c (X profile.c) ≤ value v profile.c C) :
    False := by
  obtain ⟨left, path⟩ := exists_simple_directed_path (Envy v X) hw
  have hbLeft : profile.b ∉ left := by
    intro hb
    exact profile.ab (source_reachable_eq profile.b hbSource (path.reaches_mem _ hb))
  have hcLeft : profile.c ∉ left := by
    intro hc
    exact profile.ac (source_reachable_eq profile.c hcSource (path.reaches_mem _ hc))
  apply three_path_menu_priority_contradiction v hv X hXd hXe hmax p profile
    w profile.b profile.c left [profile.b] [profile.c] path
    (SimpleDirectedPath.single profile.b) (SimpleDirectedPath.single profile.c)
    _ _ _ A B C hAB hAC hBC hsubset hA hB hC
    (accepts_three_of_old_floor v _ A B C A hA hB hC w hactive.le)
    haccB haccC w (fun _ => hactive.le) hpriorB hpriorC (Or.inl ⟨rfl, hactive⟩)
  · intro z hzLeft hzB
    exact hbLeft ((List.mem_singleton.mp hzB) ▸ hzLeft)
  · intro z hzLeft hzC
    exact hcLeft ((List.mem_singleton.mp hzC) ▸ hzLeft)
  · intro z hzB hzC
    exact profile.bc ((List.mem_singleton.mp hzB).symm.trans (List.mem_singleton.mp hzC))

end EFXExcessFour

#print axioms EFXExcessFour.one_path_menu_priority_contradiction
