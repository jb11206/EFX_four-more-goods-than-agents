module

public import EFXExcessFour.SourceDisplacements
public import EFXExcessFour.ForkCompletion

/-! # A source gain protects one directly reassigned source row -/

@[expose] public section

namespace EFXExcessFour

/-- If a precedes b, the strict gain at the start of an improving a-path
protects b's possible loss. The fixed c assignment need only be nonlosing. -/
theorem origin_protected_path_menu_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (hgainA : value v w (X w) < value v w A)
    (haccB : AcceptsThree v profile.b B A B C)
    (hfloorC : value v profile.c (X profile.c) ≤ value v profile.c C)
    (hab : profile.a < profile.b) : False := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hw
  have hbL := simple_path_avoids_distinct_source pa hb profile.ab
  have hcL := simple_path_avoids_distinct_source pa hc profile.ac
  have hbcPaths : ∀ i, i ∈ [profile.b] → i ∈ [profile.c] → False := by
    intro i hiB hiC
    exact profile.bc ((List.mem_singleton.mp hiB).symm.trans (List.mem_singleton.mp hiC))
  apply three_path_menu_priority_contradiction v hv X hXd hXe hmax p profile
    w profile.b profile.c left [profile.b] [profile.c] pa (.single _) (.single _)
    (fun i hi hiB => hbL ((List.mem_singleton.mp hiB) ▸ hi))
    (fun i hi hiC => hcL ((List.mem_singleton.mp hiC) ▸ hi)) hbcPaths
    A B C hAB hAC hBC hsubset hA hB hC
    (accepts_three_of_old_floor v _ A B C A hA hB hC w hgainA.le) haccB
    (accepts_three_of_old_floor v _ A B C C hA hB hC profile.c hfloorC)
    profile.a (fun _ => hgainA.le) (fun h => ((not_lt_of_ge hab.le) h).elim)
    (fun _ => hfloorC)
  by_cases haw : profile.a = w
  · exact Or.inl ⟨haw, hgainA⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pa.start_mem, haw⟩)))

/-- An improving full a-path and a strict direct gain at c exclude a
single possible loss at b whenever a or c precedes b. The gain at a is
derived even when it is an internal path row. -/
theorem source_protected_path_menu_contradiction
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hb : ∀ i, ¬ Envy v X i profile.b) (hc : ∀ i, ¬ Envy v X i profile.c)
    (w : Fin n) (hw : Relation.ReflTransGen (Envy v X) profile.a w)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (hgainA : value v w (X w) < value v w A)
    (haccB : AcceptsThree v profile.b B A B C)
    (hgainC : value v profile.c (X profile.c) < value v profile.c C)
    (hpriority : profile.a < profile.b ∨ profile.c < profile.b) : False := by
  obtain ⟨left, pa⟩ := exists_simple_directed_path (Envy v X) hw
  have hbL := simple_path_avoids_distinct_source pa hb profile.ab
  have hcL := simple_path_avoids_distinct_source pa hc profile.ac
  have habPaths : ∀ i, i ∈ left → i ∈ [profile.b] → False :=
    fun i hi hiB => hbL ((List.mem_singleton.mp hiB) ▸ hi)
  have hacPaths : ∀ i, i ∈ left → i ∈ [profile.c] → False :=
    fun i hi hiC => hcL ((List.mem_singleton.mp hiC) ▸ hi)
  have hbcPaths : ∀ i, i ∈ [profile.b] → i ∈ [profile.c] → False := by
    intro i hiB hiC
    exact profile.bc ((List.mem_singleton.mp hiB).symm.trans (List.mem_singleton.mp hiC))
  have haccA := accepts_three_of_old_floor v _ A B C A hA hB hC w hgainA.le
  have haccC := accepts_three_of_old_floor v _ A B C C hA hB hC profile.c hgainC.le
  rcases hpriority with hab | hcb
  · apply three_path_menu_priority_contradiction v hv X hXd hXe hmax p profile
      w profile.b profile.c left [profile.b] [profile.c] pa (.single _) (.single _)
      habPaths hacPaths hbcPaths A B C hAB hAC hBC hsubset hA hB hC haccA haccB haccC
      profile.a (fun _ => hgainA.le) (fun h => ((not_lt_of_ge hab.le) h).elim)
      (fun _ => hgainC.le)
    by_cases haw : profile.a = w
    · exact Or.inl ⟨haw, hgainA⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pa.start_mem, haw⟩)))
  · apply three_path_menu_priority_contradiction v hv X hXd hXe hmax p profile
      w profile.b profile.c left [profile.b] [profile.c] pa (.single _) (.single _)
      habPaths hacPaths hbcPaths A B C hAB hAC hBC hsubset hA hB hC haccA haccB haccC
      profile.c (fun _ => hgainA.le) (fun h => ((not_lt_of_ge hcb.le) h).elim)
      (fun _ => hgainC.le)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hgainC⟩))

end EFXExcessFour

#print axioms EFXExcessFour.source_protected_path_menu_contradiction
#print axioms EFXExcessFour.origin_protected_path_menu_contradiction
