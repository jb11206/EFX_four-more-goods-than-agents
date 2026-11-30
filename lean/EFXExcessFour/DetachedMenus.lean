module

public import EFXExcessFour.PrivateInitialEntries

/-!
# Physical menus on two detached old suffixes

The three source rows are fixed outside both suffixes. Their old pairs,
the unique pool good, and the two actual released singleton labels form
the nine-good inventory. No former anchor allocation is retained.
-/

@[expose] public section

namespace EFXExcessFour

private theorem detached_inventory_identity {Good : Type*} [DecidableEq Good]
    (A B C : Finset Good) (p r h : Good) :
    {p} ∪ (A ∪ B ∪ C ∪ {r} ∪ {h}) = (A ∪ B ∪ C ∪ {p}) ∪ {r, h} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

set_option maxHeartbeats 800000 in
/-- Two actual disjoint detached paths realize five exceptional menu
rows. Old utility floors are retained everywhere else; internal path rows
strictly improve. All possible utility losses are tested at their actual
assigned menu blocks. -/
theorem two_detached_suffix_menu
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (entryR entryH s j : Fin n) (r h : Good)
    (hR : X entryR = {r}) (hH : X entryH = {h})
    (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) entryR s left)
    (ph : SimpleDirectedPath (Envy v X) entryH j right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (A B C P Q : Finset Good)
    (hstock : ∀ k : Fin 5, (![A, B, C, P, Q] k) ⊆ profile.core ∪ {r, h})
    (hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![A, B, C, P, Q] k) (![A, B, C, P, Q] l))
    (hsafe : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ s → i ≠ j →
      ∀ k : Fin 5, ∀ g ∈ (![A, B, C, P, Q] k),
        value v i ((![A, B, C, P, Q] k).erase g) ≤ value v i (X i))
    (haccept : ∀ k : Fin 5,
      AcceptsIndexed v (![profile.a, profile.b, profile.c, s, j] k)
        (![A, B, C, P, Q] k) ![A, B, C, P, Q]) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (A ∪ B ∪ C ∪ P ∪ Q = profile.core ∪ {r, h} → Complete Y) ∧
      Y profile.a = A ∧ Y profile.b = B ∧ Y profile.c = C ∧ Y s = P ∧ Y j = Q ∧
      (∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ s → i ≠ j →
        value v i (X i) ≤ value v i (Y i)) ∧
      (∀ i, i ∈ left → i ≠ s → value v i (X i) < value v i (Y i)) ∧
      (∀ i, i ∈ right → i ≠ j → value v i (X i) < value v i (Y i)) := by
  classical
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct entryR r hR
  obtain ⟨hha, hhb, hhc⟩ := profile.singleton_owner_distinct entryH h hH
  have haL := simple_path_avoids_distinct_source pr haSource hra
  have hbL := simple_path_avoids_distinct_source pr hbSource hrb
  have hcL := simple_path_avoids_distinct_source pr hcSource hrc
  have haR := simple_path_avoids_distinct_source ph haSource hha
  have hbR := simple_path_avoids_distinct_source ph hbSource hhb
  have hcR := simple_path_avoids_distinct_source ph hcSource hhc
  have hsa : s ≠ profile.a := fun heq => haL (heq ▸ pr.finish_mem)
  have hsb : s ≠ profile.b := fun heq => hbL (heq ▸ pr.finish_mem)
  have hsc : s ≠ profile.c := fun heq => hcL (heq ▸ pr.finish_mem)
  have hja : j ≠ profile.a := fun heq => haR (heq ▸ ph.finish_mem)
  have hjb : j ≠ profile.b := fun heq => hbR (heq ▸ ph.finish_mem)
  have hjc : j ≠ profile.c := fun heq => hcR (heq ▸ ph.finish_mem)
  have hsj : s ≠ j := by
    intro heq
    exact hpaths j (heq ▸ pr.finish_mem) ph.finish_mem
  obtain ⟨perm, hps, hpj, hedgeL, hedgeR, hfix⟩ := disjoint_path_permutation pr ph hpaths
  have hpa : perm profile.a = profile.a := hfix profile.a haL haR
  have hpb : perm profile.b = profile.b := hfix profile.b hbL hbR
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcR
  let slot : Fin 5 → Fin n := ![profile.a, profile.b, profile.c, s, j]
  let blocks : Fin 5 → Finset Good := ![A, B, C, P, Q]
  have hslot : Function.Injective slot := by
    intro k l hkl
    have hab := profile.ab
    have hac := profile.ac
    have hbc := profile.bc
    fin_cases k <;> fin_cases l <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {r, h} := by
    rw [releasedGoods_indexed, biUnion_fin_five]
    change pool X ∪ (X (perm profile.a) ∪ X (perm profile.b) ∪ X (perm profile.c) ∪
      X (perm s) ∪ X (perm j)) = _
    rw [hpa, hpb, hpc, hps, hpj, hR, hH, profile.pool_eq, profile.core_eq_old_pairs]
    exact detached_inventory_identity (X profile.a) (X profile.b) (X profile.c) p r h
  have hreleased : ∀ t, t = profile.a ∨ t = profile.b ∨ t = profile.c →
      ∃ k, perm (slot k) = t := by
    intro t ht
    rcases ht with hta | htb | htc
    · exact ⟨0, hpa.trans hta.symm⟩
    · exact ⟨1, hpb.trans htb.symm⟩
    · exact ⟨2, hpc.trans htc.symm⟩
  have hfloor : ∀ i, (¬ ∃ k, slot k = i) → value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hi
    have his : i ≠ s := fun heq => hi ⟨3, heq.symm⟩
    have hij : i ≠ j := fun heq => hi ⟨4, heq.symm⟩
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL his).le
    · by_cases hiR : i ∈ right
      · exact (hedgeR i hiR hij).le
      · rw [hfix i hiL hiR]
  have hsafe' : ∀ i, (¬ ∃ k, slot k = i) → ∀ k g, g ∈ blocks k →
      value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i hi
    exact hsafe i (fun heq => hi ⟨0, heq.symm⟩) (fun heq => hi ⟨1, heq.symm⟩)
      (fun heq => hi ⟨2, heq.symm⟩) (fun heq => hi ⟨3, heq.symm⟩)
      (fun heq => hi ⟨4, heq.symm⟩)
  obtain ⟨Y, hYd, hYe, hcomplete, hrows, hretained⟩ :=
    indexed_menu_reassignment_with_exceptions v hv X hXd p profile perm slot hslot
      (profile.core ∪ {r, h}) hinventory blocks hstock hdisjoint hreleased hsafe' haccept hfloor
  have hnotSlot (i : Fin n) (hia : i ≠ profile.a) (hib : i ≠ profile.b)
      (hic : i ≠ profile.c) (his : i ≠ s) (hij : i ≠ j) : ¬ ∃ k, slot k = i := by
    rintro ⟨k, hk⟩
    fin_cases k
    · exact hia hk.symm
    · exact hib hk.symm
    · exact hic hk.symm
    · exact his hk.symm
    · exact hij hk.symm
  refine ⟨Y, hYd, hYe, ?_, hrows 0, hrows 1, hrows 2, hrows 3, hrows 4, ?_, ?_, ?_⟩
  · intro hpart
    apply hcomplete
    rw [biUnion_fin_five]
    change profile.core ∪ {r, h} ⊆ A ∪ B ∪ C ∪ P ∪ Q
    exact hpart.symm.le
  · intro i hia hib hic his hij
    have hi := hnotSlot i hia hib hic his hij
    rw [hretained i hi]
    exact hfloor i hi
  · intro i hiL his
    have hia : i ≠ profile.a := fun heq => haL (heq ▸ hiL)
    have hib : i ≠ profile.b := fun heq => hbL (heq ▸ hiL)
    have hic : i ≠ profile.c := fun heq => hcL (heq ▸ hiL)
    have hij : i ≠ j := fun heq => hpaths j (heq ▸ hiL) ph.finish_mem
    rw [hretained i (hnotSlot i hia hib hic his hij)]
    exact hedgeL i hiL his
  · intro i hiR hij
    have hia : i ≠ profile.a := fun heq => haR (heq ▸ hiR)
    have hib : i ≠ profile.b := fun heq => hbR (heq ▸ hiR)
    have hic : i ≠ profile.c := fun heq => hcR (heq ▸ hiR)
    have his : i ≠ s := fun heq => hpaths s pr.finish_mem (heq ▸ hiR)
    rw [hretained i (hnotSlot i hia hib hic his hij)]
    exact hedgeR i hiR hij

theorem two_detached_small_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (entryR entryH s j : Fin n) (r h : Good)
    (hR : X entryR = {r}) (hH : X entryH = {h})
    (left right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) entryR s left)
    (ph : SimpleDirectedPath (Envy v X) entryH j right)
    (hpaths : ∀ i, i ∈ left → i ∈ right → False)
    (A B C P Q tails : Finset Good)
    (hpartition : A ∪ B ∪ C ∪ P ∪ Q = profile.core ∪ {r, h})
    (hdisjoint : ∀ k l : Fin 5, k ≠ l →
      Disjoint (![A, B, C, P, Q] k) (![A, B, C, P, Q] l))
    (hshape : ∀ k : Fin 5, (∃ g, (![A, B, C, P, Q] k) = {g}) ∨
      (![A, B, C, P, Q] k).card ≤ 2 ∧ (![A, B, C, P, Q] k) ⊆ tails)
    (hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ s → i ≠ j →
      ∀ g ∈ tails, v i g ≤ value v i (X i))
    (hcover : ∀ k : Fin 5, ∀ g ∈ tails,
      v (![profile.a, profile.b, profile.c, s, j] k) g ≤
        value v (![profile.a, profile.b, profile.c, s, j] k) (![A, B, C, P, Q] k)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  let blocks : Fin 5 → Finset Good := ![A, B, C, P, Q]
  have hstock : ∀ k, blocks k ⊆ profile.core ∪ {r, h} := by
    have hcover' : Finset.univ.biUnion blocks = profile.core ∪ {r, h} := by
      rw [biUnion_fin_five]
      exact hpartition
    intro k g hg
    rw [← hcover']
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hg⟩
  have hsafe : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c → i ≠ s → i ≠ j →
      ∀ k : Fin 5, ∀ g ∈ blocks k, value v i ((blocks k).erase g) ≤ value v i (X i) := by
    intro i hia hib hic his hij
    exact accepts_indexed_of_small_tails v hv blocks tails hshape i (X i)
      (hremaining i hia hib hic his hij)
  have haccept : ∀ k : Fin 5,
      AcceptsIndexed v (![profile.a, profile.b, profile.c, s, j] k) (blocks k) blocks := by
    intro k
    exact accepts_indexed_of_small_tails v hv blocks tails hshape
      (![profile.a, profile.b, profile.c, s, j] k) (blocks k) (hcover k)
  obtain ⟨Y, hYd, hYe, hcomplete, _⟩ := two_detached_suffix_menu v hv X hXd p profile
    haSource hbSource hcSource entryR entryH s j r h hR hH left right pr ph hpaths
    A B C P Q hstock hdisjoint hsafe haccept
  exact ⟨Y, hYd, hcomplete hpartition, hYe⟩

end EFXExcessFour

#print axioms EFXExcessFour.two_detached_suffix_menu
#print axioms EFXExcessFour.two_detached_small_menu_completion
