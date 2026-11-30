module

public import EFXExcessFour.SharedGuardBounds

/-! Complete small-block menus on three disjoint old singleton suffixes. -/

@[expose] public section

namespace EFXExcessFour

theorem biUnion_fin_six {Good : Type*} [DecidableEq Good] (f : Fin 6 → Finset Good) :
    Finset.univ.biUnion f = f 0 ∪ f 1 ∪ f 2 ∪ f 3 ∪ f 4 ∪ f 5 := by
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩

theorem six_blocks_pairwise {Good : Type*} (A B C D E F : Finset Good)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E)
    (hAF : Disjoint A F) (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E)
    (hBF : Disjoint B F) (hCD : Disjoint C D) (hCE : Disjoint C E) (hCF : Disjoint C F)
    (hDE : Disjoint D E) (hDF : Disjoint D F) (hEF : Disjoint E F) :
    ∀ i j : Fin 6, i ≠ j → Disjoint (![A, B, C, D, E, F] i) (![A, B, C, D, E, F] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hAB | exact hAB.symm | exact hAC | exact hAC.symm
    | exact hAD | exact hAD.symm | exact hAE | exact hAE.symm | exact hAF | exact hAF.symm
    | exact hBC | exact hBC.symm | exact hBD | exact hBD.symm | exact hBE | exact hBE.symm
    | exact hBF | exact hBF.symm | exact hCD | exact hCD.symm | exact hCE | exact hCE.symm
    | exact hCF | exact hCF.symm | exact hDE | exact hDE.symm | exact hDF | exact hDF.symm
    | exact hEF | exact hEF.symm

/-- Three released labels extend a physical core partition. Only r is
paired; the other two labels stay singleton. -/
theorem three_detached_pair_geometry {Good : Type*} [DecidableEq Good]
    (K D E F : Finset Good) (w r h t : Good)
    (hw : w ∈ K) (hDK : D ⊆ K) (hEK : E ⊆ K) (hFK : F ⊆ K)
    (hpartition : {w} ∪ D ∪ E ∪ F = K)
    (hwD : w ∉ D) (hwE : w ∉ E) (hwF : w ∉ F)
    (hDE : Disjoint D E) (hDF : Disjoint D F) (hEF : Disjoint E F)
    (hrK : r ∉ K) (hhK : h ∉ K) (htK : t ∉ K)
    (hrh : r ≠ h) (hrt : r ≠ t) (hht : h ≠ t) :
    ({h} : Finset Good) ∪ {r, w} ∪ {t} ∪ D ∪ E ∪ F = K ∪ {r, h, t} ∧
    (∀ i j : Fin 6, i ≠ j →
      Disjoint (![({h} : Finset Good), {r, w}, {t}, D, E, F] i)
        (![({h} : Finset Good), {r, w}, {t}, D, E, F] j)) := by
  have hhw : h ≠ w := fun heq => hhK (heq.symm ▸ hw)
  have hwt : w ≠ t := fun heq => htK (heq ▸ hw)
  constructor
  · rw [← hpartition]
    ext g
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · apply six_blocks_pairwise
    · simpa only [Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, not_or] using And.intro hrh.symm hhw
    · simpa only [Finset.disjoint_singleton_left, Finset.mem_singleton] using hht
    · exact Finset.disjoint_singleton_left.mpr (fun hg => hhK (hDK hg))
    · exact Finset.disjoint_singleton_left.mpr (fun hg => hhK (hEK hg))
    · exact Finset.disjoint_singleton_left.mpr (fun hg => hhK (hFK hg))
    · simpa only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_singleton] using And.intro hrt hwt
    · exact Finset.disjoint_insert_left.mpr
        ⟨fun hg => hrK (hDK hg), Finset.disjoint_singleton_left.mpr hwD⟩
    · exact Finset.disjoint_insert_left.mpr
        ⟨fun hg => hrK (hEK hg), Finset.disjoint_singleton_left.mpr hwE⟩
    · exact Finset.disjoint_insert_left.mpr
        ⟨fun hg => hrK (hFK hg), Finset.disjoint_singleton_left.mpr hwF⟩
    · exact Finset.disjoint_singleton_left.mpr (fun hg => htK (hDK hg))
    · exact Finset.disjoint_singleton_left.mpr (fun hg => htK (hEK hg))
    · exact Finset.disjoint_singleton_left.mpr (fun hg => htK (hFK hg))
    · exact hDE
    · exact hDF
    · exact hEF

theorem two_detached_pair_geometry {Good : Type*} [DecidableEq Good]
    (K C D E : Finset Good) (w r h : Good)
    (hw : w ∈ K) (hCK : C ⊆ K) (hDK : D ⊆ K) (hEK : E ⊆ K)
    (hpartition : {w} ∪ C ∪ D ∪ E = K)
    (hwC : w ∉ C) (hwD : w ∉ D) (hwE : w ∉ E)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hDE : Disjoint D E)
    (hrK : r ∉ K) (hhK : h ∉ K) (hrh : r ≠ h) :
    ({h} : Finset Good) ∪ {r, w} ∪ C ∪ D ∪ E = K ∪ {r, h} ∧
    (∀ i j : Fin 5, i ≠ j →
      Disjoint (![({h} : Finset Good), {r, w}, C, D, E] i)
        (![({h} : Finset Good), {r, w}, C, D, E] j)) := by
  have hhw : h ≠ w := fun heq => hhK (heq.symm ▸ hw)
  constructor
  · rw [← hpartition]
    ext g
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · apply five_blocks_pairwise
    · simpa only [Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, not_or] using And.intro hrh.symm hhw
    · exact Finset.disjoint_singleton_left.mpr (fun hg => hhK (hCK hg))
    · exact Finset.disjoint_singleton_left.mpr (fun hg => hhK (hDK hg))
    · exact Finset.disjoint_singleton_left.mpr (fun hg => hhK (hEK hg))
    · exact Finset.disjoint_insert_left.mpr
        ⟨fun hg => hrK (hCK hg), Finset.disjoint_singleton_left.mpr hwC⟩
    · exact Finset.disjoint_insert_left.mpr
        ⟨fun hg => hrK (hDK hg), Finset.disjoint_singleton_left.mpr hwD⟩
    · exact Finset.disjoint_insert_left.mpr
        ⟨fun hg => hrK (hEK hg), Finset.disjoint_singleton_left.mpr hwE⟩
    · exact hCD
    · exact hCE
    · exact hDE

private theorem three_detached_inventory {Good : Type*} [DecidableEq Good]
    (A B C : Finset Good) (p r h t : Good) :
    {p} ∪ (A ∪ B ∪ C ∪ {r} ∪ {h} ∪ {t}) = (A ∪ B ∪ C ∪ {p}) ∪ {r, h, t} := by
  ext g
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

set_option maxHeartbeats 800000 in
/-- The three source rows and the three actual path endpoints receive a
physical six-block menu. Released old goods may remain singleton without
being required at any foreign old utility floor. -/
theorem three_detached_small_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X)
    (p : Good) (profile : ThreePairProfile X p)
    (haSource : ∀ i, ¬ Envy v X i profile.a)
    (hbSource : ∀ i, ¬ Envy v X i profile.b)
    (hcSource : ∀ i, ¬ Envy v X i profile.c)
    (entryR entryH entryT s j k : Fin n) (r h t : Good)
    (hR : X entryR = {r}) (hH : X entryH = {h}) (hT : X entryT = {t})
    (left middle right : List (Fin n))
    (pr : SimpleDirectedPath (Envy v X) entryR s left)
    (ph : SimpleDirectedPath (Envy v X) entryH j middle)
    (pt : SimpleDirectedPath (Envy v X) entryT k right)
    (hRH : ∀ i, i ∈ left → i ∈ middle → False)
    (hRT : ∀ i, i ∈ left → i ∈ right → False)
    (hHT : ∀ i, i ∈ middle → i ∈ right → False)
    (A B C P Q R tails : Finset Good)
    (hpartition : A ∪ B ∪ C ∪ P ∪ Q ∪ R = profile.core ∪ {r, h, t})
    (hdisjoint : ∀ i j : Fin 6, i ≠ j →
      Disjoint (![A, B, C, P, Q, R] i) (![A, B, C, P, Q, R] j))
    (hshape : ∀ i : Fin 6, (∃ g, (![A, B, C, P, Q, R] i) = {g}) ∨
      (![A, B, C, P, Q, R] i).card ≤ 2 ∧ (![A, B, C, P, Q, R] i) ⊆ tails)
    (hremaining : ∀ i, i ≠ profile.a → i ≠ profile.b → i ≠ profile.c →
      i ≠ s → i ≠ j → i ≠ k → ∀ g ∈ tails, v i g ≤ value v i (X i))
    (hcover : ∀ i : Fin 6, ∀ g ∈ tails,
      v (![profile.a, profile.b, profile.c, s, j, k] i) g ≤
        value v (![profile.a, profile.b, profile.c, s, j, k] i) (![A, B, C, P, Q, R] i)) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct entryR r hR
  obtain ⟨hha, hhb, hhc⟩ := profile.singleton_owner_distinct entryH h hH
  obtain ⟨hta, htb, htc⟩ := profile.singleton_owner_distinct entryT t hT
  have haL := simple_path_avoids_distinct_source pr haSource hra
  have hbL := simple_path_avoids_distinct_source pr hbSource hrb
  have hcL := simple_path_avoids_distinct_source pr hcSource hrc
  have haM := simple_path_avoids_distinct_source ph haSource hha
  have hbM := simple_path_avoids_distinct_source ph hbSource hhb
  have hcM := simple_path_avoids_distinct_source ph hcSource hhc
  have haR := simple_path_avoids_distinct_source pt haSource hta
  have hbR := simple_path_avoids_distinct_source pt hbSource htb
  have hcR := simple_path_avoids_distinct_source pt hcSource htc
  have hsa : s ≠ profile.a := fun heq => haL (heq ▸ pr.finish_mem)
  have hsb : s ≠ profile.b := fun heq => hbL (heq ▸ pr.finish_mem)
  have hsc : s ≠ profile.c := fun heq => hcL (heq ▸ pr.finish_mem)
  have hja : j ≠ profile.a := fun heq => haM (heq ▸ ph.finish_mem)
  have hjb : j ≠ profile.b := fun heq => hbM (heq ▸ ph.finish_mem)
  have hjc : j ≠ profile.c := fun heq => hcM (heq ▸ ph.finish_mem)
  have hka : k ≠ profile.a := fun heq => haR (heq ▸ pt.finish_mem)
  have hkb : k ≠ profile.b := fun heq => hbR (heq ▸ pt.finish_mem)
  have hkc : k ≠ profile.c := fun heq => hcR (heq ▸ pt.finish_mem)
  have hsj : s ≠ j := fun heq => hRH j (heq ▸ pr.finish_mem) ph.finish_mem
  have hsk : s ≠ k := fun heq => hRT k (heq ▸ pr.finish_mem) pt.finish_mem
  have hjk : j ≠ k := fun heq => hHT k (heq ▸ ph.finish_mem) pt.finish_mem
  obtain ⟨perm, hps, hpj, hpk, hedgeL, hedgeM, hedgeR, hfix⟩ :=
    disjoint_three_path_permutation pr ph pt hRH hRT hHT
  have hpa : perm profile.a = profile.a := hfix profile.a haL haM haR
  have hpb : perm profile.b = profile.b := hfix profile.b hbL hbM hbR
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcM hcR
  let slot : Fin 6 → Fin n := ![profile.a, profile.b, profile.c, s, j, k]
  let blocks : Fin 6 → Finset Good := ![A, B, C, P, Q, R]
  have hslot : Function.Injective slot := by
    intro i j hij
    have hab := profile.ab
    have hac := profile.ac
    have hbc := profile.bc
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {r, h, t} := by
    rw [releasedGoods_indexed, biUnion_fin_six]
    change pool X ∪ (X (perm profile.a) ∪ X (perm profile.b) ∪ X (perm profile.c) ∪
      X (perm s) ∪ X (perm j) ∪ X (perm k)) = _
    rw [hpa, hpb, hpc, hps, hpj, hpk, hR, hH, hT, profile.pool_eq, profile.core_eq_old_pairs]
    exact three_detached_inventory (X profile.a) (X profile.b) (X profile.c) p r h t
  have hreleased : ∀ z, z = profile.a ∨ z = profile.b ∨ z = profile.c →
      ∃ i, perm (slot i) = z := by
    intro z hz
    rcases hz with hza | hzb | hzc
    · exact ⟨0, hpa.trans hza.symm⟩
    · exact ⟨1, hpb.trans hzb.symm⟩
    · exact ⟨2, hpc.trans hzc.symm⟩
  have hfloor : ∀ i, (¬ ∃ z, slot z = i) → value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hi
    have his : i ≠ s := fun heq => hi ⟨3, heq.symm⟩
    have hij : i ≠ j := fun heq => hi ⟨4, heq.symm⟩
    have hik : i ≠ k := fun heq => hi ⟨5, heq.symm⟩
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL his).le
    · by_cases hiM : i ∈ middle
      · exact (hedgeM i hiM hij).le
      · by_cases hiR : i ∈ right
        · exact (hedgeR i hiR hik).le
        · rw [hfix i hiL hiM hiR]
  have hstock : ∀ i, blocks i ⊆ profile.core ∪ {r, h, t} := by
    have hpart : Finset.univ.biUnion blocks = profile.core ∪ {r, h, t} := by
      rw [biUnion_fin_six]
      exact hpartition
    intro i g hg
    rw [← hpart]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg⟩
  have hsafe : ∀ i, (¬ ∃ z, slot z = i) → ∀ z g, g ∈ blocks z →
      value v i ((blocks z).erase g) ≤ value v i (X i) := by
    intro i hi
    apply accepts_indexed_of_small_tails v hv blocks tails hshape i (X i)
    exact hremaining i (fun heq => hi ⟨0, heq.symm⟩) (fun heq => hi ⟨1, heq.symm⟩)
      (fun heq => hi ⟨2, heq.symm⟩) (fun heq => hi ⟨3, heq.symm⟩)
      (fun heq => hi ⟨4, heq.symm⟩) (fun heq => hi ⟨5, heq.symm⟩)
  have haccept : ∀ i, AcceptsIndexed v (slot i) (blocks i) blocks := by
    intro i
    exact accepts_indexed_of_small_tails v hv blocks tails hshape (slot i) (blocks i) (hcover i)
  obtain ⟨Y, hYd, hYe, hYcomplete, _⟩ :=
    indexed_menu_reassignment_with_exceptions v hv X hXd p profile perm slot hslot
      (profile.core ∪ {r, h, t}) hinventory blocks hstock hdisjoint hreleased hsafe haccept hfloor
  refine ⟨Y, hYd, hYcomplete ?_, hYe⟩
  rw [biUnion_fin_six]
  exact hpartition.symm.le

end EFXExcessFour

#print axioms EFXExcessFour.three_detached_small_menu_completion
