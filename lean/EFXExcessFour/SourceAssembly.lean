module

public import EFXExcessFour.SingletonRows

/-!
# Combining the three source blocks with an actual nonsource matching

The assigned bundles are defined row by row. Disjointness, inventory and
EFX are then proved for this actual allocation, including every physical
deletion from an exceptional source block.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def assembleSources (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good) : Allocation (Fin n) Good :=
  fun i => if ha : i = profile.a then A else
    if hb : i = profile.b then B else
    if hc : i = profile.c then C else Z ⟨i, ha, hb, hc⟩

@[simp] theorem assembleSources_a (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good) :
    profile.assembleSources Z A B C profile.a = A := by simp [assembleSources]

@[simp] theorem assembleSources_b (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good) :
    profile.assembleSources Z A B C profile.b = B := by simp [assembleSources, profile.ab.symm]

@[simp] theorem assembleSources_c (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good) :
    profile.assembleSources Z A B C profile.c = C := by
  simp [assembleSources, profile.ac.symm, profile.bc.symm]

@[simp] theorem assembleSources_row (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good) (i : profile.SingletonRow) :
    profile.assembleSources Z A B C i.val = Z i := by
  simp [assembleSources, i.property.1, i.property.2.1, i.property.2.2]

theorem assembleSources_disjoint (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (hZd : DisjointBundles Z)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAZ : ∀ i, Disjoint A (Z i)) (hBZ : ∀ i, Disjoint B (Z i)) (hCZ : ∀ i, Disjoint C (Z i)) :
    DisjointBundles (profile.assembleSources Z A B C) := by
  intro i j hij
  by_cases hia : i = profile.a
  · subst i
    rw [profile.assembleSources_a]
    by_cases hjb : j = profile.b
    · subst j
      simpa using hAB
    by_cases hjc : j = profile.c
    · subst j
      simpa using hAC
    let row : profile.SingletonRow := ⟨j, Ne.symm hij, hjb, hjc⟩
    rw [profile.assembleSources_row Z A B C row]
    exact hAZ row
  by_cases hib : i = profile.b
  · subst i
    rw [profile.assembleSources_b]
    by_cases hja : j = profile.a
    · subst j
      simpa using hAB.symm
    by_cases hjc : j = profile.c
    · subst j
      simpa using hBC
    let row : profile.SingletonRow := ⟨j, hja, Ne.symm hij, hjc⟩
    rw [profile.assembleSources_row Z A B C row]
    exact hBZ row
  by_cases hic : i = profile.c
  · subst i
    rw [profile.assembleSources_c]
    by_cases hja : j = profile.a
    · subst j
      simpa using hAC.symm
    by_cases hjb : j = profile.b
    · subst j
      simpa using hBC.symm
    let row : profile.SingletonRow := ⟨j, hja, hjb, Ne.symm hij⟩
    rw [profile.assembleSources_row Z A B C row]
    exact hCZ row
  let ri : profile.SingletonRow := ⟨i, hia, hib, hic⟩
  rw [profile.assembleSources_row Z A B C ri]
  by_cases hja : j = profile.a
  · subst j
    simpa using (hAZ ri).symm
  by_cases hjb : j = profile.b
  · subst j
    simpa using (hBZ ri).symm
  by_cases hjc : j = profile.c
  · subst j
    simpa using (hCZ ri).symm
  let rj : profile.SingletonRow := ⟨j, hja, hjb, hjc⟩
  rw [profile.assembleSources_row Z A B C rj]
  exact hZd (fun h => hij (congrArg Subtype.val h))

theorem assembleSources_complete (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good)
    (hcover : ∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C ∨ ∃ i, g ∈ Z i) :
    Complete (profile.assembleSources Z A B C) := by
  intro g
  rcases hcover g with h | h | h | ⟨i, hi⟩
  · exact ⟨profile.a, by simpa using h⟩
  · exact ⟨profile.b, by simpa using h⟩
  · exact ⟨profile.c, by simpa using h⟩
  · exact ⟨i.val, by simpa using hi⟩

structure NonsourceInventory (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (released : Finset Good) : Prop where
  disjoint : DisjointBundles Z
  released_disjoint : ∀ i, Disjoint released (Z i)
  covers : ∀ g, g ∈ released ∨ ∃ i, g ∈ Z i

theorem assembleSources_inventory (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (released : Finset Good)
    (hinv : profile.NonsourceInventory Z released)
    (A B C : Finset Good) (hA : A ⊆ released) (hB : B ⊆ released) (hC : C ⊆ released)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    DisjointBundles (profile.assembleSources Z A B C) ∧
      (released ⊆ A ∪ B ∪ C → Complete (profile.assembleSources Z A B C)) := by
  refine ⟨profile.assembleSources_disjoint Z hinv.disjoint A B C hAB hAC hBC
    (fun i => (hinv.released_disjoint i).mono_left hA)
    (fun i => (hinv.released_disjoint i).mono_left hB)
    (fun i => (hinv.released_disjoint i).mono_left hC), ?_⟩
  intro hcover
  apply profile.assembleSources_complete
  intro g
  rcases hinv.covers g with h | h
  · have hg := hcover h
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact Or.inl hg
      · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr (Or.inl hg))
  · exact Or.inr (Or.inr (Or.inr h))

theorem assembleSources_efx
    (profile : ThreePairProfile X p) (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good)
    (hshape : ∀ j, ((Z j).card ≤ 2 ∧ Z j ⊆ profile.core) ∨ ∃ g, Z j = {g})
    (hcore : ∀ i g, g ∈ profile.core → v i g ≤ value v i (profile.assembleSources Z A B C i))
    (hsource : ∀ i, AcceptsThree v i (profile.assembleSources Z A B C i) A B C) :
    EFX v (profile.assembleSources Z A B C) := by
  intro i j g hg
  by_cases hja : j = profile.a
  · subst j
    rw [profile.assembleSources_a] at hg ⊢
    exact hsource i A (Or.inl rfl) g hg
  by_cases hjb : j = profile.b
  · subst j
    rw [profile.assembleSources_b] at hg ⊢
    exact hsource i B (Or.inr (Or.inl rfl)) g hg
  by_cases hjc : j = profile.c
  · subst j
    rw [profile.assembleSources_c] at hg ⊢
    exact hsource i C (Or.inr (Or.inr rfl)) g hg
  let row : profile.SingletonRow := ⟨j, hja, hjb, hjc⟩
  rw [profile.assembleSources_row Z A B C row] at hg ⊢
  rcases hshape row with ⟨hcard, hsub⟩ | ⟨z, hz⟩
  · exact deletion_bound_card_le_two v i (Z row) (value v i (profile.assembleSources Z A B C i))
      (value_nonnegative v hv i _) hcard (fun f hf => hcore i f (hsub hf)) g hg
  · rw [hz] at hg ⊢
    have hgz : g = z := Finset.mem_singleton.mp hg
    subst g
    simpa only [Finset.erase_singleton, value_empty] using
      value_nonnegative v hv i (profile.assembleSources Z A B C i)

theorem assembleSources_core_coverage
    (profile : ThreePairProfile X p) (v : Valuation (Fin n) Good) (hv : Positive v)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (Z : Allocation profile.SingletonRow Good) (A B C : Finset Good)
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (hA : ∀ g ∈ profile.core, v profile.a g ≤ value v profile.a A)
    (hB : ∀ g ∈ profile.core, v profile.b g ≤ value v profile.b B)
    (hC : ∀ g ∈ profile.core, v profile.c g ≤ value v profile.c C) :
    ∀ i g, g ∈ profile.core → v i g ≤ value v i (profile.assembleSources Z A B C i) := by
  intro i g hg
  by_cases hia : i = profile.a
  · subst i
    simpa using hA g hg
  by_cases hib : i = profile.b
  · subst i
    simpa using hB g hg
  by_cases hic : i = profile.c
  · subst i
    simpa using hC g hg
  let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
  rw [profile.assembleSources_row Z A B C row]
  exact (profile.core_individual_bound v hv hXd hXe hmax i g hg).trans (hfloor row)

end ThreePairProfile

end EFXExcessFour

#print axioms EFXExcessFour.ThreePairProfile.assembleSources_disjoint
#print axioms EFXExcessFour.ThreePairProfile.assembleSources_efx
