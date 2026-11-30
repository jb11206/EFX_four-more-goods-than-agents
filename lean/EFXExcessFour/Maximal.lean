module

public import EFXExcessFour.Core

/-!
# Finite maximal partial EFX allocations

This module proves the maximality setup and the free-good, nonempty-bundle,
and safe-permutation consequences. It does not contain the terminal-profile
exclusion arguments from the manuscript's appendices.
-/

@[expose] public section

namespace EFXExcessFour

open Finset

def LexMaximal {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good) : Prop :=
  ∀ Y : Allocation (Fin n) Good, DisjointBundles Y → EFX v Y →
    ¬ LexImproves (fun i => value v i (X i)) (fun i => value v i (Y i))

theorem exists_lex_maximal {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) :
    ∃ X : Allocation (Fin n) Good, DisjointBundles X ∧ EFX v X ∧ LexMaximal v X := by
  classical
  let candidates : Finset (Allocation (Fin n) Good) :=
    Finset.univ.filter (fun X => DisjointBundles X ∧ EFX v X)
  have hnonempty : candidates.Nonempty := by
    refine ⟨fun _ => ∅, ?_⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨empty_allocation_disjoint, empty_allocation_efx v⟩
  let score (X : Allocation (Fin n) Good) : Lex (Fin n → ℝ) :=
    toLex (fun i => value v i (X i))
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image candidates score hnonempty
  have hvalid : DisjointBundles X ∧ EFX v X := (Finset.mem_filter.mp hX).2
  refine ⟨X, hvalid.1, hvalid.2, ?_⟩
  intro Y hYd hYe hbetter
  have hY : Y ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hYd, hYe⟩
  have hle := hmax Y hY
  have hlt : score X < score Y := by
    obtain ⟨k, hk, hgain⟩ := hbetter
    exact ⟨k, fun i hi => (hk i hi).symm, hgain⟩
  exact (not_lt_of_ge hle) hlt

theorem lex_improves_of_pareto {n : ℕ} {u w : Fin n → ℝ}
    (hweak : ∀ i, u i ≤ w i) (hstrict : ∃ i, u i < w i) : LexImproves u w := by
  have hlt : u < w := Pi.lt_def.mpr ⟨hweak, hstrict⟩
  obtain ⟨k, hk, hg⟩ := Pi.toLex_strictMono hlt
  exact ⟨k, fun i hi => (hk i hi).symm, hg⟩

theorem disjoint_update {Agent Good : Type*} [DecidableEq Agent]
    (X : Allocation Agent Good) (hX : DisjointBundles X) (i : Agent) (D : Finset Good)
    (hfresh : ∀ j, j ≠ i → Disjoint D (X j)) :
    DisjointBundles (Function.update X i D) := by
  intro a b hab
  by_cases ha : a = i
  · subst a
    have hb : b ≠ i := Ne.symm hab
    simpa [Function.update_of_ne hb] using hfresh b hb
  · by_cases hb : b = i
    · subst b
      simpa [Function.update_of_ne ha] using (hfresh a ha).symm
    · simpa [Function.update_of_ne ha, Function.update_of_ne hb] using hX hab

theorem efx_update {Agent Good : Type*} [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good) (hX : EFX v X)
    (i : Agent) (D : Finset Good)
    (hsafe : DeletionSafe v (fun j => value v j (X j)) D)
    (hgain : value v i (X i) ≤ value v i D) :
    EFX v (Function.update X i D) := by
  apply efx_of_safe_targets v _ (fun j => value v j (X j))
  · intro j
    by_cases hji : j = i
    · subst j
      simpa using hsafe
    · simpa [Function.update_of_ne hji] using old_bundle_safe v X hX j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa using hgain
    · simp [Function.update_of_ne hji]

theorem lex_improves_update {n : ℕ} {Good : Type*}
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (i : Fin n) (D : Finset Good) (hgain : value v i (X i) < value v i D) :
    LexImproves (fun j => value v j (X j))
      (fun j => value v j ((Function.update X i D) j)) := by
  refine ⟨i, ?_, ?_⟩
  · intro j hji
    simp [Function.update_of_ne (ne_of_lt hji)]
  · simpa using hgain

/-- Every free physical good lies below every old utility floor. -/
theorem free_good_le {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (g : Good) (hg : Free X g) (i : Fin n) :
    v i g ≤ value v i (X i) := by
  classical
  by_contra hbad
  have hgain : value v i (X i) < value v i {g} := by
    simpa using (lt_of_not_ge hbad)
  have hsafe : DeletionSafe v (fun j => value v j (X j)) {g} :=
    singleton_safe v _ (fun j => value_nonnegative v hv j (X j)) g
  have hd : DisjointBundles (Function.update X i {g}) := by
    apply disjoint_update X hXd i {g}
    intro j hji
    apply Finset.disjoint_left.mpr
    intro z hz hzj
    have hzg : z = g := Finset.mem_singleton.mp hz
    subst z
    exact hg j hzj
  exact hmax _ hd (efx_update v X hXe i {g} hsafe hgain.le)
    (lex_improves_update v X i {g} hgain)

/-- Positivity plus any free good forces every maximal bundle to be nonempty. -/
theorem maximal_bundles_nonempty {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (g : Good) (hg : Free X g) :
    ∀ i, (X i).Nonempty := by
  intro i
  by_contra hbad
  have hempty : X i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbad
  have hle := free_good_le v (positive_nonnegative v hv) X hXd hXe hmax g hg i
  rw [hempty, value_empty] at hle
  exact (not_le_of_gt (hv i g)) hle

/-- Relabelling old bundles along a permutation preserves physical disjointness. -/
theorem permute_disjoint {Agent Good : Type*} (X : Allocation Agent Good)
    (hX : DisjointBundles X) (p : Equiv.Perm Agent) :
    DisjointBundles (fun i => X (p i)) := by
  intro i j hij
  exact hX (fun heq => hij (p.injective heq))

/-- If every recipient weakly improves, a permutation of old EFX bundles is EFX. -/
theorem permute_efx {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (X : Allocation Agent Good) (hX : EFX v X)
    (p : Equiv.Perm Agent)
    (hgain : ∀ i, value v i (X i) ≤ value v i (X (p i))) :
    EFX v (fun i => X (p i)) := by
  intro i j g hg
  exact (hX i (p j) g hg).trans (hgain i)

/-- The maximal allocation admits no Pareto-improving permutation of bundles. -/
theorem no_improving_permutation {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (p : Equiv.Perm (Fin n))
    (hweak : ∀ i, value v i (X i) ≤ value v i (X (p i))) :
    ¬ ∃ i, value v i (X i) < value v i (X (p i)) := by
  intro hstrict
  exact hmax _ (permute_disjoint X hXd p) (permute_efx v X hXe p hweak)
    (lex_improves_of_pareto hweak hstrict)

end EFXExcessFour

#print axioms EFXExcessFour.exists_lex_maximal
#print axioms EFXExcessFour.free_good_le
#print axioms EFXExcessFour.no_improving_permutation
