module

public import EFXExcessFour.Maximal

/-!
# Verified one-pair endgame interface

This module proves the last EFX and priority implication once an actual
allocation with the stated physical inventory and value bounds is supplied.
The manuscript's structural reductions must produce that allocation before
this interface can prove the excess-four existence theorem.
-/

@[expose] public section

namespace EFXExcessFour

theorem lex_improves_of_gain_before_losses {n : ℕ} {u w : Fin n → ℝ}
    (i : Fin n) (hearly : ∀ j, j < i → u j ≤ w j) (hgain : u i < w i) :
    LexImproves u w := by
  classical
  let z : Fin n → ℝ := fun j => if j ≤ i then w j else u j
  have hweak : ∀ j, u j ≤ z j := by
    intro j
    by_cases hji : j ≤ i
    · simp only [z, ite_eq_left hji]
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact hearly j hlt
      · exact hgain.le
    · simp [z, hji]
  have hstrict : ∃ j, u j < z j := by
    exact ⟨i, by simpa [z] using hgain⟩
  obtain ⟨k, hk, hkg⟩ := lex_improves_of_pareto hweak hstrict
  have hki : k ≤ i := by
    by_contra hki
    simp [z, hki] at hkg
  refine ⟨k, ?_, ?_⟩
  · intro j hjk
    simpa [z, (le_of_lt hjk).trans hki] using hk j hjk
  · simpa [z, hki] using hkg

/-- Several rows may lose, provided each actual loss has an earlier strict
gain. The least changed coordinate must then be a gain. -/
theorem lex_improves_of_protected_losses {n : ℕ} {u w : Fin n → ℝ}
    (hgain : ∃ i, u i < w i)
    (hprotect : ∀ i, w i < u i → ∃ j, j < i ∧ u j < w j) : LexImproves u w := by
  classical
  let changed : Finset (Fin n) := Finset.univ.filter (fun i => w i ≠ u i)
  have hnonempty : changed.Nonempty := by
    obtain ⟨i, hi⟩ := hgain
    exact ⟨i, by simp [changed, ne_of_gt hi]⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image changed (fun i => i) hnonempty
  have hkne : w k ≠ u k := (Finset.mem_filter.mp hk).2
  have hfirst : ∀ i, i < k → w i = u i := by
    intro i hik
    by_contra hi
    have hiChanged : i ∈ changed := by simp [changed, hi]
    exact (not_lt_of_ge (hmin i hiChanged)) hik
  refine ⟨k, hfirst, ?_⟩
  by_contra hbad
  have hloss : w k < u k := lt_of_le_of_ne (le_of_not_gt hbad) hkne
  obtain ⟨j, hjk, hjgain⟩ := hprotect k hloss
  rw [hfirst j hjk] at hjgain
  exact (lt_irrefl _ hjgain)

/-- A pair is deletion-safe whenever its two individual values are below each floor. -/
theorem pair_safe {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ) (x y : Good)
    (hzero : ∀ i, 0 ≤ floor i)
    (hx : ∀ i, v i x ≤ floor i) (hy : ∀ i, v i y ≤ floor i) :
    DeletionSafe v floor {x, y} := by
  intro i g hg
  rcases Finset.mem_insert.mp hg with hgx | hgy
  · subst g
    by_cases hxy : x = y
    · subst y
      simpa [value] using hzero i
    · simpa [value, hxy] using hy i
  · have hgy' : g = y := Finset.mem_singleton.mp hgy
    subst g
    by_cases hxy : x = y
    · subst y
      simpa [value] using hzero i
    · simpa [value, hxy] using hx i

/-- A singleton/pair allocation is EFX if every observer covers both pair tails. -/
theorem efx_single_pair {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (x y : Good)
    (hshape : ∀ j, Y j = {x, y} ∨ ∃ z, Y j = {z})
    (hx : ∀ i, v i x ≤ value v i (Y i))
    (hy : ∀ i, v i y ≤ value v i (Y i)) : EFX v Y := by
  apply efx_of_safe_targets v Y (fun i => value v i (Y i))
  · intro j
    rcases hshape j with hp | ⟨z, hz⟩
    · rw [hp]
      exact pair_safe v _ x y (fun i => value_nonnegative v hv i (Y i)) hx hy
    · rw [hz]
      exact singleton_safe v _ (fun i => value_nonnegative v hv i (Y i)) z
  · intro i
    exact le_rfl

/-- Formal last-step contradiction. All premises refer to an actual allocation;
in particular disjointness cannot be replaced by a list of symbolic labels. -/
theorem terminal_one_pair_contradiction {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X Y : Allocation (Fin n) Good) (hmax : LexMaximal v X)
    (hY : DisjointBundles Y) (x y : Good)
    (hshape : ∀ j, Y j = {x, y} ∨ ∃ z, Y j = {z})
    (hx : ∀ i, v i x ≤ value v i (Y i))
    (hy : ∀ i, v i y ≤ value v i (Y i))
    (i : Fin n)
    (hearly : ∀ j, j < i → value v j (X j) ≤ value v j (Y j))
    (hgain : value v i (X i) < value v i (Y i)) : False := by
  exact hmax Y hY (efx_single_pair v hv Y x y hshape hx hy)
    (lex_improves_of_gain_before_losses i hearly hgain)

end EFXExcessFour

#print axioms EFXExcessFour.terminal_one_pair_contradiction
