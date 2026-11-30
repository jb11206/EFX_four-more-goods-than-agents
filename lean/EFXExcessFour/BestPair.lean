module

public import EFXExcessFour.OptimalCapture

/-!
# The selected pair is best for its original holder

The maximum is taken over the complete feasible matching family. Replacing
the pair by any two-good core subset changes no old singleton block, so a
strictly better pair would improve the same objective and preserve all floors.
-/

@[expose] public section

namespace EFXExcessFour

theorem optimal_one_pair_best_pair {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (core old : Finset Good) (floor : Agent → ℝ)
    (hcoreold : Disjoint core old)
    (X : Allocation Agent Good) (hX : OnePairMatching v core old floor X)
    (hmax : OnePairSumMaximal v core old floor X)
    (holder : Agent) (hshape : OnePairShape core old X holder)
    (Q : Finset Good) (hQcard : Q.card = 2) (hQcore : Q ⊆ core) :
    value v holder Q ≤ value v holder (X holder) := by
  classical
  by_contra hbad
  have hgain : value v holder (X holder) < value v holder Q := lt_of_not_ge hbad
  let Y : Allocation Agent Good := Function.update X holder Q
  have hother : ∀ i, i ≠ holder → Y i = X i := by
    intro i hi
    simp [Y, Function.update_of_ne hi]
  have hholder : Y holder = Q := by simp [Y]
  have hweak : ∀ i, value v i (X i) ≤ value v i (Y i) := by
    intro i
    by_cases hi : i = holder
    · subst i
      simpa [hholder] using hgain.le
    · exact (congrArg (value v i) (hother i hi)).ge
  have hYd : DisjointBundles Y := by
    apply disjoint_update X hX.disjoint holder Q
    intro i hi
    obtain ⟨g, hg, hXi⟩ := hshape.2.2 i hi
    apply Finset.disjoint_left.mpr
    intro z hzQ hzXi
    have hzg : z = g := by simpa [hXi] using hzXi
    have hzold : z ∈ old := hzg.symm ▸ hg
    exact Finset.disjoint_left.mp hcoreold (hQcore hzQ) hzold
  have hfeasible : OnePairMatching v core old floor Y := by
    refine ⟨hYd, fun i => (hX.floor_le i).trans (hweak i), ?_, ?_⟩
    · refine ⟨holder, ?_, ?_, ?_⟩
      · simpa [hholder] using hQcard
      · simpa [hholder] using hQcore
      · intro i hi
        obtain ⟨g, hg, hXi⟩ := hshape.2.2 i hi
        exact ⟨g, hg, (hother i hi).trans hXi⟩
    · intro g hg
      obtain ⟨i, hi⟩ := hX.old_covered g hg
      have hiholder : i ≠ holder := by
        intro heq
        subst i
        have hcard := hshape.1
        rw [hi] at hcard
        simp at hcard
      exact ⟨i, (hother i hiholder).trans hi⟩
  have hstrict : value v holder (X holder) < value v holder (Y holder) := by
    simpa [hholder] using hgain
  exact sum_maximal_rules_out_pareto_improvement
    (fun i => value v i (X i)) (fun i => value v i (Y i))
    (hmax Y hfeasible) ⟨hweak, holder, hstrict⟩

end EFXExcessFour

#print axioms EFXExcessFour.optimal_one_pair_best_pair
