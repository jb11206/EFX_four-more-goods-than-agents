module

public import EFXExcessFour.TerminalAnchor
public import EFXExcessFour.NormalizedSharedReduction
public import EFXExcessFour.SharedFinalConsequences
public import EFXExcessFour.FinalSharedMatching
public import EFXExcessFour.Perturbation

/-!
# The all-n excess-four EFX theorem

The positive generic counterexample is reduced to actual ranked shared
entry data. Its derived consequences feed the complete final matching
exchange. Finite perturbation then transfers EFX back to the original
nonnegative valuations, including deletions of goods valued at zero.

The theorem statement has no case-exclusion, matching, graph, or source
assumptions: only n ≥ 1 and nonnegative additive real values remain.
-/

@[expose] public section

namespace EFXExcessFour

theorem ranked_shared_entry_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ranked : RankedSharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) : False := by
  obtain ⟨hcq, _hguard, hC, hHye, hHbe⟩ := shared_final_consequences v hv X hXd hXe hmax
    p profile ranked.toSharedEntryData hnone
  have hFavourite : ∃ f ∈ ({profile.beta, profile.e} : Finset Good),
      ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f := by
    rcases hC with hBeta | hE
    · exact ⟨profile.beta, by simp, hBeta⟩
    · exact ⟨profile.e, by simp, hE⟩
  exact ranked_shared_matching_impossible v hv hgeneric X hXd hXe hmax p profile ranked
    hnone hcq hHye hHbe hFavourite

theorem positive_generic_excess_four
    {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation (Fin n) (Fin (n + 4))) (hv : Positive v) (hgeneric : Generic v) :
    ∃ X : Allocation (Fin n) (Fin (n + 4)), DisjointBundles X ∧ Complete X ∧ EFX v X := by
  classical
  by_contra hnone
  obtain ⟨X, hXd, hXe, hmax, p, profile, ⟨cfg⟩⟩ :=
    positive_generic_counterexample_normalized hn v hv hgeneric hnone
  obtain ⟨named, ⟨ranked⟩⟩ := normalized_anchor_ranked_shared_data v hv hgeneric X hXd hXe hmax
    hnone p profile cfg
  exact ranked_shared_entry_impossible v hv hgeneric X hXd hXe hmax p named ranked hnone

/-- For every positive number of agents and exactly four more goods,
every nonnegative additive real valuation has a complete, pairwise
disjoint allocation satisfying EFX for every physical deletion. -/
theorem excess_four : ExcessFourStatement := by
  intro n hn v hv
  exact generic_existence_implies_nonnegative
    (fun w hw hgeneric => positive_generic_excess_four hn w hw hgeneric) v hv

end EFXExcessFour

#print axioms EFXExcessFour.positive_generic_excess_four
#print axioms EFXExcessFour.excess_four
#check EFXExcessFour.excess_four
