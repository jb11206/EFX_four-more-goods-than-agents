module

public import EFXExcessFour.NormalizedAnchor
public import EFXExcessFour.ZeroMarks

/-!
# From a positive generic counterexample to the actual normalized anchor

No source, marked-edge, or earliest-source exclusion is an assumption of
this reduction: all are supplied by the corresponding component proofs.
The remaining case analysis must exclude the returned actual anchor.
-/

@[expose] public section

namespace EFXExcessFour

theorem terminal_profile_normalized_anchor
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ named : ThreePairProfile X p, Nonempty (NormalizedAnchor v X p named) := by
  obtain ⟨ha, hb, hc⟩ := three_pair_owners_are_sources v hv hgeneric X hXd hXe hmax p profile hnone
  have hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s := by
    intro s hs
    rcases (profile.mem_pairOwners s).mp hs with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  exact exists_normalized_anchor v hv hgeneric X hXd hXe hmax p profile
    (no_marked_source_edges_owner_cases v hv hgeneric X hXd hXe hmax p profile hSources hnone) hnone

theorem positive_generic_counterexample_normalized
    {n : ℕ} (hn : 1 ≤ n)
    (v : Valuation (Fin n) (Fin (n + 4))) (hv : Positive v) (hgeneric : Generic v)
    (hnone : ¬ ∃ Y : Allocation (Fin n) (Fin (n + 4)),
      DisjointBundles Y ∧ Complete Y ∧ EFX v Y) :
    ∃ X : Allocation (Fin n) (Fin (n + 4)),
      DisjointBundles X ∧ EFX v X ∧ LexMaximal v X ∧
        ∃ (p : Fin (n + 4)) (profile : ThreePairProfile X p),
          Nonempty (NormalizedAnchor v X p profile) := by
  obtain ⟨X, hXd, hXe, hmax⟩ := exists_lex_maximal v
  have hinc : ¬ Complete X := fun h => hnone ⟨X, hXd, h, hXe⟩
  obtain ⟨p, ⟨profile⟩⟩ := positive_generic_named_terminal_profile hn v hv hgeneric X hXd hXe hmax hinc
  obtain ⟨named, hnormalized⟩ := terminal_profile_normalized_anchor v hv hgeneric X hXd hXe hmax
    p profile hnone
  exact ⟨X, hXd, hXe, hmax, p, named, hnormalized⟩

end EFXExcessFour

#print axioms EFXExcessFour.terminal_profile_normalized_anchor
#print axioms EFXExcessFour.positive_generic_counterexample_normalized
