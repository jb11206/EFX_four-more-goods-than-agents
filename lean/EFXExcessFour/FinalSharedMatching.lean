module

public import EFXExcessFour.FinalMatchingWitness
public import EFXExcessFour.FinalCapturedPaths

/-! The complete final matching argument, with every allocation and path constructed. -/

@[expose] public section

namespace EFXExcessFour

theorem ranked_shared_matching_impossible
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ranked : RankedSharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hcq : Relation.ReflTransGen (Envy v X) profile.c ranked.q)
    (hHye : ∀ k, Relation.ReflTransGen (Envy v X) ranked.entryH k →
      value v k {profile.y, profile.e} ≤ value v k (X k))
    (hHbe : ∀ k, Relation.ReflTransGen (Envy v X) ranked.entryH k →
      value v k {profile.beta, profile.e} ≤ value v k (X k))
    (hC : ∃ f ∈ ({profile.beta, profile.e} : Finset Good),
      ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f) : False := by
  obtain ⟨witness⟩ := SharedEntryData.exists_final_matching_witness ranked hv hgeneric hXd hXe hmax
    hnone hHye hHbe hC
  exact witness.capture.final_captured_paths_contradiction hv hgeneric hXd hXe hmax hnone
    witness.feasible witness.shape witness.exposed hcq hHye hHbe witness.before witness.best

end EFXExcessFour

#print axioms EFXExcessFour.ranked_shared_matching_impossible
