module

public import EFXExcessFour.FinalFavouriteChoice

/-! Choosing every final matching, favourite, captured singleton and priority fact. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

structure FinalMatchingWitness (data : SharedEntryData v X p profile) where
  M : Allocation data.MatchingRow Good
  holder : data.MatchingRow
  feasible : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M
  optimal : OnePairSumMaximal data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M
  shape : OnePairShape data.matchingCore data.matchingOld M holder
  capture : FinalCapture data M holder
  supported : Relation.ReflTransGen (Envy v X) data.entryH holder.val.val
  before : profile.b < holder.val.val
  best : BestPairWithin v holder.val.val data.matchingCore (M holder)
  exposed : value v data.s {p, profile.d} < v data.s capture.z

theorem exists_final_matching_witness (ranked : RankedSharedEntryData v X p profile)
    (hv : Positive v) (hgeneric : Generic v) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hHye : ∀ k, Relation.ReflTransGen (Envy v X) ranked.entryH k →
      value v k {profile.y, profile.e} ≤ value v k (X k))
    (hHbe : ∀ k, Relation.ReflTransGen (Envy v X) ranked.entryH k →
      value v k {profile.beta, profile.e} ≤ value v k (X k))
    (hC : ∃ f ∈ ({profile.beta, profile.e} : Finset Good),
      ∀ g ∈ profile.core, v profile.c g ≤ v profile.c f) :
    Nonempty (FinalMatchingWitness ranked.toSharedEntryData) := by
  let data := ranked.toSharedEntryData
  obtain ⟨M, hM, hopt⟩ := data.exists_optimal_matching hXd
  obtain ⟨t, ht⟩ := hM.pair
  have hsupport := data.matching_holder_h_support hgeneric hXd hXe hmax M hM t ht
  have hgain := data.matching_holder_strict_gain hgeneric hXd M hM t ht
  have hfour := final_h_preferred_pair_labels v hv X hXd hXe hmax p profile data
    hHye hHbe t.val.val hsupport (M t) ht.2.1 ht.1 hgain
  obtain ⟨d, f, hd, hf, hfavorite⟩ := data.remaining_source_favourite (M t) hfour hC
  have hbc := (shared_source_priority v hv X hXd hXe hmax p profile data).2
  have hbefore := data.matching_favourite_holder_priority hv hgeneric hXd hXe hmax hnone
    hbc M hM t ht d hd f hf hfavorite
  have hfixed := ranked_fixed_matching_deletions ranked hv hXd hXe hmax hnone (M t) ht.2.1 ht.1
  obtain ⟨cap⟩ := data.exists_final_capture hv hXd hXe hmax hnone M hM hopt t ht d f hf hfavorite hfixed
  have hexposed := cap.fixed_row_exposed hv hXd hXe hmax hnone hM ht d f hf hfavorite
  have hbest : BestPairWithin v t.val.val data.matchingCore (M t) := by
    refine ⟨ht.2.1, ht.1, ?_⟩
    intro Q hQ hQc
    exact optimal_one_pair_best_pair data.matchingValuation data.matchingCore data.matchingOld
      data.matchingFloor (data.matchingOld_core_disjoint hXd) M hM hopt t ht Q hQc hQ
  exact ⟨⟨M, t, hM, hopt, ht, cap, hsupport, hbefore, hbest, hexposed⟩⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.exists_final_matching_witness
