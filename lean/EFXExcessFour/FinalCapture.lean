module

public import EFXExcessFour.FinalTripleGuard

/-! An actual optimal-matching path releases a physical old singleton. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

structure FinalCapture (data : SharedEntryData v X p profile)
    (M : Allocation data.MatchingRow Good) (holder : data.MatchingRow) where
  guard : data.MatchingRow
  source : data.MatchingRow
  z : Good
  g : Good
  vertices : List data.MatchingRow
  N : Allocation data.MatchingRow Good
  source_ne_holder : source ≠ holder
  z_old : z ∈ data.matchingOld
  source_bundle : M source = {z}
  g_remaining : g ∈ data.matchingCore \ M holder
  covered : ∀ i, v i.val.val z ≤ value v i.val.val (M i)
  path : SimpleDirectedPath (Envy data.matchingValuation M) source guard vertices
  avoids_holder : holder ∉ vertices
  holder_bundle : N holder = M holder
  shift : FreshPathShiftFacts data.matchingValuation M N source guard vertices
    ((data.matchingCore \ M holder).erase g)
  z_free : ∀ i, z ∉ N i

namespace FinalCapture

variable {data : SharedEntryData v X p profile}
variable {M : Allocation data.MatchingRow Good} {t : data.MatchingRow}

def pair (cap : FinalCapture data M t) : Finset Good :=
  (data.matchingCore \ M t).erase cap.g

theorem pair_subset (cap : FinalCapture data M t) : cap.pair ⊆ data.matchingCore :=
  (Finset.erase_subset _ _).trans Finset.sdiff_subset

theorem pair_card (cap : FinalCapture data M t)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) : cap.pair.card = 2 := by
  rw [pair, Finset.card_erase_of_mem cap.g_remaining,
    data.matching_remainder_card (M t) ht.2.1 ht.1]

theorem guard_ne_holder (cap : FinalCapture data M t) : cap.guard ≠ t := by
  intro h
  exact cap.avoids_holder
    (Eq.mp (congrArg (fun i : data.MatchingRow => i ∈ cap.vertices) h) cap.path.finish_mem)

theorem guard_bundle (cap : FinalCapture data M t) : cap.N cap.guard = cap.pair := cap.shift.terminal

theorem block_shape (cap : FinalCapture data M t)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (i : data.MatchingRow) :
    ((cap.N i).card ≤ 2 ∧ cap.N i ⊆ data.matchingCore) ∨
      ∃ g ∈ data.matchingOld, cap.N i = {g} := by
  rcases (cap.shift.blocks (cap.N i)).mp ⟨i, rfl⟩ with hD | ⟨j, _, hj⟩
  · exact Or.inl ⟨hD.symm ▸ (cap.pair_card ht).le, hD.symm ▸ cap.pair_subset⟩
  · by_cases hjt : j = t
    · subst j
      exact Or.inl ⟨hj ▸ ht.1.le, hj ▸ ht.2.1⟩
    · obtain ⟨g, hg, hJ⟩ := ht.2.2 j hjt
      exact Or.inr ⟨g, hg, hj.symm.trans hJ⟩

end FinalCapture

theorem exists_final_capture [Fintype Good] (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (hopt : OnePairSumMaximal data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (d : Fin 3) (f : Good) (hf : f ∈ data.matchingCore \ M t)
    (hfavorite : ∀ g ∈ profile.core, v (data.sourceRow d) g ≤ v (data.sourceRow d) f)
    (hfixed : ∀ g ∈ data.matchingCore \ M t,
      value v data.s ((data.matchingCore \ M t).erase g) ≤ value v data.s {p, profile.d}) :
    Nonempty (FinalCapture data M t) := by
  obtain ⟨k, g, hg, hgain⟩ :=
    data.matching_triple_has_guard hv hXd hXe hmax hnone M hM t ht d f hf hfavorite hfixed
  let D := (data.matchingCore \ M t).erase g
  have hDc : D.card = 2 := by
    rw [Finset.card_erase_of_mem hg, data.matching_remainder_card (M t) ht.2.1 ht.1]
  have hDL : D ⊆ data.matchingCore := (Finset.erase_subset _ _).trans Finset.sdiff_subset
  have hD : ∀ i, Disjoint D (M i) := by
    intro i
    by_cases hit : i = t
    · subst i
      apply Finset.disjoint_left.mpr
      intro z hzD hzP
      exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hzD)).2 hzP
    · obtain ⟨z, hz, hMi⟩ := ht.2.2 i hit
      rw [hMi]
      apply Finset.disjoint_singleton_right.mpr
      intro hzD
      exact Finset.disjoint_left.mp (data.matchingOld_core_disjoint hXd) (hDL hzD) hz
  obtain ⟨source, z, vertices, N, hst, hz, hMz, hcovered, hpath, havoid, hNt, hfacts, hfree⟩ :=
    optimal_one_pair_capture data.matchingValuation data.matchingCore data.matchingOld
      data.matchingFloor M hM hopt t k ht D hDc hDL hD hgain
  exact ⟨⟨k, source, z, g, vertices, N, hst, hz, hMz, hg, hcovered,
    hpath, havoid, hNt, hfacts, hfree⟩⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.exists_final_capture
