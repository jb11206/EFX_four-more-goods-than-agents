module

public import EFXExcessFour.SharedPrivateGuards

/-! A c-region old guard outside the actual shared-entry descendants. -/

@[expose] public section

namespace EFXExcessFour

theorem SimpleDirectedPath.first_edge_suffix
    {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
    {start finish : Vertex} {vertices : List Vertex}
    (path : SimpleDirectedPath Edge start finish vertices) (hne : start ≠ finish) :
    ∃ entry suffix, Edge start entry ∧ SimpleDirectedPath Edge entry finish suffix := by
  cases path with
  | single a => exact (hne rfl).elim
  | cons edge tail _fresh => exact ⟨_, _, edge, tail⟩

theorem ThreePairProfile.shared_residual_core_partition
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    {X : Allocation (Fin n) Good} {p : Good} (profile : ThreePairProfile X p) :
    profile.sharedResidual ∪ {p, profile.d} ∪ {profile.x, profile.beta} = profile.core := by
  ext g
  simp only [ThreePairProfile.sharedResidual, ThreePairProfile.core,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The first strict old c-edge supplies tau. It is not assumed minimal
or private: the complete allocation leaves tau singleton at c, exposing
only the already-private r as an old pair tail. -/
theorem shared_c_guard_outside_h_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (k : Fin n) (hkC : Relation.ReflTransGen (Envy v X) profile.c k)
    (hkc : k ≠ profile.c)
    (hnotHk : ¬ Relation.ReflTransGen (Envy v X) data.entryH k)
    (D : Finset Good) (hD : D ⊆ profile.sharedResidual) (hDcard : D.card = 2)
    (hgainD : value v k (X k) < value v k D) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hkC
  obtain ⟨entry, right, hedge, pt⟩ := path.first_edge_suffix hkc.symm
  have hea : entry ≠ profile.a := by
    intro heq
    exact data.source_a profile.c (heq ▸ hedge)
  have heb : entry ≠ profile.b := by
    intro heq
    exact data.source_b profile.c (heq ▸ hedge)
  have hec : entry ≠ profile.c := by
    intro heq
    exact data.source_c profile.c (heq ▸ hedge)
  obtain ⟨tau, hT⟩ := profile.singletons entry hea heb hec
  have hgainTau : value v profile.c (X profile.c) < v profile.c tau := by
    simpa only [Envy, hT, value_singleton] using hedge
  have hRT : ∀ i, i ∈ data.rVertices → i ∈ right → False := by
    intro i hiR hiT
    have hcI := Relation.ReflTransGen.head hedge (pt.reaches_mem i hiT)
    obtain ⟨suffix, hsuffix⟩ := data.rPath.suffix i hiR
    exact data.not_c_s (hcI.trans hsuffix.reachable)
  have hHT : ∀ i, i ∈ data.hVertices → i ∈ right → False := by
    intro i hiH hiT
    obtain ⟨suffix, hsuffix⟩ := pt.suffix i hiT
    exact hnotHk ((data.hPath.reaches_mem i hiH).trans hsuffix.reachable)
  have hay : profile.alpha ≠ profile.y := goods_ne_of_distinct_bundles X hXd profile.ab
    (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
  have hae : profile.alpha ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.ac
    (by simp [profile.bundle_a]) (by simp [profile.bundle_c])
  have hye : profile.y ≠ profile.e := goods_ne_of_distinct_bundles X hXd profile.bc
    (by simp [profile.bundle_b]) (by simp [profile.bundle_c])
  have hTcard : profile.sharedResidual.card = 3 := by
    simp [ThreePairProfile.sharedResidual, hay, hae, hye]
  have hdiff : (profile.sharedResidual \ D).card = 1 := by
    rw [Finset.card_sdiff_of_subset hD, hTcard, hDcard]
  obtain ⟨w, hdiff⟩ := Finset.card_eq_one.mp hdiff
  have hwDiff : w ∈ profile.sharedResidual \ D := by simp [hdiff]
  have hwT := (Finset.mem_sdiff.mp hwDiff).1
  have hwD := (Finset.mem_sdiff.mp hwDiff).2
  have hsplit : D ∪ {w} = profile.sharedResidual := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hD
  obtain ⟨hQJ, hQT, hJT, hQK, _hJK, hTK⟩ := profile.shared_residual_geometry
  have hpart : ({w} : Finset Good) ∪ {p, profile.d} ∪ {profile.x, profile.beta} ∪ D = profile.core := by
    calc
      ({w} : Finset Good) ∪ {p, profile.d} ∪ {profile.x, profile.beta} ∪ D =
          (D ∪ {w}) ∪ {p, profile.d} ∪ {profile.x, profile.beta} := by ac_rfl
      _ = profile.sharedResidual ∪ {p, profile.d} ∪ {profile.x, profile.beta} := by rw [hsplit]
      _ = profile.core := profile.shared_residual_core_partition
  exact shared_three_suffix_pair_completion v hv X hXd hXe hmax p profile data hnone
    data.s entry k tau w hT hgainTau data.rVertices right data.rPath pt hRT hHT
    {p, profile.d} D Finset.card_le_two hDcard.le hQK (hD.trans hTK)
    data.gain_s hgainD (hTK hwT) hpart
    (fun hwQ => Finset.disjoint_left.mp hQT hwQ hwT)
    (fun hwJ => Finset.disjoint_left.mp hJT hwJ hwT) hwD hQJ
    (hQT.mono_right hD) (hJT.mono_right hD)

theorem shared_c_preferred_residual_is_h_supported
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (k : Fin n) (hkC : Relation.ReflTransGen (Envy v X) profile.c k) (hkc : k ≠ profile.c)
    (D : Finset Good) (hD : D ⊆ profile.sharedResidual) (hDcard : D.card = 2)
    (hgainD : value v k (X k) < value v k D) :
    Relation.ReflTransGen (Envy v X) data.entryH k := by
  by_contra hnot
  exact hnone (shared_c_guard_outside_h_completion v hv X hXd hXe hmax p profile data hnone
    k hkC hkc hnot D hD hDcard hgainD)

end EFXExcessFour

#print axioms EFXExcessFour.shared_c_guard_outside_h_completion
#print axioms EFXExcessFour.shared_c_preferred_residual_is_h_supported
