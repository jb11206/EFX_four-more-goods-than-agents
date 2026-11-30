module

public import EFXExcessFour.SingletonRows

/-!
# The final feasible family uses the actual old singleton inventory

The fixed row receives {p,d}. Every other nonsource receives either one
remaining old singleton or the sole variable two-good subset of the five
remaining core goods. The two given physical suffixes provide a feasible
member before any maximization is performed.
-/

@[expose] public section

namespace EFXExcessFour

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

def fixedRow (data : SharedEntryData v X p profile) : profile.SingletonRow :=
  ⟨data.s, data.s_not_source⟩

def guardRow (data : SharedEntryData v X p profile) : profile.SingletonRow :=
  ⟨data.j, data.j_not_source⟩

def entryRRow (data : SharedEntryData v X p profile) : profile.SingletonRow :=
  ⟨data.entryR, profile.singleton_owner_distinct data.entryR data.r data.r_singleton⟩

def entryHRow (data : SharedEntryData v X p profile) : profile.SingletonRow :=
  ⟨data.entryH, profile.singleton_owner_distinct data.entryH data.h data.h_singleton⟩

abbrev MatchingRow (data : SharedEntryData v X p profile) :=
  { i : profile.SingletonRow // i.val ≠ data.s }

abbrev matchingValuation (data : SharedEntryData v X p profile) :
    Valuation data.MatchingRow Good := fun i => v i.val.val

def matchingFloor (data : SharedEntryData v X p profile) : data.MatchingRow → ℝ :=
  fun i => value v i.val.val (X i.val.val)

def matchingCore (_data : SharedEntryData v X p profile) : Finset Good :=
  profile.core \ {p, profile.d}

noncomputable def matchingOld (data : SharedEntryData v X p profile) : Finset Good :=
  profile.oldSingletonGoods \ {data.r, data.h}

theorem matchingCore_subset (data : SharedEntryData v X p profile) :
    data.matchingCore ⊆ profile.core := Finset.sdiff_subset

theorem matchingOld_core_disjoint (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) : Disjoint data.matchingCore data.matchingOld :=
  (profile.oldSingletonGoods_disjoint_core hXd).symm.mono data.matchingCore_subset Finset.sdiff_subset

theorem matching_seed [Fintype Good] (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) :
    ∃ M : Allocation data.MatchingRow Good,
      OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M := by
  classical
  obtain ⟨hra, hrb, hrc⟩ := profile.singleton_owner_distinct data.entryR data.r data.r_singleton
  obtain ⟨hha, hhb, hhc⟩ := profile.singleton_owner_distinct data.entryH data.h data.h_singleton
  have haL := simple_path_avoids_distinct_source data.rPath data.source_a hra
  have hbL := simple_path_avoids_distinct_source data.rPath data.source_b hrb
  have hcL := simple_path_avoids_distinct_source data.rPath data.source_c hrc
  have haR := simple_path_avoids_distinct_source data.hPath data.source_a hha
  have hbR := simple_path_avoids_distinct_source data.hPath data.source_b hhb
  have hcR := simple_path_avoids_distinct_source data.hPath data.source_c hhc
  obtain ⟨perm, hps, hpj, hedgeL, hedgeR, hfix⟩ :=
    disjoint_path_permutation data.rPath data.hPath data.paths_disjoint
  have hpa : perm profile.a = profile.a := hfix profile.a haL haR
  have hpb : perm profile.b = profile.b := hfix profile.b hbL hbR
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcR
  have hjs : data.j ≠ data.s := by
    intro h
    exact data.paths_disjoint data.s data.rPath.finish_mem (h ▸ data.hPath.finish_mem)
  let holder : data.MatchingRow := ⟨data.guardRow, hjs⟩
  let J : Finset Good := {profile.x, profile.beta}
  let M : Allocation data.MatchingRow Good := fun i => if i.val.val = data.j then J else X (perm i.val.val)
  have hMj : M holder = J := by simp [M, holder, guardRow]
  have hordinary (i : data.MatchingRow) (hij : i.val.val ≠ data.j) :
      ∃ g ∈ data.matchingOld, M i = {g} := by
    have hia : perm i.val.val ≠ profile.a :=
      fun h => i.val.property.1 (perm.injective (h.trans hpa.symm))
    have hib : perm i.val.val ≠ profile.b :=
      fun h => i.val.property.2.1 (perm.injective (h.trans hpb.symm))
    have hic : perm i.val.val ≠ profile.c :=
      fun h => i.val.property.2.2 (perm.injective (h.trans hpc.symm))
    let oldRow : profile.SingletonRow := ⟨perm i.val.val, hia, hib, hic⟩
    let g := profile.oldSingleton oldRow
    have hXg : X (perm i.val.val) = {g} := profile.oldSingleton_bundle oldRow
    have hgr : g ≠ data.r := by
      intro h
      have hneq : perm i.val.val ≠ data.entryR :=
        fun heq => i.property (perm.injective (heq.trans hps.symm))
      have hd := hXd hneq
      rw [hXg, data.r_singleton, h] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    have hgh : g ≠ data.h := by
      intro h
      have hneq : perm i.val.val ≠ data.entryH :=
        fun heq => hij (perm.injective (heq.trans hpj.symm))
      have hd := hXd hneq
      rw [hXg, data.h_singleton, h] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    refine ⟨g, ?_, ?_⟩
    · apply Finset.mem_sdiff.mpr
      refine ⟨(profile.mem_oldSingletonGoods g).mpr ⟨oldRow, rfl⟩, ?_⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hgr hgh
    · simpa only [M, ite_eq_right hij] using hXg
  have hJK : J ⊆ data.matchingCore := by
    have hd := profile.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      not_false_eq_true, and_true, not_or] at hd
    intro g hg
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hg
    simp only [matchingCore, ThreePairProfile.core, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases hg with rfl | rfl <;> tauto
  have hMd : DisjointBundles M := by
    intro i k hik
    by_cases hij : i.val.val = data.j
    · have hkj : k.val.val ≠ data.j := by
        intro h
        exact hik (Subtype.ext (Subtype.ext (hij.trans h.symm)))
      obtain ⟨g, hg, hMg⟩ := hordinary k hkj
      rw [show M i = J by simp only [M, ite_eq_left hij], hMg]
      apply Finset.disjoint_singleton_right.mpr
      intro hgJ
      exact Finset.disjoint_left.mp (data.matchingOld_core_disjoint hXd) (hJK hgJ) hg
    · by_cases hkj : k.val.val = data.j
      · have hMjk : M k = J := by simp only [M, ite_eq_left hkj]
        obtain ⟨g, hg, hMg⟩ := hordinary i hij
        rw [hMjk, hMg]
        apply Finset.disjoint_singleton_left.mpr
        intro hgJ
        exact Finset.disjoint_left.mp (data.matchingOld_core_disjoint hXd) (hJK hgJ) hg
      · have hne : perm i.val.val ≠ perm k.val.val := by
          intro h
          exact hik (Subtype.ext (Subtype.ext (perm.injective h)))
        simpa only [M, ite_eq_right hij, ite_eq_right hkj] using hXd hne
  refine ⟨M, ⟨hMd, ?_, ?_, ?_⟩⟩
  · intro i
    change value v i.val.val (X i.val.val) ≤ value v i.val.val (M i)
    by_cases hij : i.val.val = data.j
    · simpa only [M, ite_eq_left hij, hij, J] using data.gain_j.le
    · rw [show M i = X (perm i.val.val) by simp only [M, ite_eq_right hij]]
      by_cases hiL : i.val.val ∈ data.rVertices
      · exact (hedgeL i.val.val hiL i.property).le
      · by_cases hiR : i.val.val ∈ data.hVertices
        · exact (hedgeR i.val.val hiR hij).le
        · rw [hfix i.val.val hiL hiR]
  · have hxβ : profile.x ≠ profile.beta := goods_ne_of_distinct_bundles X hXd profile.ab
      (by simp [profile.bundle_a]) (by simp [profile.bundle_b])
    refine ⟨holder, ?_, ?_, ?_⟩
    · simp [hMj, J, hxβ]
    · rw [hMj]
      exact hJK
    · intro i hi
      apply hordinary i
      intro h
      exact hi (Subtype.ext (Subtype.ext h))
  · intro g hg
    obtain ⟨hgOld, hgEntries⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨oldRow, hOld⟩ := (profile.mem_oldSingletonGoods g).mp hgOld
    let z := perm.symm oldRow.val
    have hzperm : perm z = oldRow.val := perm.apply_symm_apply _
    have hza : z ≠ profile.a := by
      intro h
      exact oldRow.property.1 (hzperm.symm.trans ((congrArg perm h).trans hpa))
    have hzb : z ≠ profile.b := by
      intro h
      exact oldRow.property.2.1 (hzperm.symm.trans ((congrArg perm h).trans hpb))
    have hzc : z ≠ profile.c := by
      intro h
      exact oldRow.property.2.2 (hzperm.symm.trans ((congrArg perm h).trans hpc))
    have hzs : z ≠ data.s := by
      intro h
      have hrow : oldRow.val = data.entryR := hzperm.symm.trans ((congrArg perm h).trans hps)
      have hX : X oldRow.val = {data.r} := by rw [hrow, data.r_singleton]
      have hgr : g = data.r := hOld.symm.trans (profile.oldSingleton_eq oldRow data.r hX)
      exact hgEntries (by simp [hgr])
    have hzj : z ≠ data.j := by
      intro h
      have hrow : oldRow.val = data.entryH := hzperm.symm.trans ((congrArg perm h).trans hpj)
      have hX : X oldRow.val = {data.h} := by rw [hrow, data.h_singleton]
      have hgh : g = data.h := hOld.symm.trans (profile.oldSingleton_eq oldRow data.h hX)
      exact hgEntries (by simp [hgh])
    let i : data.MatchingRow := ⟨⟨z, hza, hzb, hzc⟩, hzs⟩
    refine ⟨i, ?_⟩
    change (if z = data.j then J else X (perm z)) = {g}
    rw [ite_eq_right hzj, hzperm, profile.oldSingleton_bundle oldRow, hOld]

theorem exists_optimal_matching [Fintype Good] (data : SharedEntryData v X p profile)
    (hXd : DisjointBundles X) :
    ∃ M : Allocation data.MatchingRow Good,
      OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M ∧
      OnePairSumMaximal data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M := by
  obtain ⟨M, hM⟩ := data.matching_seed hXd
  exact exists_sum_maximal_one_pair data.matchingValuation data.matchingCore data.matchingOld
    data.matchingFloor M hM

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.matching_seed
#print axioms EFXExcessFour.SharedEntryData.exists_optimal_matching
