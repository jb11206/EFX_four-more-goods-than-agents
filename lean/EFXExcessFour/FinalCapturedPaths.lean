module

public import EFXExcessFour.FinalCaptureInventory
public import EFXExcessFour.FinalPairDispatch

/-!
# The captured matching gives the two final physical paths

The released old goods are exactly r, h, and z. The three recipients of
core blocks are exactly the fixed row, the original maximizing holder,
and the capture guard. The finite assignment decomposition therefore
applies to the actual captured allocation, with no path-length bound.
-/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData
namespace FinalCapture

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}
variable {data : SharedEntryData v X p profile}
variable {M : Allocation data.MatchingRow Good} {t : data.MatchingRow}

theorem extended_assignment_shape (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    ∀ i : profile.SingletonRow,
      CoreRecipient profile.oldSingleton (data.extendMatching cap.N) i ∨
        ∃ j : profile.SingletonRow, data.extendMatching cap.N i = {profile.oldSingleton j} := by
  intro i
  by_cases his : i.val = data.s
  · left
    apply data.core_block_is_core_recipient hXd
    have hi : i = data.fixedRow := Subtype.ext his
    rw [hi, data.extendMatching_fixed]
    exact data.fixed_pair_subset_core
  · let row : data.MatchingRow := ⟨i, his⟩
    have hYi : data.extendMatching cap.N i = cap.N row := data.extendMatching_other cap.N row
    rcases cap.block_shape ht row with ⟨_, hcore⟩ | ⟨g, hg, hNi⟩
    · left
      apply data.core_block_is_core_recipient hXd
      rw [hYi]
      exact hcore.trans data.matchingCore_subset
    · right
      obtain ⟨j, hj⟩ := (profile.mem_oldSingletonGoods g).mp (Finset.mem_sdiff.mp hg).1
      exact ⟨j, hYi.trans (hNi.trans (congrArg (fun z : Good => ({z} : Finset Good)) hj.symm))⟩

/-- Core recipients are identified by their physical nonempty blocks,
using disjointness of the actual shifted allocation. -/
theorem extended_core_recipients (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    ∀ i : profile.SingletonRow,
      CoreRecipient profile.oldSingleton (data.extendMatching cap.N) i ↔
        i = data.fixedRow ∨ i = t.val ∨ i = cap.guard.val := by
  intro i
  constructor
  · intro hcore
    by_cases his : i.val = data.s
    · exact Or.inl (Subtype.ext his)
    · let row : data.MatchingRow := ⟨i, his⟩
      rcases (cap.shift.blocks (cap.N row)).mp ⟨row, rfl⟩ with hD | ⟨j, _, hj⟩
      · have hrow : cap.N row = cap.pair := hD
        have hnonempty : cap.pair.Nonempty := Finset.card_pos.mp (by rw [cap.pair_card ht]; decide)
        obtain ⟨g, hg⟩ := hnonempty
        have heq : row = cap.guard := by
          by_contra hne
          exact Finset.disjoint_left.mp (cap.shift.disjoint hne)
            (by simpa only [hrow] using hg) (by simpa only [cap.guard_bundle] using hg)
        exact Or.inr (Or.inr (congrArg Subtype.val heq))
      · by_cases hjt : j = t
        · subst j
          have hnonempty : (M t).Nonempty := Finset.card_pos.mp (by rw [ht.1]; decide)
          obtain ⟨g, hg⟩ := hnonempty
          have heq : row = t := by
            by_contra hne
            exact Finset.disjoint_left.mp (cap.shift.disjoint hne)
              (by simpa only [← hj] using hg) (by simpa only [cap.holder_bundle] using hg)
          exact Or.inr (Or.inl (congrArg Subtype.val heq))
        · obtain ⟨g, hg, hMj⟩ := ht.2.2 j hjt
          obtain ⟨k, hk⟩ := (profile.mem_oldSingletonGoods g).mp (Finset.mem_sdiff.mp hg).1
          apply False.elim
          apply hcore k
          rw [data.extendMatching_other cap.N row, ← hj, hMj, hk]
          simp
  · rintro (rfl | rfl | rfl)
    · apply data.core_block_is_core_recipient hXd
      rw [data.extendMatching_fixed]
      exact data.fixed_pair_subset_core
    · apply data.core_block_is_core_recipient hXd
      rw [data.extendMatching_other, cap.holder_bundle]
      exact ht.2.1.trans data.matchingCore_subset
    · apply data.core_block_is_core_recipient hXd
      rw [data.extendMatching_other, cap.guard_bundle]
      exact cap.pair_subset.trans data.matchingCore_subset

theorem extended_other_core_pair (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (i : profile.SingletonRow)
    (hi : CoreRecipient profile.oldSingleton (data.extendMatching cap.N) i)
    (his : i ≠ data.fixedRow) :
    (data.extendMatching cap.N i).card = 2 ∧ data.extendMatching cap.N i ⊆ data.matchingCore := by
  rcases (cap.extended_core_recipients hXd ht i).mp hi with h | rfl | rfl
  · exact (his h).elim
  · rw [data.extendMatching_other, cap.holder_bundle]
    exact ⟨ht.1, ht.2.1⟩
  · rw [data.extendMatching_other, cap.guard_bundle]
    exact ⟨cap.pair_card ht, cap.pair_subset⟩

/-- The fourth released good is a core good, so the missing old labels
are precisely the original owners of r, h, and the captured singleton z. -/
theorem extended_free_old (cap : FinalCapture data M t)
    (hXd : DisjointBundles X)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (zrow : profile.SingletonRow) (hzrow : profile.oldSingleton zrow = cap.z) :
    ∀ i : profile.SingletonRow,
      Free (data.extendMatching cap.N) (profile.oldSingleton i) ↔
        i = data.entryHRow ∨ i = data.entryRRow ∨ i = zrow := by
  have hR : profile.oldSingleton data.entryRRow = data.r :=
    profile.oldSingleton_eq data.entryRRow data.r data.r_singleton
  have hH : profile.oldSingleton data.entryHRow = data.h :=
    profile.oldSingleton_eq data.entryHRow data.h data.h_singleton
  have hinv := cap.residual_inventory hXd hM ht
  intro i
  constructor
  · intro hfree
    have hreleased : profile.oldSingleton i ∈ ({data.r, data.h, cap.z, cap.g} : Finset Good) := by
      rcases hinv.covers (profile.oldSingleton i) with h | ⟨j, hj⟩
      · exact h
      · exact (hfree j hj).elim
    simp only [Finset.mem_insert, Finset.mem_singleton] at hreleased
    rcases hreleased with h | h | h | h
    · exact Or.inr (Or.inl (profile.oldSingleton_injective hXd (h.trans hR.symm)))
    · exact Or.inl (profile.oldSingleton_injective hXd (h.trans hH.symm))
    · exact Or.inr (Or.inr (profile.oldSingleton_injective hXd (h.trans hzrow.symm)))
    · apply False.elim
      apply profile.oldSingleton_outside_core hXd i
      rw [h]
      exact data.matchingCore_subset (Finset.mem_sdiff.mp cap.g_remaining).1
  · intro hroot j hj
    apply Finset.disjoint_left.mp (hinv.released_disjoint j) _ hj
    rcases hroot with rfl | rfl | rfl
    · simp [hH]
    · simp [hR]
    · simp [hzrow]

variable [Fintype Good]

set_option maxHeartbeats 1000000 in
/-- Once the actual captured singleton exposes the fixed row, the three
old-good paths produce the two physical endpoints of the final dispatch.
The original maximizing pair is retained at one of those endpoints by
the exact three-recipient classification above. -/
theorem final_captured_paths_contradiction (cap : FinalCapture data M t)
    (hv : Positive v) (hgeneric : Generic v)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (ht : OnePairShape data.matchingCore data.matchingOld M t)
    (hexposed : value v data.s {p, profile.d} < v data.s cap.z)
    (hcq : Relation.ReflTransGen (Envy v X) profile.c data.q)
    (hHye : ∀ k, Relation.ReflTransGen (Envy v X) data.entryH k →
      value v k {profile.y, profile.e} ≤ value v k (X k))
    (hHbe : ∀ k, Relation.ReflTransGen (Envy v X) data.entryH k →
      value v k {profile.beta, profile.e} ≤ value v k (X k))
    (hbefore : profile.b < t.val.val)
    (hbest : BestPairWithin v t.val.val data.matchingCore (M t)) : False := by
  classical
  obtain ⟨zrow, hzrow⟩ :=
    (profile.mem_oldSingletonGoods cap.z).mp (Finset.mem_sdiff.mp cap.z_old).1
  have hR : profile.oldSingleton data.entryRRow = data.r :=
    profile.oldSingleton_eq data.entryRRow data.r data.r_singleton
  have hH : profile.oldSingleton data.entryHRow = data.h :=
    profile.oldSingleton_eq data.entryHRow data.h data.h_singleton
  have hhr : data.entryHRow ≠ data.entryRRow := by
    intro h
    have heq : data.h = data.r := hH.symm.trans ((congrArg profile.oldSingleton h).trans hR)
    exact data.goods_distinct hXd heq.symm
  have hhz : data.entryHRow ≠ zrow := by
    intro h
    have heq : data.h = cap.z := hH.symm.trans ((congrArg profile.oldSingleton h).trans hzrow)
    exact cap.z_ne_h heq.symm
  have hrz : data.entryRRow ≠ zrow := by
    intro h
    have heq : data.r = cap.z := hR.symm.trans ((congrArg profile.oldSingleton h).trans hzrow)
    exact cap.z_ne_r heq.symm
  have hfloor : ∀ i : profile.SingletonRow,
      value (profile.singletonValuation v) i {profile.oldSingleton i} ≤
        value (profile.singletonValuation v) i (data.extendMatching cap.N i) := by
    intro i
    change value v i.val {profile.oldSingleton i} ≤ value v i.val (data.extendMatching cap.N i)
    rw [← profile.oldSingleton_bundle i]
    exact cap.extended_floor hM i
  have hs : CoreRecipient profile.oldSingleton (data.extendMatching cap.N) data.fixedRow :=
    (cap.extended_core_recipients hXd ht data.fixedRow).mpr (Or.inl rfl)
  have hsupport_s : ¬ Relation.ReflTransGen
      (Envy (profile.singletonValuation v) (fun k => {profile.oldSingleton k}))
      data.entryHRow data.fixedRow := by
    intro h
    have hglobal : Relation.ReflTransGen (Envy v X) data.entryH data.s :=
      profile.singleton_old_reachable v h
    exact data.not_c_s (data.h_supported_c_reached data.s hglobal)
  have hexposedOld :
      value (profile.singletonValuation v) data.fixedRow {profile.oldSingleton data.fixedRow} <
        profile.singletonValuation v data.fixedRow (profile.oldSingleton zrow) := by
    change value v data.s {profile.oldSingleton data.fixedRow} < v data.s (profile.oldSingleton zrow)
    rw [hzrow, ← profile.oldSingleton_bundle data.fixedRow]
    exact data.gain_s.trans hexposed
  obtain ⟨i, j, left, right, hi, hj, his, hjs, hij, pr, ph, hpaths,
    _hsLeft, _hzLeft, _hperm, hgainI, hgainJ⟩ :=
    three_old_roots_two_final_paths (profile.singletonValuation v)
      (profile.singletonValuation_generic v hgeneric) profile.oldSingleton
      (profile.oldSingleton_injective hXd) (data.extendMatching cap.N)
      (cap.extended_disjoint hXd ht) (cap.extended_assignment_shape hXd ht) hfloor
      (profile.singleton_old_acyclic v hXd hXe hmax)
      data.entryHRow data.entryRRow zrow data.fixedRow data.entryHRow
      hhr hhz hrz (cap.extended_free_old hXd hM ht zrow hzrow) hs
      Relation.ReflTransGen.refl hsupport_s hexposedOld
  have hiPair := cap.extended_other_core_pair hXd ht i hi his
  have hjPair := cap.extended_other_core_pair hXd ht j hj hjs
  have htEndpoint : t.val = i ∨ t.val = j := by
    rcases (cap.extended_core_recipients hXd ht i).mp hi with h | hit | hig
    · exact (his h).elim
    · exact Or.inl hit.symm
    · rcases (cap.extended_core_recipients hXd ht j).mp hj with h | hjt | hjg
      · exact (hjs h).elim
      · exact Or.inr hjt.symm
      · exact (hij (hig.trans hjg.symm)).elim
  have hretained :
      (t.val.val = i.val ∧ M t = data.extendMatching cap.N i) ∨
        (t.val.val = j.val ∧ M t = data.extendMatching cap.N j) := by
    rcases htEndpoint with h | h
    · refine Or.inl ⟨congrArg Subtype.val h, ?_⟩
      rw [← h, data.extendMatching_other, cap.holder_bundle]
    · refine Or.inr ⟨congrArg Subtype.val h, ?_⟩
      rw [← h, data.extendMatching_other, cap.holder_bundle]
  have prGlobal : SimpleDirectedPath (Envy v X) data.entryR i.val (left.map Subtype.val) :=
    profile.singleton_old_path v pr
  have phGlobal : SimpleDirectedPath (Envy v X) data.entryH j.val (right.map Subtype.val) :=
    profile.singleton_old_path v ph
  have hpathsGlobal : ∀ k, k ∈ left.map Subtype.val → k ∈ right.map Subtype.val → False := by
    intro k hkL hkR
    obtain ⟨a, ha, hak⟩ := List.mem_map.mp hkL
    obtain ⟨b, hb, hbk⟩ := List.mem_map.mp hkR
    have hab : a = b := Subtype.ext (hak.trans hbk.symm)
    subst b
    exact hpaths a ha hb
  have hgainI' : value v i.val (X i.val) < value v i.val (data.extendMatching cap.N i) := by
    change value v i.val {profile.oldSingleton i} < value v i.val (data.extendMatching cap.N i) at hgainI
    simpa only [← profile.oldSingleton_bundle i] using hgainI
  have hgainJ' : value v j.val (X j.val) < value v j.val (data.extendMatching cap.N j) := by
    change value v j.val {profile.oldSingleton j} < value v j.val (data.extendMatching cap.N j) at hgainJ
    simpa only [← profile.oldSingleton_bundle j] using hgainJ
  exact final_two_pair_dispatch v hv X hXd hXe hmax p profile data hnone hcq hHye hHbe
    i.val j.val (left.map Subtype.val) (right.map Subtype.val) prGlobal phGlobal hpathsGlobal
    (data.extendMatching cap.N i) (data.extendMatching cap.N j) hiPair.2 hjPair.2
    hiPair.1 hjPair.1 (cap.extended_disjoint hXd ht hij) hgainI' hgainJ'
    t.val.val (M t) (data.matching_holder_h_support hgeneric hXd hXe hmax M hM t ht)
    hretained hbefore hbest

end FinalCapture
end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.FinalCapture.extended_core_recipients
#print axioms EFXExcessFour.SharedEntryData.FinalCapture.extended_free_old
#print axioms EFXExcessFour.SharedEntryData.FinalCapture.final_captured_paths_contradiction
