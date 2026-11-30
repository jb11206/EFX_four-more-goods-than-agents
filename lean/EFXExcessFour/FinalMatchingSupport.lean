module

public import EFXExcessFour.FinalMatchingInventory

/-!
# Every feasible variable pair has actual h support

The two missing old singleton labels and the two core recipients determine
the endpoints of the old-good paths. The h root cannot lead to the fixed
row because c reaches its old owner and cannot reach that fixed row.
-/

@[expose] public section

namespace EFXExcessFour

namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem matching_holder_strict_gain (data : SharedEntryData v X p profile)
    (hgeneric : Generic v) (hXd : DisjointBundles X)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    value v t.val.val (X t.val.val) < value v t.val.val (M t) := by
  have hcore : CoreRecipient profile.oldSingleton (data.extendMatching M) t.val :=
    (data.extendMatching_core_recipients hXd M hM t ht t.val).mpr (Or.inr rfl)
  have hstrict := core_recipient_strict_old_gain (profile.singletonValuation v)
    (profile.singletonValuation_generic v hgeneric) profile.oldSingleton
    (data.extendMatching M) (data.extendMatching_floor M hM) t.val hcore
  change value v t.val.val {profile.oldSingleton t.val} <
    value v t.val.val (data.extendMatching M t.val) at hstrict
  simpa only [← profile.oldSingleton_bundle t.val, data.extendMatching_other M t] using hstrict

theorem matching_holder_h_support (data : SharedEntryData v X p profile)
    (hgeneric : Generic v) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    Relation.ReflTransGen (Envy v X) data.entryH t.val.val := by
  classical
  let Y := data.extendMatching M
  have hYd := data.extendMatching_disjoint hXd M hM
  have hshape := data.extendMatching_shape hXd M hM
  have hfloor := data.extendMatching_floor M hM
  have hacyclic := old_assignment_acyclic (profile.singletonValuation v)
    (profile.singletonValuation_generic v hgeneric) profile.oldSingleton
    (profile.oldSingleton_injective hXd) Y hfloor (profile.singleton_old_acyclic v hXd hXe hmax)
  have hfree : Free Y (profile.oldSingleton data.entryHRow) :=
    (data.extendMatching_free_old hXd M hM data.entryHRow).mpr (Or.inr rfl)
  obtain ⟨i, hi, hpath⟩ := missing_old_good_reaches_core profile.oldSingleton Y hYd hshape
    hacyclic data.entryHRow hfree
  have hstrict : ∀ a b, OldAssignmentArrow profile.oldSingleton Y a b →
      Envy (profile.singletonValuation v) (fun k => {profile.oldSingleton k}) a b :=
    fun _ _ h => old_assignment_arrow_strict (profile.singletonValuation v)
      (profile.singletonValuation_generic v hgeneric) profile.oldSingleton
      (profile.oldSingleton_injective hXd) Y hfloor h
  have holdPath := Relation.ReflTransGen.mono hstrict _ _ hpath
  have hglobal : Relation.ReflTransGen (Envy v X) data.entryH i.val :=
    profile.singleton_old_reachable v holdPath
  rcases (data.extendMatching_core_recipients hXd M hM t ht i).mp hi with his | hit
  · have hcis : Relation.ReflTransGen (Envy v X) profile.c data.s := by
      have hentry : Envy v X profile.c data.entryH := by
        change value v profile.c (X profile.c) < value v profile.c (X data.entryH)
        rw [data.h_singleton, value_singleton]
        exact data.gain_h_c
      have hglobal' : Relation.ReflTransGen (Envy v X) data.entryH data.s := by
        simpa only [his, fixedRow] using hglobal
      exact Relation.ReflTransGen.head hentry hglobal'
    exact (data.not_c_s hcis).elim
  · simpa only [hit] using hglobal

theorem matching_holder_c_reached (data : SharedEntryData v X p profile)
    (hgeneric : Generic v) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X)
    (M : Allocation data.MatchingRow Good)
    (hM : OnePairMatching data.matchingValuation data.matchingCore data.matchingOld data.matchingFloor M)
    (t : data.MatchingRow) (ht : OnePairShape data.matchingCore data.matchingOld M t) :
    Relation.ReflTransGen (Envy v X) profile.c t.val.val := by
  have hentry : Envy v X profile.c data.entryH := by
    change value v profile.c (X profile.c) < value v profile.c (X data.entryH)
    rw [data.h_singleton, value_singleton]
    exact data.gain_h_c
  exact Relation.ReflTransGen.head hentry (data.matching_holder_h_support hgeneric hXd hXe hmax M hM t ht)

end SharedEntryData

end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.matching_holder_strict_gain
#print axioms EFXExcessFour.SharedEntryData.matching_holder_h_support
