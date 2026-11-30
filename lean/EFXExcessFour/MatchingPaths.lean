module

public import EFXExcessFour.Cycles

/-!
# Disjoint old-envy paths from physical singleton assignments

Each old singleton has an injectively labelled physical good. A new disjoint
assignment gives each row either one old singleton or a block containing no
old singleton good. Missing old goods are the roots and recipients of blocks
without old goods are the sinks. Genericity and the actual old utility floors
turn each nonidentity reassignment into a strict old-envy arrow.

The decomposition below works for any finite number of rows and roots. In
particular it applies both before capture (two released old goods) and after
capture (three released old goods). Self-matched rows are isolated.
-/

@[expose] public section

namespace EFXExcessFour

def OldAssignmentArrow {Agent Good : Type*} (old : Agent → Good)
    (Y : Allocation Agent Good) (i j : Agent) : Prop :=
  i ≠ j ∧ Y i = {old j}

def SelfMatched {Agent Good : Type*} (old : Agent → Good)
    (Y : Allocation Agent Good) (i : Agent) : Prop := Y i = {old i}

def CoreRecipient {Agent Good : Type*} (old : Agent → Good)
    (Y : Allocation Agent Good) (i : Agent) : Prop := ∀ j, old j ∉ Y i

/-- Reversing all arrows reverses any finite reachability witness. -/
theorem reverse_reachable {Vertex : Type*} (Edge : Vertex → Vertex → Prop)
    {a b : Vertex} (h : Relation.ReflTransGen (fun x y => Edge y x) a b) :
    Relation.ReflTransGen Edge b a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head edge _path ih => exact ih.tail edge

theorem reachable_into_source_eq {Vertex : Type*} (Edge : Vertex → Vertex → Prop)
    {a b : Vertex} (hsource : ∀ x, ¬ Edge x b)
    (h : Relation.ReflTransGen Edge a b) : a = b := by
  rcases h.cases_tail with heq | ⟨x, _, hxb⟩
  · exact heq.symm
  · exact (hsource x hxb).elim

theorem reachable_from_sink_eq {Vertex : Type*} (Edge : Vertex → Vertex → Prop)
    {a b : Vertex} (hsink : ∀ x, ¬ Edge a x)
    (h : Relation.ReflTransGen Edge a b) : a = b := by
  rcases h.cases_head with heq | ⟨x, hax, _⟩
  · exact heq
  · exact (hsink x hax).elim

/-- In-degree at most one makes a source ancestor unique. -/
theorem unique_source_ancestor {Vertex : Type*} (Edge : Vertex → Vertex → Prop)
    (hfanin : ∀ a b c, Edge a c → Edge b c → a = b)
    {a b finish : Vertex} (ha : ∀ x, ¬ Edge x a) (hb : ∀ x, ¬ Edge x b)
    (pa : Relation.ReflTransGen Edge a finish)
    (pb : Relation.ReflTransGen Edge b finish) : a = b := by
  revert pb
  induction pa with
  | refl =>
      intro pb
      exact (reachable_into_source_eq Edge ha pb).symm
  | @tail c d previous edge ih =>
      intro pb
      rcases pb.cases_tail with heq | ⟨c', previous', edge'⟩
      · subst d
        exact (hb c edge).elim
      · have heq : c = c' := hfanin c c' d edge edge'
        subst c'
        exact ih previous'

/-- Out-degree at most one makes a terminal descendant unique. -/
theorem unique_terminal_descendant {Vertex : Type*} (Edge : Vertex → Vertex → Prop)
    (hfanout : ∀ a b c, Edge a b → Edge a c → b = c)
    {start a b : Vertex} (ha : ∀ x, ¬ Edge a x) (hb : ∀ x, ¬ Edge b x)
    (pa : Relation.ReflTransGen Edge start a)
    (pb : Relation.ReflTransGen Edge start b) : a = b := by
  apply unique_source_ancestor (fun x y => Edge y x)
    (fun a b c hca hcb => hfanout c a b hca hcb) ha hb
  · exact reverse_reachable (fun x y => Edge y x) pa
  · exact reverse_reachable (fun x y => Edge y x) pb

/-- Every reachable vertex lies on the simple path ending at a sink when
there is at most one outgoing arrow at each row. -/
theorem SimpleDirectedPath.covers_reachable_to_sink
    {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
    (hfanout : ∀ a b c, Edge a b → Edge a c → b = c)
    {start finish : Vertex} {vertices : List Vertex}
    (path : SimpleDirectedPath Edge start finish vertices)
    (hsink : ∀ x, ¬ Edge finish x) :
    ∀ x, Relation.ReflTransGen Edge start x → x ∈ vertices := by
  revert hsink
  induction path with
  | single a =>
      intro hsink x hx
      have heq := reachable_from_sink_eq Edge hsink hx
      simp [heq]
  | @cons a b c vertices edge _tail _fresh ih =>
      intro hsink x hx
      rcases hx.cases_head with heq | ⟨d, had, hdx⟩
      · simp [← heq]
      · have heq : b = d := hfanout a b d edge had
        subst d
        exact List.mem_cons_of_mem a (ih hsink x hdx)

/-- Every vertex in a finite acyclic graph reaches a sink. -/
theorem finite_terminal_descendant {Vertex : Type*} [Fintype Vertex]
    (Edge : Vertex → Vertex → Prop) (hacyclic : DirectedAcyclic Edge)
    (start : Vertex) :
    ∃ finish, (∀ x, ¬ Edge finish x) ∧ Relation.ReflTransGen Edge start finish := by
  have hrev : DirectedAcyclic (fun x y => Edge y x) := by
    intro a b hba hab
    exact hacyclic b a hba (reverse_reachable Edge hab)
  obtain ⟨finish, hsink, hpath⟩ :=
    finite_source_ancestor (fun x y => Edge y x) hrev start
  exact ⟨finish, hsink, reverse_reachable Edge hpath⟩

theorem old_assignment_fanout {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (hinj : Function.Injective old)
    (Y : Allocation Agent Good) :
    ∀ a b c, OldAssignmentArrow old Y a b → OldAssignmentArrow old Y a c → b = c := by
  intro a b c hab hac
  apply hinj
  have hsingle : ({old b} : Finset Good) = {old c} := hab.2.symm.trans hac.2
  simpa only [Finset.singleton_inj] using hsingle

theorem old_assignment_fanin {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (Y : Allocation Agent Good) (hY : DisjointBundles Y) :
    ∀ a b c, OldAssignmentArrow old Y a c → OldAssignmentArrow old Y b c → a = b := by
  intro a b c hac hbc
  by_contra hab
  have hca : old c ∈ Y a := by simp [hac.2]
  have hcb : old c ∈ Y b := by simp [hbc.2]
  exact Finset.disjoint_left.mp (hY hab) hca hcb

theorem missing_old_good_is_source {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (Y : Allocation Agent Good) (root : Agent)
    (hroot : Free Y (old root)) : ∀ i, ¬ OldAssignmentArrow old Y i root := by
  intro i hi
  exact hroot i (by simp [hi.2])

theorem core_recipient_is_sink {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (Y : Allocation Agent Good) (sink : Agent)
    (hsink : CoreRecipient old Y sink) : ∀ i, ¬ OldAssignmentArrow old Y sink i := by
  intro i hi
  exact hsink i (by simp [hi.2])

theorem self_matched_is_source {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (Y : Allocation Agent Good) (hY : DisjointBundles Y)
    (i : Agent) (hi : SelfMatched old Y i) : ∀ j, ¬ OldAssignmentArrow old Y j i := by
  intro j hji
  have hmemj : old i ∈ Y j := by simp [hji.2]
  have hmemi : old i ∈ Y i := hi.symm ▸ Finset.mem_singleton_self (old i)
  exact Finset.disjoint_left.mp (hY hji.1) hmemj hmemi

theorem self_matched_is_sink {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (hinj : Function.Injective old)
    (Y : Allocation Agent Good) (i : Agent) (hi : SelfMatched old Y i) :
    ∀ j, ¬ OldAssignmentArrow old Y i j := by
  intro j hij
  have hsingle : ({old i} : Finset Good) = {old j} := hi.symm.trans hij.2
  have hold : old i = old j := by simpa only [Finset.singleton_inj] using hsingle
  exact hij.1 (hinj hold)

/-- A nonidentity singleton reassignment satisfying its true old floor is
an actual strict old-envy arrow, by genericity. -/
theorem old_assignment_arrow_strict {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v)
    (old : Agent → Good) (hinj : Function.Injective old) (Y : Allocation Agent Good)
    (hfloor : ∀ i, value v i {old i} ≤ value v i (Y i))
    {i j : Agent} (hij : OldAssignmentArrow old Y i j) :
    Envy v (fun k => {old k}) i j := by
  have hne : ({old i} : Finset Good) ≠ {old j} := by
    intro hsingle
    apply hij.1
    apply hinj
    simpa only [Finset.singleton_inj] using hsingle
  have hbound : value v i {old i} ≤ v i (old j) := by
    simpa [hij.2] using hfloor i
  have hstrict := reassigned_singleton_strict v hgeneric i {old i} (old j) hne hbound
  simpa [Envy] using hstrict

theorem old_assignment_acyclic {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v)
    (old : Agent → Good) (hinj : Function.Injective old) (Y : Allocation Agent Good)
    (hfloor : ∀ i, value v i {old i} ≤ value v i (Y i))
    (hold : DirectedAcyclic (Envy v (fun k => {old k}))) :
    DirectedAcyclic (OldAssignmentArrow old Y) := by
  have hsub : OldAssignmentArrow old Y ≤ Envy v (fun k => {old k}) :=
    fun _ _ h => old_assignment_arrow_strict v hgeneric old hinj Y hfloor h
  intro a b hab hreturn
  exact hold a b (hsub a b hab) (Relation.ReflTransGen.mono hsub b a hreturn)

/-- A core endpoint satisfying its old floor strictly improves: its bundle
omits its own old physical good and therefore differs from its old singleton. -/
theorem core_recipient_strict_old_gain {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v)
    (old : Agent → Good) (Y : Allocation Agent Good)
    (hfloor : ∀ i, value v i {old i} ≤ value v i (Y i))
    (i : Agent) (hi : CoreRecipient old Y i) :
    value v i {old i} < value v i (Y i) := by
  apply lt_of_le_of_ne (hfloor i)
  intro heq
  have hsets : ({old i} : Finset Good) = Y i := hgeneric i heq
  apply hi i
  rw [← hsets]
  simp

theorem old_assignment_source_classification {Agent Good : Type*} [DecidableEq Good]
    (old : Agent → Good) (hinj : Function.Injective old) (Y : Allocation Agent Good)
    (hshape : ∀ i, CoreRecipient old Y i ∨ ∃ j, Y i = {old j})
    (i : Agent) (hi : ∀ j, ¬ OldAssignmentArrow old Y j i) :
    Free Y (old i) ∨ SelfMatched old Y i := by
  classical
  by_cases hself : SelfMatched old Y i
  · exact Or.inr hself
  · apply Or.inl
    intro j hmem
    rcases hshape j with hcore | ⟨k, hjk⟩
    · exact hcore i hmem
    · have hold : old i = old k := by simpa [hjk] using hmem
      have hik : i = k := hinj hold
      subst k
      by_cases hji : j = i
      · subst j
        exact hself hjk
      · exact hi j ⟨hji, hjk⟩

theorem old_assignment_sink_classification {Agent Good : Type*}
    (old : Agent → Good) (Y : Allocation Agent Good)
    (hshape : ∀ i, CoreRecipient old Y i ∨ ∃ j, Y i = {old j})
    (i : Agent) (hi : ∀ j, ¬ OldAssignmentArrow old Y i j) :
    CoreRecipient old Y i ∨ SelfMatched old Y i := by
  classical
  rcases hshape i with hcore | ⟨j, hij⟩
  · exact Or.inl hcore
  · by_cases heq : i = j
    · subst j
      exact Or.inr hij
    · exact (hi j ⟨heq, hij⟩).elim

/-- A missing old good starts a path ending at a core recipient. -/
theorem missing_old_good_reaches_core {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Good]
    (old : Agent → Good) (Y : Allocation Agent Good) (hY : DisjointBundles Y)
    (hshape : ∀ i, CoreRecipient old Y i ∨ ∃ j, Y i = {old j})
    (hacyclic : DirectedAcyclic (OldAssignmentArrow old Y))
    (root : Agent) (hroot : Free Y (old root)) :
    ∃ sink, CoreRecipient old Y sink ∧
      Relation.ReflTransGen (OldAssignmentArrow old Y) root sink := by
  obtain ⟨sink, hsink, hpath⟩ :=
    finite_terminal_descendant (OldAssignmentArrow old Y) hacyclic root
  rcases old_assignment_sink_classification old Y hshape sink hsink with hcore | hself
  · exact ⟨sink, hcore, hpath⟩
  · have heq : root = sink := reachable_into_source_eq (OldAssignmentArrow old Y)
      (self_matched_is_source old Y hY sink hself) hpath
    subst sink
    exact (hroot root (hself.symm ▸ Finset.mem_singleton_self (old root))).elim

/-- Each core recipient is reached from the owner of a missing old good. -/
theorem core_reached_from_missing_old_good {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Good]
    (old : Agent → Good) (hinj : Function.Injective old) (Y : Allocation Agent Good)
    (hshape : ∀ i, CoreRecipient old Y i ∨ ∃ j, Y i = {old j})
    (hacyclic : DirectedAcyclic (OldAssignmentArrow old Y))
    (sink : Agent) (hsink : CoreRecipient old Y sink) :
    ∃ root, Free Y (old root) ∧
      Relation.ReflTransGen (OldAssignmentArrow old Y) root sink := by
  obtain ⟨root, hroot, hpath⟩ :=
    finite_source_ancestor (OldAssignmentArrow old Y) hacyclic sink
  rcases old_assignment_source_classification old hinj Y hshape root hroot with hfree | hself
  · exact ⟨root, hfree, hpath⟩
  · have heq : root = sink := reachable_from_sink_eq (OldAssignmentArrow old Y)
      (self_matched_is_sink old hinj Y root hself) hpath
    subst sink
    exact (hsink root (hself.symm ▸ Finset.mem_singleton_self (old root))).elim

/-- Complete path decomposition of the physical old-singleton assignment.
It gives a bijection between missing goods' old owners and core recipients,
with pairwise vertex-disjoint paths. Every non-self-matched row occurs on one
of the paths, and every path arrow is an actual strict old-envy arrow. -/
theorem old_singleton_assignment_path_decomposition {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v)
    (old : Agent → Good) (hinj : Function.Injective old)
    (Y : Allocation Agent Good) (hY : DisjointBundles Y)
    (hshape : ∀ i, CoreRecipient old Y i ∨ ∃ j, Y i = {old j})
    (hfloor : ∀ i, value v i {old i} ≤ value v i (Y i))
    (hold : DirectedAcyclic (Envy v (fun k => {old k}))) :
    ∃ (e : {r : Agent // Free Y (old r)} ≃ {t : Agent // CoreRecipient old Y t})
      (vertices : {r : Agent // Free Y (old r)} → List Agent),
      (∀ r, SimpleDirectedPath (OldAssignmentArrow old Y) r.val (e r).val (vertices r)) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → ∀ i, i ∈ vertices r₁ → i ∈ vertices r₂ → False) ∧
      (∀ i, ¬ SelfMatched old Y i → ∃ r, i ∈ vertices r) ∧
      (∀ i j, OldAssignmentArrow old Y i j → Envy v (fun k => {old k}) i j) := by
  classical
  let Root := {r : Agent // Free Y (old r)}
  let Sink := {t : Agent // CoreRecipient old Y t}
  let Edge := OldAssignmentArrow old Y
  have hacyclic : DirectedAcyclic Edge :=
    old_assignment_acyclic v hgeneric old hinj Y hfloor hold
  have hfanin := old_assignment_fanin old Y hY
  have hfanout := old_assignment_fanout old hinj Y
  have hex : ∀ r : Root, ∃ t, CoreRecipient old Y t ∧ Relation.ReflTransGen Edge r.val t :=
    fun r => missing_old_good_reaches_core old Y hY hshape hacyclic r.val r.property
  choose finish hfinish hreach using hex
  let f : Root → Sink := fun r => ⟨finish r, hfinish r⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have ht : finish r₁ = finish r₂ := congrArg Subtype.val heq
    apply Subtype.ext
    apply unique_source_ancestor Edge hfanin
      (missing_old_good_is_source old Y r₁.val r₁.property)
      (missing_old_good_is_source old Y r₂.val r₂.property) (hreach r₁)
    exact ht.symm ▸ hreach r₂
  have hf_surj : Function.Surjective f := by
    intro t
    obtain ⟨r, hr, hrt⟩ :=
      core_reached_from_missing_old_good old hinj Y hshape hacyclic t.val t.property
    let rr : Root := ⟨r, hr⟩
    refine ⟨rr, ?_⟩
    apply Subtype.ext
    exact unique_terminal_descendant Edge hfanout
      (core_recipient_is_sink old Y (finish rr) (hfinish rr))
      (core_recipient_is_sink old Y t.val t.property) (hreach rr) hrt
  let e : Root ≃ Sink := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hpaths : ∀ r : Root, ∃ vertices, SimpleDirectedPath Edge r.val (finish r) vertices :=
    fun r => exists_simple_directed_path Edge (hreach r)
  choose vertices hvertices using hpaths
  refine ⟨e, vertices, ?_, ?_, ?_, ?_⟩
  · intro r
    exact hvertices r
  · intro r₁ r₂ hne i hi₁ hi₂
    apply hne
    apply Subtype.ext
    exact unique_source_ancestor Edge hfanin
      (missing_old_good_is_source old Y r₁.val r₁.property)
      (missing_old_good_is_source old Y r₂.val r₂.property)
      ((hvertices r₁).reaches_mem i hi₁) ((hvertices r₂).reaches_mem i hi₂)
  · intro i hnotself
    obtain ⟨r, hr, hri⟩ := finite_source_ancestor Edge hacyclic i
    rcases old_assignment_source_classification old hinj Y hshape r hr with hfree | hself
    · let rr : Root := ⟨r, hfree⟩
      refine ⟨rr, ?_⟩
      exact SimpleDirectedPath.covers_reachable_to_sink hfanout (hvertices rr)
        (core_recipient_is_sink old Y (finish rr) (hfinish rr)) i hri
    · have heq : r = i := reachable_from_sink_eq Edge
        (self_matched_is_sink old hinj Y r hself) hri
      subst i
      exact (hnotself hself).elim
  · intro i j hij
    exact old_assignment_arrow_strict v hgeneric old hinj Y hfloor hij

end EFXExcessFour

#print axioms EFXExcessFour.old_singleton_assignment_path_decomposition
