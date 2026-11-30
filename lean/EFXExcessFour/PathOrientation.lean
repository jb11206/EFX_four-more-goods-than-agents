module

public import EFXExcessFour.MatchingPaths

/-!
# Three released old goods reduce to two final paths

The matching decomposition is constructed from the actual singleton assignment.
Shared support excludes the h-root from the fixed holder, and the old edge from
the fixed holder to the z-root excludes the z-root by acyclicity. Thus the
r-root reaches the fixed holder. Joining that path to the z-path gives the
two disjoint physical old paths required by the final exchange.
-/

@[expose] public section

namespace EFXExcessFour

/-- At the junction of two disjoint paths, the concatenated cyclic permutation
sends the first path's endpoint to the second path's starting row. -/
theorem SimpleDirectedPath.append_edge_successor
    {Agent : Type*} [DecidableEq Agent] {Edge : Agent → Agent → Prop}
    {a b c d : Agent} {left right : List Agent}
    (p : SimpleDirectedPath Edge a b left) (q : SimpleDirectedPath Edge c d right)
    (connector : Edge b c)
    (hdisjoint : ∀ i, i ∈ left → i ∈ right → False) :
    (left ++ right).formPerm b = c := by
  have joined := p.append_edge q connector hdisjoint
  have hleftpos := p.length_pos
  have hrightpos := q.length_pos
  let k := left.length - 1
  have hk : k + 1 < (left ++ right).length := by
    simp only [List.length_append]
    dsimp [k]
    omega
  have hlast : (left ++ right)[k] = b := by
    rw [List.getElem_append_left (by dsimp [k]; omega)]
    exact (List.getLast_eq_getElem p.ne_nil).symm.trans p.getLast_eq
  have hnext : (left ++ right)[k + 1] = c := by
    have hkleft : k + 1 = left.length := by dsimp [k]; omega
    simp only [hkleft]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self]
    obtain ⟨tail, rfl⟩ := q.starts_with
    rfl
  rw [← hlast, List.formPerm_apply_lt_getElem (left ++ right) joined.nodup k hk]
  exact hnext

/-- The three-root orientation and concatenation are consequences of the
physical matching and old ancestry. The returned joined path gives the old
good of `z` to `s`, as recorded by its permutation at the junction. -/
theorem three_old_roots_two_final_paths {Agent Good : Type*}
    [Fintype Agent] [DecidableEq Agent] [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v)
    (old : Agent → Good) (hinj : Function.Injective old)
    (Y : Allocation Agent Good) (hY : DisjointBundles Y)
    (hshape : ∀ i, CoreRecipient old Y i ∨ ∃ j, Y i = {old j})
    (hfloor : ∀ i, value v i {old i} ≤ value v i (Y i))
    (hold : DirectedAcyclic (Envy v (fun k => {old k})))
    (h r z s support : Agent) (hhr : h ≠ r) (hhz : h ≠ z) (hrz : r ≠ z)
    (hroots : ∀ i, Free Y (old i) ↔ i = h ∨ i = r ∨ i = z)
    (hs : CoreRecipient old Y s)
    (hsupport : Relation.ReflTransGen (Envy v (fun k => {old k})) support h)
    (hsupport_s : ¬ Relation.ReflTransGen (Envy v (fun k => {old k})) support s)
    (hexposed : value v s {old s} < v s (old z)) :
    ∃ (i t : Agent) (left right : List Agent),
      CoreRecipient old Y i ∧ CoreRecipient old Y t ∧
      i ≠ s ∧ t ≠ s ∧ i ≠ t ∧
      SimpleDirectedPath (Envy v (fun k => {old k})) r i left ∧
      SimpleDirectedPath (Envy v (fun k => {old k})) h t right ∧
      (∀ u, u ∈ left → u ∈ right → False) ∧
      s ∈ left ∧ z ∈ left ∧ left.formPerm s = z ∧
      value v i {old i} < value v i (Y i) ∧
      value v t {old t} < value v t (Y t) := by
  classical
  let Edge := Envy v (fun k => {old k})
  have hsz : Edge s z := by simpa [Edge, Envy] using hexposed
  obtain ⟨e, vertices, hpaths, hdisjoint, _hcoverage, hstrict⟩ :=
    old_singleton_assignment_path_decomposition v hgeneric old hinj Y hY hshape hfloor hold
  let Root := {a : Agent // Free Y (old a)}
  let Sink := {a : Agent // CoreRecipient old Y a}
  let rh : Root := ⟨h, (hroots h).mpr (Or.inl rfl)⟩
  let rr : Root := ⟨r, (hroots r).mpr (Or.inr (Or.inl rfl))⟩
  let rz : Root := ⟨z, (hroots z).mpr (Or.inr (Or.inr rfl))⟩
  have hrh_rr : rh ≠ rr := fun heq => hhr (congrArg Subtype.val heq)
  have hrh_rz : rh ≠ rz := fun heq => hhz (congrArg Subtype.val heq)
  have hrr_rz : rr ≠ rz := fun heq => hrz (congrArg Subtype.val heq)
  have hr_end : (e rr).val = s := by
    let ss : Sink := ⟨s, hs⟩
    obtain ⟨root, hmap⟩ := e.surjective ss
    have hvalue : (e root).val = s := congrArg Subtype.val hmap
    have hreach : Relation.ReflTransGen Edge root.val s := by
      have hp := ((hpaths root).mono hstrict).reachable
      exact hvalue ▸ hp
    rcases (hroots root.val).mp root.property with heqh | heqr | heqz
    · exact (hsupport_s (hsupport.trans (heqh ▸ hreach))).elim
    · have hroot : root = rr := Subtype.ext heqr
      simpa [hroot] using hvalue
    · exact (hold s z hsz (heqz ▸ hreach)).elim
  let i := (e rz).val
  let t := (e rh).val
  have pR : SimpleDirectedPath Edge r s (vertices rr) := by
    have hp := (hpaths rr).mono hstrict
    exact hr_end ▸ hp
  have pZ : SimpleDirectedPath Edge z i (vertices rz) := (hpaths rz).mono hstrict
  have pH : SimpleDirectedPath Edge h t (vertices rh) := (hpaths rh).mono hstrict
  have hRZ : ∀ u, u ∈ vertices rr → u ∈ vertices rz → False :=
    hdisjoint rr rz hrr_rz
  have joined := pR.append_edge pZ hsz hRZ
  have hi_s : i ≠ s := by
    intro heq
    exact hold s z hsz (heq ▸ pZ.reachable)
  have ht_s : t ≠ s := by
    intro heq
    exact hsupport_s (hsupport.trans (heq ▸ pH.reachable))
  have hi_t : i ≠ t := by
    intro heq
    have he : e rz = e rh := Subtype.ext heq
    exact hrh_rz (e.injective he).symm
  refine ⟨i, t, vertices rr ++ vertices rz, vertices rh,
    (e rz).property, (e rh).property, hi_s, ht_s, hi_t, joined, pH,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hh
    rcases List.mem_append.mp hu with hr | hz
    · exact hdisjoint rh rr hrh_rr u hh hr
    · exact hdisjoint rh rz hrh_rz u hh hz
  · exact List.mem_append.mpr (Or.inl pR.finish_mem)
  · exact List.mem_append.mpr (Or.inr pZ.start_mem)
  · exact pR.append_edge_successor pZ hsz hRZ
  · exact core_recipient_strict_old_gain v hgeneric old Y hfloor i (e rz).property
  · exact core_recipient_strict_old_gain v hgeneric old Y hfloor t (e rh).property

end EFXExcessFour

#print axioms EFXExcessFour.three_old_roots_two_final_paths
