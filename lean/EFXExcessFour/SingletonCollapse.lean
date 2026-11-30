module

public import EFXExcessFour.OpposingPaths

/-!
# Independent singleton collapse

When each pair owner is an old source, collapsing a source-to-successor path
to one physical good per row produces an EFX allocation. Every path
predecessor retains the whole transferred old singleton and strictly improves.
The only possible losses occur at the endpoint and the other pair sources.
This proves the priority lemma without using active-agent or marked-edge facts.
-/

@[expose] public section

namespace EFXExcessFour

/-- If a row precedes every old source, each strict old-envy successor must
precede that row. The contradiction uses an actual all-singleton allocation. -/
theorem independent_singleton_collapse {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a)
    (hb : ∀ w, ¬ Envy v X w profile.b)
    (hc : ∀ w, ¬ Envy v X w profile.c)
    (i : Fin n) (hipriority : ∀ s, (∀ w, ¬ Envy v X w s) → i ≤ s)
    (j : Fin n) (hij : Envy v X i j) : j < i := by
  classical
  by_contra hnot
  have hne : i ≠ j := by
    intro heq
    subst j
    exact (lt_irrefl _ hij)
  have hijpriority : i < j := lt_of_le_of_ne (le_of_not_gt hnot) hne
  obtain ⟨source, _hsource, hto_i⟩ := maximal_source_ancestor v X hXd hXe hmax i
  obtain ⟨initial_vertices, prefix_path⟩ := exists_simple_directed_path (Envy v X) hto_i
  have hjnot : j ∉ initial_vertices := by
    intro hj
    obtain ⟨suffix, hsuffix⟩ := prefix_path.suffix j hj
    exact maximal_envy_acyclic v X hXd hXe hmax i j hij hsuffix.reachable
  have hdisjoint : ∀ z, z ∈ initial_vertices → z ∈ [j] → False := by
    intro z hz hsingle
    have heq : z = j := List.mem_singleton.mp hsingle
    exact hjnot (heq ▸ hz)
  let vertices := initial_vertices ++ [j]
  have path : SimpleDirectedPath (Envy v X) source j vertices :=
    prefix_path.append_edge (SimpleDirectedPath.single j) hij hdisjoint
  have hi_path : i ∈ vertices := List.mem_append.mpr (Or.inl prefix_path.finish_mem)
  let perm : Equiv.Perm (Fin n) := vertices.formPerm
  have hperm : perm j = source := path.formPerm_finish
  have hnonempty : ∀ k, (X k).Nonempty :=
    maximal_bundles_nonempty v hv X hXd hXe hmax p profile.free
  choose representative hrepresentative using hnonempty
  let Y : Allocation (Fin n) Good := fun k => {representative (perm k)}
  have hYsub : ∀ k, Y k ⊆ X (perm k) := by
    intro k
    exact Finset.singleton_subset_iff.mpr (hrepresentative (perm k))
  have hYd : DisjointBundles Y := by
    intro k l hkl
    apply Finset.disjoint_left.mpr
    intro g hgk hgl
    have hperms : perm k ≠ perm l := fun heq => hkl (perm.injective heq)
    exact Finset.disjoint_left.mp (hXd hperms) (hYsub k hgk) (hYsub l hgl)
  have hYe : EFX v Y := by
    apply efx_of_safe_targets v Y (fun k => value v k (Y k))
    · intro k
      exact singleton_safe v (fun l => value v l (Y l))
        (fun l => value_nonnegative v (positive_nonnegative v hv) l (Y l))
        (representative (perm k))
    · intro k
      exact le_rfl
  have hsingleton (k : Fin n) (hka : k ≠ profile.a)
      (hkb : k ≠ profile.b) (hkc : k ≠ profile.c) :
      ({representative k} : Finset Good) = X k := by
    obtain ⟨z, hz⟩ := profile.singletons k hka hkb hkc
    have hr : representative k = z := by
      exact Finset.mem_singleton.mp (hz ▸ hrepresentative k)
    simp [hr, hz]
  have hnext_not_source : ∀ k, k ∈ vertices → k ≠ j →
      ∀ s, (∀ w, ¬ Envy v X w s) → perm k ≠ s := by
    intro k hk hkj s hs heq
    have hmem : perm k ∈ vertices := List.formPerm_apply_mem_of_mem hk
    have hreach : Relation.ReflTransGen (Envy v X) source s :=
      heq ▸ path.reaches_mem (perm k) hmem
    have hss : source = s := source_reachable_eq s hs hreach
    apply hkj
    apply perm.injective
    rw [hperm, hss]
    exact heq
  have hpath_bundle : ∀ k, k ∈ vertices → k ≠ j → Y k = X (perm k) := by
    intro k hk hkj
    exact hsingleton (perm k)
      (hnext_not_source k hk hkj profile.a ha)
      (hnext_not_source k hk hkj profile.b hb)
      (hnext_not_source k hk hkj profile.c hc)
  have hstrict : value v i (X i) < value v i (Y i) := by
    rw [hpath_bundle i hi_path hne]
    exact path.edge_to_successor i hi_path hne
  have hearly : ∀ k, k < i → value v k (X k) ≤ value v k (Y k) := by
    intro k hki
    by_cases hk : k ∈ vertices
    · have hkj : k ≠ j := ne_of_lt (hki.trans hijpriority)
      rw [hpath_bundle k hk hkj]
      exact (path.edge_to_successor k hk hkj).le
    · have hfix : perm k = k := List.formPerm_apply_of_notMem hk
      have hka : k ≠ profile.a := ne_of_lt (hki.trans_le (hipriority profile.a ha))
      have hkb : k ≠ profile.b := ne_of_lt (hki.trans_le (hipriority profile.b hb))
      have hkc : k ≠ profile.c := ne_of_lt (hki.trans_le (hipriority profile.c hc))
      have heq : Y k = X k := by
        simpa [Y, hfix] using hsingleton k hka hkb hkc
      simp [heq]
  exact hmax Y hYd hYe (lex_improves_of_gain_before_losses i hearly hstrict)

/-- Being no later than every source is preserved under old reachability;
each genuine edge strictly decreases the priority index. -/
theorem descendant_precedes_all_sources {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a)
    (hb : ∀ w, ¬ Envy v X w profile.b)
    (hc : ∀ w, ¬ Envy v X w profile.c)
    (start : Fin n) (hstart : ∀ s, (∀ w, ¬ Envy v X w s) → start ≤ s)
    {target : Fin n} (hpath : Relation.ReflTransGen (Envy v X) start target) :
    ∀ s, (∀ w, ¬ Envy v X w s) → target ≤ s := by
  induction hpath with
  | refl => exact hstart
  | @tail i j _ edge ih =>
      have hji := independent_singleton_collapse v hv X hXd hXe hmax p profile
        ha hb hc i ih j edge
      intro s hs
      exact hji.le.trans (ih s hs)

/-- Every strict descendant of the earliest source precedes it, and every
old edge reached from that source strictly decreases priority. -/
theorem earliest_source_path_decreases {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a)
    (hb : ∀ w, ¬ Envy v X w profile.b)
    (hc : ∀ w, ¬ Envy v X w profile.c)
    (source : Fin n) (hsource : ∀ w, ¬ Envy v X w source)
    (hleast : ∀ s, (∀ w, ¬ Envy v X w s) → source ≤ s) :
    (∀ j, Relation.ReflTransGen (Envy v X) source j → j ≠ source → j < source) ∧
    (∀ i j, Relation.ReflTransGen (Envy v X) source i → Envy v X i j → j < i) := by
  constructor
  · intro j hj hne
    have hdesc := descendant_precedes_all_sources v hv X hXd hXe hmax p profile
      ha hb hc source hleast hj
    exact lt_of_le_of_ne (hdesc source hsource) hne
  · intro i j hi hij
    have hdesc := descendant_precedes_all_sources v hv X hXd hXe hmax p profile
      ha hb hc source hleast hi
    exact independent_singleton_collapse v hv X hXd hXe hmax p profile
      ha hb hc i hdesc j hij

end EFXExcessFour

#print axioms EFXExcessFour.independent_singleton_collapse
#print axioms EFXExcessFour.earliest_source_path_decreases
