module

public import EFXExcessFour.PrivateEntries
public import EFXExcessFour.CoreBounds
public import EFXExcessFour.Reassignment

/-!+# Physical three-pair profiles and opposing paths

The profile records actual goods and the unique free good. The path lemmas
compose two disjoint arbitrary-length paths into one bundle permutation.
Private entries are derived under a local ancestry hypothesis, so the third
pair owner is allowed to be envied. These are infrastructure for Section 3;
the complete opposing-path menu exhaustion is a separate theorem.
-/

@[expose] public section

namespace EFXExcessFour

/-- The physical terminal profile, with no source assumption on any pair
owner. The seven named core goods are distinct and every other old bundle
is an actual singleton. -/
structure ThreePairProfile {n : ℕ} {Good : Type*} [DecidableEq Good]
    (X : Allocation (Fin n) Good) (p : Good) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  x : Good
  alpha : Good
  y : Good
  beta : Good
  d : Good
  e : Good
  distinct : [p, x, alpha, y, beta, d, e].Nodup
  bundle_a : X a = {x, alpha}
  bundle_b : X b = {y, beta}
  bundle_c : X c = {d, e}
  singletons : ∀ i, i ≠ a → i ≠ b → i ≠ c → ∃ z, X i = {z}
  free_iff : ∀ g, Free X g ↔ g = p

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def core (profile : ThreePairProfile X p) : Finset Good :=
  {p, profile.x, profile.alpha, profile.y, profile.beta, profile.d, profile.e}

theorem free (profile : ThreePairProfile X p) : Free X p :=
  (profile.free_iff p).mpr rfl

theorem pair_a_ne (profile : ThreePairProfile X p) : profile.x ≠ profile.alpha := by
  intro heq
  have h := profile.distinct
  simp [heq] at h

theorem pair_b_ne (profile : ThreePairProfile X p) : profile.y ≠ profile.beta := by
  intro heq
  have h := profile.distinct
  simp [heq] at h

theorem pair_c_ne (profile : ThreePairProfile X p) : profile.d ≠ profile.e := by
  intro heq
  have h := profile.distinct
  simp [heq] at h

/-- Every physical core individual is covered by every old utility. -/
theorem core_individual_bound
    (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X) :
    ∀ i g, g ∈ profile.core → v i g ≤ value v i (X i) := by
  have ha := old_pair_individual_bounds v X hXe profile.a profile.x profile.alpha
    profile.pair_a_ne profile.bundle_a
  have hb := old_pair_individual_bounds v X hXe profile.b profile.y profile.beta
    profile.pair_b_ne profile.bundle_b
  have hc := old_pair_individual_bounds v X hXe profile.c profile.d profile.e
    profile.pair_c_ne profile.bundle_c
  intro i g hg
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact free_good_le v (positive_nonnegative v hv) X hXd hXe hmax _ profile.free i
  · exact (ha i).1
  · exact (ha i).2
  · exact (hb i).1
  · exact (hb i).2
  · exact (hc i).1
  · exact (hc i).2

/-- Every pair drawn from the core is deletion-safe at all old utilities. -/
theorem core_pair_safe
    (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g h : Good) (hg : g ∈ profile.core) (hh : h ∈ profile.core) :
    DeletionSafe v (fun i => value v i (X i)) {g, h} := by
  apply pair_safe v _ g h
  · intro i
    exact value_nonnegative v (positive_nonnegative v hv) i (X i)
  · intro i
    exact profile.core_individual_bound v hv hXd hXe hmax i g hg
  · intro i
    exact profile.core_individual_bound v hv hXd hXe hmax i h hh

end ThreePairProfile

/-- Two paths are disjoint if the start of the first cannot reach the end
of the second. This statement has no finiteness or acyclicity restriction. -/
theorem simple_paths_disjoint_of_unreachable
    {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
    {a b x y : Vertex} {left right : List Vertex}
    (p : SimpleDirectedPath Edge a x left) (q : SimpleDirectedPath Edge b y right)
    (hnot : ¬ Relation.ReflTransGen Edge a y) :
    ∀ z, z ∈ left → z ∈ right → False := by
  intro z hzL hzR
  obtain ⟨suffix, hsuffix⟩ := q.suffix z hzR
  exact hnot ((p.reaches_mem z hzL).trans hsuffix.reachable)

theorem simple_path_avoids_unreachable
    {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
    {a b forbidden : Vertex} {vertices : List Vertex}
    (p : SimpleDirectedPath Edge a b vertices)
    (hnot : ¬ Relation.ReflTransGen Edge forbidden b) : forbidden ∉ vertices := by
  intro hmem
  obtain ⟨suffix, hsuffix⟩ := p.suffix forbidden hmem
  exact hnot hsuffix.reachable

/-- A path can reach an unenvied source only when it starts there. -/
theorem source_reachable_eq
    {Vertex : Type*} {Edge : Vertex → Vertex → Prop}
    (source : Vertex) (hsource : ∀ w, ¬ Edge w source) {start : Vertex}
    (hpath : Relation.ReflTransGen Edge start source) : start = source := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab hbt ih =>
    exact (hsource a (ih ▸ hab)).elim

/-- A physical permutation simultaneously rotates two disjoint simple
paths. On each path it follows the corresponding path's successors and
sends the endpoint back to its own starting bundle; it fixes other rows. -/
theorem disjoint_path_permutation
    {Vertex : Type*} [DecidableEq Vertex] {Edge : Vertex → Vertex → Prop}
    {a b x y : Vertex} {left right : List Vertex}
    (p : SimpleDirectedPath Edge a x left) (q : SimpleDirectedPath Edge b y right)
    (hdisjoint : ∀ z, z ∈ left → z ∈ right → False) :
    ∃ perm : Equiv.Perm Vertex,
      perm x = a ∧ perm y = b ∧
      (∀ z, z ∈ left → z ≠ x → Edge z (perm z)) ∧
      (∀ z, z ∈ right → z ≠ y → Edge z (perm z)) ∧
      (∀ z, z ∉ left → z ∉ right → perm z = z) := by
  let perm : Equiv.Perm Vertex := left.formPerm * right.formPerm
  have hleft : ∀ z, z ∈ left → perm z = left.formPerm z := by
    intro z hz
    have hn : z ∉ right := fun h => hdisjoint z hz h
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hn]
  have hright : ∀ z, z ∈ right → perm z = right.formPerm z := by
    intro z hz
    have hp : right.formPerm z ∈ right := List.formPerm_apply_mem_of_mem hz
    have hn : right.formPerm z ∉ left := fun h => hdisjoint _ h hp
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hn]
  refine ⟨perm, (hleft x p.finish_mem).trans p.formPerm_finish,
    (hright y q.finish_mem).trans q.formPerm_finish, ?_, ?_, ?_⟩
  · intro z hz hzx
    rw [hleft z hz]
    exact p.edge_to_successor z hz hzx
  · intro z hz hzy
    rw [hright z hz]
    exact q.edge_to_successor z hz hzy
  · intro z hnL hnR
    simp only [perm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hnR,
      List.formPerm_apply_of_notMem hnL]

/-- A local version of the physical private-entry theorem. Only large
ancestors of this particular target must be sources; other large owners
may be envied. -/
theorem physical_private_entry_local
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (g : Good) (hg : Free X g)
    (source target : Fin n) (htarget : ∃ w, Envy v X w target)
    (hlarge : ∀ i, 2 ≤ (X i).card → Relation.ReflTransGen (Envy v X) i target →
      ∀ j, ¬ Envy v X j i)
    (hexclusive : ∀ s, (∀ w, ¬ Envy v X w s) →
      Relation.ReflTransGen (Envy v X) s target → s = source) :
    ∃ (entry : Fin n) (r : Good), X entry = {r} ∧
      value v source (X source) < v source r ∧
      (∀ i, i ≠ source → v i r ≤ value v i (X i)) ∧
      Relation.ReflTransGen (Envy v X) entry target ∧
      (∀ w, Envy v X w entry → ∀ z, ¬ Envy v X z w) := by
  obtain ⟨entry, hedge, hpath, hprivacy, hminimal⟩ :=
    exclusive_source_entry (Envy v X) (maximal_envy_acyclic v X hXd hXe hmax)
      source target htarget hexclusive
  have hpos : 0 < (X entry).card :=
    Finset.card_pos.mpr (maximal_bundles_nonempty v hv X hXd hXe hmax g hg entry)
  have hsmall : ¬ 2 ≤ (X entry).card := by
    intro htwo
    exact hlarge entry htwo hpath source hedge
  have hone : (X entry).card = 1 := by omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
  refine ⟨entry, r, hr, ?_, ?_, hpath, hminimal⟩
  · simpa [Envy, hr] using hedge
  · intro i hi
    have hle := le_of_not_gt (hprivacy i hi)
    simpa [Envy, hr] using hle

/-- The private-entry construction needed before proving that the third
pair owner is a source. Exclusivity excludes that third owner from every
ancestral path, so there is no circular three-source assumption. -/
theorem private_entry_in_three_pair_profile
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (ha : ∀ w, ¬ Envy v X w profile.a) (hb : ∀ w, ¬ Envy v X w profile.b)
    (target : Fin n) (htarget : ∃ w, Envy v X w target)
    (hnotb : ¬ Relation.ReflTransGen (Envy v X) profile.b target)
    (hnotc : ¬ Relation.ReflTransGen (Envy v X) profile.c target) :
    ∃ (entry : Fin n) (r : Good), X entry = {r} ∧
      value v profile.a (X profile.a) < v profile.a r ∧
      (∀ i, i ≠ profile.a → v i r ≤ value v i (X i)) ∧
      Relation.ReflTransGen (Envy v X) entry target ∧
      (∀ w, Envy v X w entry → ∀ z, ¬ Envy v X z w) := by
  apply physical_private_entry_local v hv X hXd hXe hmax p profile.free
    profile.a target htarget
  · intro i hcard hpath
    by_cases hia : i = profile.a
    · simpa [hia] using ha
    · by_cases hib : i = profile.b
      · simpa [hib] using hb
      · by_cases hic : i = profile.c
        · exact (hnotc (by simpa [hic] using hpath)).elim
        · obtain ⟨z, hz⟩ := profile.singletons i hia hib hic
          simp [hz] at hcard
  · intro s hs hpath
    by_cases hsa : s = profile.a
    · exact hsa
    · by_cases hsb : s = profile.b
      · exact (hnotb (by simpa [hsb] using hpath)).elim
      · by_cases hsc : s = profile.c
        · exact (hnotc (by simpa [hsc] using hpath)).elim
        · have hcard := source_has_at_least_two_goods v hv X hXd hXe hmax p
            profile.free s hs
          obtain ⟨z, hz⟩ := profile.singletons s hsa hsb hsc
          simp [hz] at hcard

/-- A universal low bound on all minimal entries to one endpoint separates
its suffix from any high minimal-entry suffix. The high entry would also
be a minimal entry to the low endpoint if the two paths intersected. -/
theorem minimal_entry_paths_disjoint
    {Vertex : Type*} (Edge : Vertex → Vertex → Prop) (score : Vertex → ℝ)
    (cut : ℝ) {lowEntry lowTarget highEntry highTarget : Vertex}
    {left right : List Vertex}
    (p : SimpleDirectedPath Edge lowEntry lowTarget left)
    (q : SimpleDirectedPath Edge highEntry highTarget right)
    (hlow : ∀ entry, (∃ w, Edge w entry) →
      Relation.ReflTransGen Edge entry lowTarget →
      (∀ w, Edge w entry → ∀ z, ¬ Edge z w) → score entry < cut)
    (hhas : ∃ w, Edge w highEntry)
    (hminimal : ∀ w, Edge w highEntry → ∀ z, ¬ Edge z w)
    (hhigh : cut < score highEntry) :
    ∀ z, z ∈ left → z ∈ right → False := by
  intro z hzL hzR
  obtain ⟨suffix, hsuffix⟩ := p.suffix z hzL
  have hreach := (q.reaches_mem z hzR).trans hsuffix.reachable
  exact (not_lt_of_ge (hlow highEntry hhas hreach hminimal).le) hhigh

/-- Acceptance tests the actual physical deletions from each menu block.
Including the assigned block itself is harmless under nonnegative values. -/
def AcceptsThree {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (assigned A B C : Finset Good) : Prop :=
  ∀ S, S = A ∨ S = B ∨ S = C → ∀ g ∈ S,
    value v i (S.erase g) ≤ value v i assigned

theorem accepts_three_of_old_floor
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (floor : Agent → ℝ)
    (A B C D : Finset Good)
    (hA : DeletionSafe v floor A) (hB : DeletionSafe v floor B)
    (hC : DeletionSafe v floor C) (i : Agent) (hfloor : floor i ≤ value v i D) :
    AcceptsThree v i D A B C := by
  intro S hS g hg
  rcases hS with rfl | rfl | rfl
  · exact (hA i g hg).trans hfloor
  · exact (hB i g hg).trans hfloor
  · exact (hC i g hg).trans hfloor

/-- A three-block menu contained in the seven physical core goods gives an
actual partial EFX allocation after any old-bundle permutation with the
displayed three released source bundles. Covering the core additionally
gives completeness. Replacement recipients may lose utility, provided they
accept their actual blocks; all other rows retain their original floors. -/
theorem three_block_menu_reassignment
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (ra rb rc : Fin n)
    (hra : perm ra = profile.a) (hrb : perm rb = profile.b) (hrc : perm rc = profile.c)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsubset : A ∪ B ∪ C ⊆ profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (hfloor : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ EFX v Y ∧
      (A ∪ B ∪ C = profile.core → Complete Y) ∧
      Y ra = A ∧ Y rb = B ∧ Y rc = C ∧
      (∀ i, i ≠ ra → i ≠ rb → i ≠ rc → Y i = X (perm i)) := by
  classical
  have hab : ra ≠ rb := by
    intro h
    exact profile.ab (hra.symm.trans ((congrArg perm h).trans hrb))
  have hac : ra ≠ rc := by
    intro h
    exact profile.ac (hra.symm.trans ((congrArg perm h).trans hrc))
  have hbc : rb ≠ rc := by
    intro h
    exact profile.bc (hrb.symm.trans ((congrArg perm h).trans hrc))
  let rows : Finset (Fin n) := {ra, rb, rc}
  let blocks : Allocation (Fin n) Good := fun i => if i = ra then A else if i = rb then B else C
  let Y : Allocation (Fin n) Good := reassign X perm rows blocks
  have hrow : ∀ i, i ∈ rows ↔ i = ra ∨ i = rb ∨ i = rc := by
    intro i
    simp only [rows, Finset.mem_insert, Finset.mem_singleton]
  have hblocka : blocks ra = A := by simp [blocks]
  have hblockb : blocks rb = B := by simp [blocks, Ne.symm hab]
  have hblockc : blocks rc = C := by simp [blocks, Ne.symm hac, Ne.symm hbc]
  have hblock : ∀ i, blocks i = A ∨ blocks i = B ∨ blocks i = C := by
    intro i
    by_cases ha : i = ra
    · subst i
      exact Or.inl hblocka
    · by_cases hb : i = rb
      · subst i
        exact Or.inr (Or.inl hblockb)
      · exact Or.inr (Or.inr (by simp [blocks, ha, hb]))
  have hpool : pool X = {p} := by
    ext g
    simp only [mem_pool, profile.free_iff, Finset.mem_singleton]
  have hrelease : releasedGoods X perm rows = profile.core := by
    ext g
    simp only [releasedGoods, rows, hpool, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, ThreePairProfile.core]
    constructor
    · rintro (rfl | ⟨i, hi, hgi⟩)
      · exact Or.inl rfl
      · rcases hi with rfl | rfl | rfl
        · have hg' : g = profile.x ∨ g = profile.alpha := by
            simpa only [hra, profile.bundle_a, Finset.mem_insert, Finset.mem_singleton] using hgi
          tauto
        · have hg' : g = profile.y ∨ g = profile.beta := by
            simpa only [hrb, profile.bundle_b, Finset.mem_insert, Finset.mem_singleton] using hgi
          tauto
        · have hg' : g = profile.d ∨ g = profile.e := by
            simpa only [hrc, profile.bundle_c, Finset.mem_insert, Finset.mem_singleton] using hgi
          tauto
    · intro hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨ra, Or.inl rfl, by simp [hra, profile.bundle_a]⟩
      · exact Or.inr ⟨ra, Or.inl rfl, by simp [hra, profile.bundle_a]⟩
      · exact Or.inr ⟨rb, Or.inr (Or.inl rfl), by simp [hrb, profile.bundle_b]⟩
      · exact Or.inr ⟨rb, Or.inr (Or.inl rfl), by simp [hrb, profile.bundle_b]⟩
      · exact Or.inr ⟨rc, Or.inr (Or.inr rfl), by simp [hrc, profile.bundle_c]⟩
      · exact Or.inr ⟨rc, Or.inr (Or.inr rfl), by simp [hrc, profile.bundle_c]⟩
  have hnew : ∀ i, i ∈ rows → blocks i ⊆ releasedGoods X perm rows := by
    intro i _ g hg
    rw [hrelease]
    apply hsubset
    rcases hblock i with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hg))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hg))
    · exact Finset.mem_union_right _ (h ▸ hg)
  have hdisjoint : ∀ i, i ∈ rows → ∀ j, j ∈ rows → i ≠ j → Disjoint (blocks i) (blocks j) := by
    intro i hi j hj hij
    rcases (hrow i).mp hi with rfl | rfl | rfl <;>
      rcases (hrow j).mp hj with rfl | rfl | rfl
    · exact (hij rfl).elim
    · simpa only [hblocka, hblockb] using hAB
    · simpa only [hblocka, hblockc] using hAC
    · simpa only [hblockb, hblocka] using hAB.symm
    · exact (hij rfl).elim
    · simpa only [hblockb, hblockc] using hBC
    · simpa only [hblockc, hblocka] using hAC.symm
    · simpa only [hblockc, hblockb] using hBC.symm
    · exact (hij rfl).elim
  have hYd : DisjointBundles Y := reassign_disjoint X hXd perm rows blocks hnew hdisjoint
  have hcover : A ∪ B ∪ C = profile.core → releasedGoods X perm rows ⊆ rows.biUnion blocks := by
    intro hpartition g hg
    rw [hrelease, ← hpartition] at hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact Finset.mem_biUnion.mpr ⟨ra, (hrow ra).mpr (Or.inl rfl), by simpa only [hblocka] using hg⟩
      · exact Finset.mem_biUnion.mpr ⟨rb, (hrow rb).mpr (Or.inr (Or.inl rfl)), by simpa only [hblockb] using hg⟩
    · exact Finset.mem_biUnion.mpr ⟨rc, (hrow rc).mpr (Or.inr (Or.inr rfl)), by simpa only [hblockc] using hg⟩
  have hYcomplete : A ∪ B ∪ C = profile.core → Complete Y := fun h =>
    reassign_complete X perm rows blocks (hcover h)
  have hsame : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc → Y i = X (perm i) := by
    intro i hia hib hic
    simp [Y, rows, hia, hib, hic]
  have hYa : Y ra = A := by simp [Y, rows, hblocka]
  have hYb : Y rb = B := by simp [Y, rows, hblockb]
  have hYc : Y rc = C := by simp [Y, rows, hblockc]
  have haccepts : ∀ i, i ∈ rows → AcceptsThree v i (Y i) A B C := by
    intro i hi
    rcases (hrow i).mp hi with rfl | rfl | rfl
    · simpa only [hYa] using haccA
    · simpa only [hYb] using haccB
    · simpa only [hYc] using haccC
  have hretained_single : ∀ j, j ∉ rows → ∃ z, Y j = {z} := by
    intro j hj
    have hja : perm j ≠ profile.a := by
      intro heq
      have h : j = ra := perm.injective (heq.trans hra.symm)
      exact hj ((hrow j).mpr (Or.inl h))
    have hjb : perm j ≠ profile.b := by
      intro heq
      have h : j = rb := perm.injective (heq.trans hrb.symm)
      exact hj ((hrow j).mpr (Or.inr (Or.inl h)))
    have hjc : perm j ≠ profile.c := by
      intro heq
      have h : j = rc := perm.injective (heq.trans hrc.symm)
      exact hj ((hrow j).mpr (Or.inr (Or.inr h)))
    obtain ⟨z, hz⟩ := profile.singletons (perm j) hja hjb hjc
    exact ⟨z, by simpa [Y, reassign, hj] using hz⟩
  have hYe : EFX v Y := by
    apply reassign_efx_with_exceptions v X hXe perm rows rows blocks
    · intro i hi
      have hia : i ≠ ra := fun h => hi ((hrow i).mpr (Or.inl h))
      have hib : i ≠ rb := fun h => hi ((hrow i).mpr (Or.inr (Or.inl h)))
      have hic : i ≠ rc := fun h => hi ((hrow i).mpr (Or.inr (Or.inr h)))
      change value v i (X i) ≤ value v i (Y i)
      rw [hsame i hia hib hic]
      exact hfloor i hia hib hic
    · intro i _ j _ g hg
      rcases hblock j with h | h | h
      · rw [h] at hg ⊢
        exact hA i g hg
      · rw [h] at hg ⊢
        exact hB i g hg
      · rw [h] at hg ⊢
        exact hC i g hg
    · intro i hi j g hg
      change g ∈ Y j at hg
      change value v i ((Y j).erase g) ≤ value v i (Y i)
      by_cases hj : j ∈ rows
      · have hjblock : Y j = blocks j := by simp [Y, hj]
        have hmenu : Y j = A ∨ Y j = B ∨ Y j = C := by
          simpa only [hjblock] using hblock j
        exact haccepts i hi (Y j) hmenu g hg
      · obtain ⟨z, hz⟩ := hretained_single j hj
        have hgz : g = z := by simpa [hz] using hg
        subst g
        simpa [hz] using value_nonnegative v hv i (Y i)
  exact ⟨Y, hYd, hYe, hYcomplete, hYa, hYb, hYc, hsame⟩

/-- The complete version of the three-block menu reassignment: covering
the entire physical core leaves no free good. -/
theorem three_block_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (perm : Equiv.Perm (Fin n)) (ra rb rc : Fin n)
    (hra : perm ra = profile.a) (hrb : perm rb = profile.b) (hrc : perm rc = profile.c)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v rc C A B C)
    (hfloor : ∀ i, i ≠ ra → i ≠ rb → i ≠ rc →
      value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y ∧
      Y ra = A ∧ Y rb = B ∧ Y rc = C ∧
      (∀ i, i ≠ ra → i ≠ rb → i ≠ rc → Y i = X (perm i)) := by
  obtain ⟨Y, hYd, hYe, hYcomplete, hYa, hYb, hYc, hsame⟩ :=
    three_block_menu_reassignment v hv X hXd hXe p profile perm ra rb rc hra hrb hrc
      A B C hAB hAC hBC hpartition.le hA hB hC haccA haccB haccC hfloor
  exact ⟨Y, hYd, hYcomplete hpartition, hYe, hYa, hYb, hYc, hsame⟩

/-- Realize a complete safe menu at the ends of two opposing old-envy
paths, keeping the third pair owner outside both paths. Zero-edge paths
are allowed, so this also includes direct assignments to either source. -/
theorem two_path_menu_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (ra rb : Fin n) (left right : List (Fin n))
    (ha : SimpleDirectedPath (Envy v X) profile.a ra left)
    (hb : SimpleDirectedPath (Envy v X) profile.b rb right)
    (hdisjoint : ∀ z, z ∈ left → z ∈ right → False)
    (hcL : profile.c ∉ left) (hcR : profile.c ∉ right)
    (A B C : Finset Good) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hpartition : A ∪ B ∪ C = profile.core)
    (hA : DeletionSafe v (fun i => value v i (X i)) A)
    (hB : DeletionSafe v (fun i => value v i (X i)) B)
    (hC : DeletionSafe v (fun i => value v i (X i)) C)
    (haccA : AcceptsThree v ra A A B C)
    (haccB : AcceptsThree v rb B A B C)
    (haccC : AcceptsThree v profile.c C A B C) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  obtain ⟨perm, hpa, hpb, hedgeL, hedgeR, hfix⟩ := disjoint_path_permutation ha hb hdisjoint
  have hpc : perm profile.c = profile.c := hfix profile.c hcL hcR
  have hfloor : ∀ i, i ≠ ra → i ≠ rb → i ≠ profile.c →
      value v i (X i) ≤ value v i (X (perm i)) := by
    intro i hia hib _
    by_cases hiL : i ∈ left
    · exact (hedgeL i hiL hia).le
    · by_cases hiR : i ∈ right
      · exact (hedgeR i hiR hib).le
      · simp only [hfix i hiL hiR, le_refl]
  obtain ⟨Y, hYd, hYcomplete, hYe, _, _, _, _⟩ := three_block_menu_completion
    v hv X hXd hXe p profile perm ra rb profile.c hpa hpb hpc A B C hAB hAC hBC
    hpartition hA hB hC haccA haccB haccC hfloor
  exact ⟨Y, hYd, hYcomplete, hYe⟩

theorem accepts_three_reorder
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (D A B C A' B' C' : Finset Good)
    (h : AcceptsThree v i D A B C)
    (hmenu : ∀ S, S = A' ∨ S = B' ∨ S = C' → S = A ∨ S = B ∨ S = C) :
    AcceptsThree v i D A' B' C' := by
  intro S hS g hg
  exact h S (hmenu S hS) g hg

/-- If an observer rejects the larger of two menu blocks, only a deletion
from the third pair can cause that rejection. Its favourite individual
therefore exceeds that larger block's whole value. -/
theorem rejected_larger_block_dominated_by_pair_favourite
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (H L : Finset Good) (d e : Good) (hde : d ≠ e)
    (hfavourite : v i e ≤ v i d) (hlarger : value v i L ≤ value v i H)
    (hreject : ¬ AcceptsThree v i H H L {d, e}) :
    value v i H < v i d := by
  by_contra hbad
  have hd : v i d ≤ value v i H := le_of_not_gt hbad
  apply hreject
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact value_mono v hv i (Finset.erase_subset g H)
  · subst S
    exact (value_mono v hv i (Finset.erase_subset g L)).trans hlarger
  · subst S
    have hmem : g = d ∨ g = e := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hg
    rcases hmem with hgd | hge
    · subst g
      simpa [value, hde] using hfavourite.trans hd
    · subst g
      simpa [value, hde] using hd

/-- The unique-acceptance implication used by the opposing-path menu.
Rejection of both other blocks forces a common dominant individual in the
accepted pair; all quantities refer to this observer's actual valuation. -/
theorem unique_pair_acceptance_dominance
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (H L : Finset Good) (d e : Good) (hde : d ≠ e)
    (hfavourite : v i e < v i d)
    (hrejectH : ¬ AcceptsThree v i H H L {d, e})
    (hrejectL : ¬ AcceptsThree v i L H L {d, e}) :
    value v i H < v i d ∧ value v i L < v i d ∧ v i e < v i d := by
  by_cases hle : value v i L ≤ value v i H
  · have h := rejected_larger_block_dominated_by_pair_favourite v hv i H L d e
      hde hfavourite.le hle hrejectH
    exact ⟨h, hle.trans_lt h, hfavourite⟩
  · have hlt : value v i H < value v i L := lt_of_not_ge hle
    have hreject : ¬ AcceptsThree v i L L H {d, e} := by
      intro h
      apply hrejectL
      exact accepts_three_reorder v i L L H {d, e} H L {d, e} h (by
        intro S hS
        tauto)
    have h := rejected_larger_block_dominated_by_pair_favourite v hv i L H d e
      hde hfavourite.le hlt.le hreject
    exact ⟨hlt.trans h, h, hfavourite⟩

/-- A value-maximal block is accepted, so every three-block menu has an
accepted block for each observer. -/
theorem accepts_one_of_three
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (A B C : Finset Good) :
    AcceptsThree v i A A B C ∨ AcceptsThree v i B A B C ∨
      AcceptsThree v i C A B C := by
  have make (D : Finset Good) (hA : value v i A ≤ value v i D)
      (hB : value v i B ≤ value v i D) (hC : value v i C ≤ value v i D) :
      AcceptsThree v i D A B C := by
    intro S hS g _
    rcases hS with hS | hS | hS
    · subst S
      exact (value_mono v hv i (Finset.erase_subset g A)).trans hA
    · subst S
      exact (value_mono v hv i (Finset.erase_subset g B)).trans hB
    · subst S
      exact (value_mono v hv i (Finset.erase_subset g C)).trans hC
  by_cases hAB : value v i A ≤ value v i B
  · by_cases hBC : value v i B ≤ value v i C
    · exact Or.inr (Or.inr (make C (hAB.trans hBC) hBC le_rfl))
    · exact Or.inr (Or.inl (make B hAB le_rfl (le_of_not_ge hBC)))
  · by_cases hAC : value v i A ≤ value v i C
    · exact Or.inr (Or.inr (make C hAC ((le_of_not_ge hAB).trans hAC) le_rfl))
    · exact Or.inl (make A le_rfl (le_of_not_ge hAB) (le_of_not_ge hAC))

/-- The six concrete assignments in the first table of the opposing-path
argument. Under absence of a complete allocation they force the endpoint
of the `b` path and the two direct owners `b,c` to accept only `C`. -/
theorem opposing_menu_unique_acceptance
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (xi zeta : Fin n) (left right : List (Fin n))
    (ha : SimpleDirectedPath (Envy v X) profile.a zeta left)
    (hb : SimpleDirectedPath (Envy v X) profile.b xi right)
    (hdisjoint : ∀ z, z ∈ left → z ∈ right → False)
    (hcL : profile.c ∉ left) (hcR : profile.c ∉ right)
    (T P : Finset Good)
    (hTP : Disjoint T P) (hTC : Disjoint T (X profile.c))
    (hPC : Disjoint P (X profile.c))
    (hpartition : T ∪ P ∪ X profile.c = profile.core)
    (hT : DeletionSafe v (fun i => value v i (X i)) T)
    (hP : DeletionSafe v (fun i => value v i (X i)) P)
    (hsourceT : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hgainP : value v zeta (X zeta) ≤ value v zeta P) :
    ∀ i, i = xi ∨ i = profile.b ∨ i = profile.c →
      ¬ AcceptsThree v i T T P (X profile.c) ∧
      ¬ AcceptsThree v i P T P (X profile.c) ∧
      AcceptsThree v i (X profile.c) T P (X profile.c) := by
  let C := X profile.c
  have hC : DeletionSafe v (fun i => value v i (X i)) C := old_bundle_safe v X hXe profile.c
  have acca : AcceptsThree v profile.a T T P C :=
    accepts_three_of_old_floor v _ T P C T hT hP hC profile.a hsourceT
  have accz : AcceptsThree v zeta P T P C :=
    accepts_three_of_old_floor v _ T P C P hT hP hC zeta hgainP
  have accc : AcceptsThree v profile.c C T P C :=
    accepts_three_of_old_floor v _ T P C C hT hP hC profile.c le_rfl
  have reorderPTC {i : Fin n} {D : Finset Good} (h : AcceptsThree v i D T P C) :
      AcceptsThree v i D P T C :=
    accepts_three_reorder v i D T P C P T C h (by intro S hS; tauto)
  have reorderTCP {i : Fin n} {D : Finset Good} (h : AcceptsThree v i D T P C) :
      AcceptsThree v i D T C P :=
    accepts_three_reorder v i D T P C T C P h (by intro S hS; tauto)
  have reorderPCT {i : Fin n} {D : Finset Good} (h : AcceptsThree v i D T P C) :
      AcceptsThree v i D P C T :=
    accepts_three_reorder v i D T P C P C T h (by intro S hS; tauto)
  have partPTC : P ∪ T ∪ C = profile.core := by
    rw [← hpartition]
    ext g
    simp only [Finset.mem_union]
    change ((g ∈ P ∨ g ∈ T) ∨ g ∈ C) ↔ ((g ∈ T ∨ g ∈ P) ∨ g ∈ C)
    tauto
  have partTCP : T ∪ C ∪ P = profile.core := by
    rw [← hpartition]
    ext g
    simp only [Finset.mem_union]
    change ((g ∈ T ∨ g ∈ C) ∨ g ∈ P) ↔ ((g ∈ T ∨ g ∈ P) ∨ g ∈ C)
    tauto
  have partPCT : P ∪ C ∪ T = profile.core := by
    rw [← hpartition]
    ext g
    simp only [Finset.mem_union]
    change ((g ∈ P ∨ g ∈ C) ∨ g ∈ T) ↔ ((g ∈ T ∨ g ∈ P) ∨ g ∈ C)
    tauto
  have haR : profile.a ∉ right := fun h => hdisjoint profile.a ha.start_mem h
  have hbL : profile.b ∉ left := fun h => hdisjoint profile.b h hb.start_mem
  have singlea : SimpleDirectedPath (Envy v X) profile.a profile.a [profile.a] :=
    SimpleDirectedPath.single profile.a
  have singleb : SimpleDirectedPath (Envy v X) profile.b profile.b [profile.b] :=
    SimpleDirectedPath.single profile.b
  have disjAR : ∀ z, z ∈ [profile.a] → z ∈ right → False := by
    intro z hz hzr
    have hza := List.mem_singleton.mp hz
    subst z
    exact haR hzr
  have disjLB : ∀ z, z ∈ left → z ∈ [profile.b] → False := by
    intro z hzl hz
    have hzb := List.mem_singleton.mp hz
    subst z
    exact hbL hzl
  have disjAB : ∀ z, z ∈ [profile.a] → z ∈ [profile.b] → False := by
    intro z hza hzb
    exact profile.ab ((List.mem_singleton.mp hza).symm.trans (List.mem_singleton.mp hzb))
  have hcA : profile.c ∉ [profile.a] := by simpa using Ne.symm profile.ac
  have hcB : profile.c ∉ [profile.b] := by simpa using Ne.symm profile.bc
  have noXiT : ¬ AcceptsThree v xi T T P C := by
    intro h
    apply hnone
    exact two_path_menu_completion v hv X hXd hXe p profile zeta xi left right ha hb
      hdisjoint hcL hcR P T C hTP.symm hPC hTC partPTC hP hT hC
      (reorderPTC accz) (reorderPTC h) (reorderPTC accc)
  have noXiP : ¬ AcceptsThree v xi P T P C := by
    intro h
    apply hnone
    exact two_path_menu_completion v hv X hXd hXe p profile profile.a xi [profile.a] right
      singlea hb disjAR hcA hcR T P C hTP hTC hPC hpartition hT hP hC acca h accc
  have accxi : AcceptsThree v xi C T P C := by
    rcases accepts_one_of_three v hv xi T P C with h | h | h
    · exact (noXiT h).elim
    · exact (noXiP h).elim
    · exact h
  have noCT : ¬ AcceptsThree v profile.c T T P C := by
    intro h
    apply hnone
    exact two_path_menu_completion v hv X hXd hXe p profile zeta xi left right ha hb
      hdisjoint hcL hcR P C T hPC hTP.symm hTC.symm partPCT hP hC hT
      (reorderPCT accz) (reorderPCT accxi) (reorderPCT h)
  have noCP : ¬ AcceptsThree v profile.c P T P C := by
    intro h
    apply hnone
    exact two_path_menu_completion v hv X hXd hXe p profile profile.a xi [profile.a] right
      singlea hb disjAR hcA hcR T C P hTC hTP hPC.symm partTCP hT hC hP
      (reorderTCP acca) (reorderTCP accxi) (reorderTCP h)
  have noBT : ¬ AcceptsThree v profile.b T T P C := by
    intro h
    apply hnone
    exact two_path_menu_completion v hv X hXd hXe p profile zeta profile.b left [profile.b]
      ha singleb disjLB hcL hcB P T C hTP.symm hPC hTC partPTC hP hT hC
      (reorderPTC accz) (reorderPTC h) (reorderPTC accc)
  have noBP : ¬ AcceptsThree v profile.b P T P C := by
    intro h
    apply hnone
    exact two_path_menu_completion v hv X hXd hXe p profile profile.a profile.b
      [profile.a] [profile.b] singlea singleb disjAB hcA hcB T P C hTP hTC hPC
      hpartition hT hP hC acca h accc
  have accb : AcceptsThree v profile.b C T P C := by
    rcases accepts_one_of_three v hv profile.b T P C with h | h | h
    · exact (noBT h).elim
    · exact (noBP h).elim
    · exact h
  intro i hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨noXiT, noXiP, accxi⟩
  · exact ⟨noBT, noBP, accb⟩
  · exact ⟨noCT, noCP, accc⟩

theorem pair_deletion_bound_at_observer
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (i : Agent) (a b : Good) (bound : ℝ)
    (hzero : 0 ≤ bound) (ha : v i a ≤ bound) (hb : v i b ≤ bound) :
    ∀ g ∈ ({a, b} : Finset Good), value v i (({a, b} : Finset Good).erase g) ≤ bound := by
  have h := pair_safe (fun (_ : Unit) g => v i g) (fun _ => bound) a b
    (fun _ => hzero) (fun _ => ha) (fun _ => hb)
  intro g hg
  exact h () g hg

/-- A dominant individual protects a newly assigned pair against the
whole retained block and both tails of the other new pair. -/
theorem dominant_item_accepts_pair_split
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (T : Finset Good) (d u e w : Good)
    (hT : value v i T ≤ v i d) (he : v i e ≤ v i d) (hw : v i w ≤ v i d) :
    AcceptsThree v i {d, u} T {d, u} {e, w} := by
  have hown : v i d ≤ value v i {d, u} := by
    have hsub : ({d} : Finset Good) ⊆ {d, u} := by
      intro g hg
      have hgd := Finset.mem_singleton.mp hg
      subst g
      simp
    simpa only [value_singleton] using value_mono v hv i hsub
  intro S hS g hg
  rcases hS with hS | hS | hS
  · subst S
    exact ((value_mono v hv i (Finset.erase_subset g T)).trans hT).trans hown
  · subst S
    exact value_mono v hv i (Finset.erase_subset g {d, u})
  · subst S
    exact pair_deletion_bound_at_observer v i e w (value v i {d, u})
      (value_nonnegative v hv i _) (he.trans hown) (hw.trans hown) g hg

/-- Opposite favourites in the old pair give the explicit complete split
used by the menu argument. Both new pairs contain one actual good from each
of the two old menu pairs, and every other singleton is preserved by a path
permutation. -/
theorem opposite_pair_favourites_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (xi : Fin n) (right : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.b xi right)
    (haR : profile.a ∉ right) (hcR : profile.c ∉ right)
    (T : Finset Good) (u w d e : Good) (huw : u ≠ w) (hde : d ≠ e)
    (hTP : Disjoint T {u, w}) (hTC : Disjoint T {d, e})
    (hPC : Disjoint ({u, w} : Finset Good) {d, e})
    (hpartition : T ∪ {u, w} ∪ {d, e} = profile.core)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) T)
    (hsourceT : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hxiT : value v xi T < v xi d) (hxiP : value v xi {u, w} < v xi d)
    (hxie : v xi e < v xi d)
    (hcT : value v profile.c T < v profile.c e)
    (hcP : value v profile.c {u, w} < v profile.c e)
    (hcd : v profile.c d < v profile.c e) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hmembers : ∀ g, g = u ∨ g = w ∨ g = d ∨ g = e → g ∈ profile.core := by
    intro g hg
    rw [← hpartition]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsDU := profile.core_pair_safe v hv hXd hXe hmax d u
    (hmembers d (Or.inr (Or.inr (Or.inl rfl)))) (hmembers u (Or.inl rfl))
  have hsEW := profile.core_pair_safe v hv hXd hXe hmax e w
    (hmembers e (Or.inr (Or.inr (Or.inr rfl)))) (hmembers w (Or.inr (Or.inl rfl)))
  have hTDU : Disjoint T ({d, u} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgT hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact Finset.disjoint_left.mp hTC hgT (by simp)
    · have hgu := Finset.mem_singleton.mp hg
      subst g
      exact Finset.disjoint_left.mp hTP hgT (by simp)
  have hTEW : Disjoint T ({e, w} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hgT hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact Finset.disjoint_left.mp hTC hgT (by simp)
    · have hgw := Finset.mem_singleton.mp hg
      subst g
      exact Finset.disjoint_left.mp hTP hgT (by simp)
  have hcross : Disjoint ({d, u} : Finset Good) {e, w} := by
    apply Finset.disjoint_left.mpr
    intro g hg1 hg2
    have h1 : g = d ∨ g = u := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hg1
    have h2 : g = e ∨ g = w := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hg2
    rcases h1 with hgd | hgu
    · subst g
      rcases h2 with h | h
      · exact hde h
      · have hdP : d ∈ ({u, w} : Finset Good) := by simp [h]
        have hdC : d ∈ ({d, e} : Finset Good) := by simp
        exact Finset.disjoint_left.mp hPC hdP hdC
    · subst g
      rcases h2 with h | h
      · have huP : u ∈ ({u, w} : Finset Good) := by simp
        have huC : u ∈ ({d, e} : Finset Good) := by simp [h]
        exact Finset.disjoint_left.mp hPC huP huC
      · exact huw h
  have hpart : T ∪ {d, u} ∪ {e, w} = profile.core := by
    rw [← hpartition]
    ext g
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpairbound (i : Fin n) (g : Good) (hg : g ∈ ({u, w} : Finset Good)) :
      v i g ≤ value v i {u, w} := by
    have hsub : ({g} : Finset Good) ⊆ {u, w} := by
      intro z hz
      have hzg := Finset.mem_singleton.mp hz
      subst z
      exact hg
    simpa only [value_singleton] using value_mono v hnonneg i hsub
  have accxi : AcceptsThree v xi {d, u} T {d, u} {e, w} :=
    dominant_item_accepts_pair_split v hnonneg xi T d u e w hxiT.le hxie.le
      ((hpairbound xi w (by simp)).trans hxiP.le)
  have accc' : AcceptsThree v profile.c {e, w} T {e, w} {d, u} :=
    dominant_item_accepts_pair_split v hnonneg profile.c T e w d u hcT.le hcd.le
      ((hpairbound profile.c u (by simp)).trans hcP.le)
  have accc : AcceptsThree v profile.c {e, w} T {d, u} {e, w} :=
    accepts_three_reorder v profile.c {e, w} T {e, w} {d, u}
      T {d, u} {e, w} accc' (by intro S hS; tauto)
  have acca : AcceptsThree v profile.a T T {d, u} {e, w} :=
    accepts_three_of_old_floor v _ T {d, u} {e, w} T hTsafe hsDU hsEW profile.a hsourceT
  have singlea : SimpleDirectedPath (Envy v X) profile.a profile.a [profile.a] :=
    SimpleDirectedPath.single profile.a
  have hdisjoint : ∀ z, z ∈ [profile.a] → z ∈ right → False := by
    intro z hz hzr
    have hza := List.mem_singleton.mp hz
    subst z
    exact haR hzr
  have hcA : profile.c ∉ [profile.a] := by simpa using Ne.symm profile.ac
  exact two_path_menu_completion v hnonneg X hXd hXe p profile profile.a xi
    [profile.a] right singlea path hdisjoint hcA hcR T {d, u} {e, w}
    hTDU hTEW hcross hpart hTsafe hsDU hsEW acca accxi accc

theorem generic_individual_values_ne
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hgeneric : Generic v) (i : Agent)
    (d e : Good) (hde : d ≠ e) : v i d ≠ v i e := by
  intro heq
  have hsets : ({d} : Finset Good) = {e} := hgeneric i (by
    simpa only [value_singleton] using heq)
  have hmem : d ∈ ({e} : Finset Good) := by rw [← hsets]; simp
  exact hde (Finset.mem_singleton.mp hmem)

/-- The dominant individual is common to the path endpoint and both direct
owners. An opposite favourite at either direct owner produces the complete
physical split just constructed. -/
theorem opposing_menu_common_favourite
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (xi : Fin n) (right : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) profile.b xi right)
    (haR : profile.a ∉ right) (hcR : profile.c ∉ right)
    (T : Finset Good) (u w d e : Good) (huw : u ≠ w) (hde : d ≠ e)
    (hC : X profile.c = {d, e})
    (hTP : Disjoint T {u, w}) (hTC : Disjoint T {d, e})
    (hPC : Disjoint ({u, w} : Finset Good) {d, e})
    (hpartition : T ∪ {u, w} ∪ {d, e} = profile.core)
    (hTsafe : DeletionSafe v (fun i => value v i (X i)) T)
    (hsourceT : value v profile.a (X profile.a) ≤ value v profile.a T)
    (hunique : ∀ i, i = xi ∨ i = profile.b ∨ i = profile.c →
      ¬ AcceptsThree v i T T {u, w} (X profile.c) ∧
      ¬ AcceptsThree v i {u, w} T {u, w} (X profile.c))
    (hxi : v xi e < v xi d) :
    ∀ i, i = xi ∨ i = profile.b ∨ i = profile.c →
      value v i T < v i d ∧ value v i {u, w} < v i d ∧ v i e < v i d := by
  have hnonneg := positive_nonnegative v hv
  have hrejections (i : Fin n) (hi : i = xi ∨ i = profile.b ∨ i = profile.c) :
      ¬ AcceptsThree v i T T {u, w} {d, e} ∧
      ¬ AcceptsThree v i {u, w} T {u, w} {d, e} := by
    simpa only [hC] using hunique i hi
  have hrejections' (i : Fin n) (hi : i = xi ∨ i = profile.b ∨ i = profile.c) :
      ¬ AcceptsThree v i T T {u, w} {e, d} ∧
      ¬ AcceptsThree v i {u, w} T {u, w} {e, d} := by
    simpa only [Finset.pair_comm e d] using hrejections i hi
  have hxiBounds := unique_pair_acceptance_dominance v hnonneg xi T {u, w} d e hde hxi
    (hrejections xi (Or.inl rfl)).1 (hrejections xi (Or.inl rfl)).2
  have hcFav : v profile.c e < v profile.c d := by
    rcases lt_or_gt_of_ne (generic_individual_values_ne v hgeneric profile.c d e hde) with hbad | hgood
    · have hcBounds := unique_pair_acceptance_dominance v hnonneg profile.c T {u, w} e d
        (Ne.symm hde) hbad (hrejections' profile.c (Or.inr (Or.inr rfl))).1
        (hrejections' profile.c (Or.inr (Or.inr rfl))).2
      exact (hnone (opposite_pair_favourites_completion v hv X hXd hXe hmax p profile
        xi right path haR hcR T u w d e huw hde hTP hTC hPC hpartition hTsafe hsourceT
        hxiBounds.1 hxiBounds.2.1 hxiBounds.2.2 hcBounds.1 hcBounds.2.1 hcBounds.2.2)).elim
    · exact hgood
  have hcBounds := unique_pair_acceptance_dominance v hnonneg profile.c T {u, w} d e hde
    hcFav (hrejections profile.c (Or.inr (Or.inr rfl))).1
    (hrejections profile.c (Or.inr (Or.inr rfl))).2
  have hbFav : v profile.b e < v profile.b d := by
    rcases lt_or_gt_of_ne (generic_individual_values_ne v hgeneric profile.b d e hde) with hbad | hgood
    · have hbBounds := unique_pair_acceptance_dominance v hnonneg profile.b T {u, w} e d
        (Ne.symm hde) hbad (hrejections' profile.b (Or.inr (Or.inl rfl))).1
        (hrejections' profile.b (Or.inr (Or.inl rfl))).2
      have singleb : SimpleDirectedPath (Envy v X) profile.b profile.b [profile.b] :=
        SimpleDirectedPath.single profile.b
      have haB : profile.a ∉ [profile.b] := by simpa using profile.ab
      have hcB : profile.c ∉ [profile.b] := by simpa using Ne.symm profile.bc
      have hTC' : Disjoint T ({e, d} : Finset Good) := by simpa only [Finset.pair_comm e d] using hTC
      have hPC' : Disjoint ({u, w} : Finset Good) {e, d} := by simpa only [Finset.pair_comm e d] using hPC
      have hpart' : T ∪ {u, w} ∪ {e, d} = profile.core := by
        simpa only [Finset.pair_comm e d] using hpartition
      exact (hnone (opposite_pair_favourites_completion v hv X hXd hXe hmax p profile
        profile.b [profile.b] singleb haB hcB T u w e d huw (Ne.symm hde) hTP hTC' hPC'
        hpart' hTsafe hsourceT hbBounds.1 hbBounds.2.1 hbBounds.2.2
        hcBounds.1 hcBounds.2.1 hcBounds.2.2)).elim
    · exact hgood
  have hbBounds := unique_pair_acceptance_dominance v hnonneg profile.b T {u, w} d e hde
    hbFav (hrejections profile.b (Or.inr (Or.inl rfl))).1
    (hrejections profile.b (Or.inr (Or.inl rfl))).2
  intro i hi
  rcases hi with rfl | rfl | rfl
  · exact hxiBounds
  · exact hbBounds
  · exact hcBounds

/-- The dominant individual in a menu bounds every actual good in that
menu's inventory, including the free good when the menu partitions the core. -/
theorem dominant_menu_item_bounds_inventory
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent)
    (T P inventory : Finset Good) (d e : Good)
    (hpartition : T ∪ P ∪ {d, e} = inventory)
    (hT : value v i T ≤ v i d) (hP : value v i P ≤ v i d) (he : v i e ≤ v i d) :
    ∀ g ∈ inventory, v i g ≤ v i d := by
  intro g hg
  rw [← hpartition] at hg
  rcases Finset.mem_union.mp hg with hg | hg
  · rcases Finset.mem_union.mp hg with hg | hg
    · have hsub : ({g} : Finset Good) ⊆ T := by
        intro z hz
        have hzg := Finset.mem_singleton.mp hz
        subst z
        exact hg
      have hbound : v i g ≤ value v i T := by
        simpa only [value_singleton] using value_mono v hv i hsub
      exact hbound.trans hT
    · have hsub : ({g} : Finset Good) ⊆ P := by
        intro z hz
        have hzg := Finset.mem_singleton.mp hz
        subst z
        exact hg
      have hbound : v i g ≤ value v i P := by
        simpa only [value_singleton] using value_mono v hv i hsub
      exact hbound.trans hP
  · have hmem : g = d ∨ g = e := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hg
    rcases hmem with rfl | rfl
    · exact le_rfl
    · exact he

/-- An arbitrary collection of physical pairs and singletons is EFX once
every observer covers all individual tails that occur in its pair targets.
No bound is required for the goods in singleton targets. -/
theorem efx_pairs_from_tail_bounds
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (tails : Finset Good)
    (hshape : ∀ j, (∃ z, Y j = {z}) ∨
      ∃ a b, a ∈ tails ∧ b ∈ tails ∧ Y j = {a, b})
    (hbound : ∀ i g, g ∈ tails → v i g ≤ value v i (Y i)) : EFX v Y := by
  intro i j g hg
  rcases hshape j with ⟨z, hz⟩ | ⟨a, b, ha, hb, hj⟩
  · have hgz : g = z := by simpa only [hz, Finset.mem_singleton] using hg
    subst g
    simpa [hz] using value_nonnegative v hv i (Y i)
  · rw [hj] at hg ⊢
    exact pair_deletion_bound_at_observer v i a b (value v i (Y i))
      (value_nonnegative v hv i _) (hbound i a ha) (hbound i b hb) g hg

/-- Finite indexed replacements make the four- and five-recipient entry
allocations concrete without an ad hoc sequence of function updates. The
released inventory is an equality of actual finite sets; covering it yields
completeness, and every unreplaced row has its precise permuted old bundle. -/
theorem indexed_physical_reassignment
    {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] [DecidableEq Good] {k : ℕ}
    (X : Allocation Agent Good) (hXd : DisjointBundles X)
    (perm : Equiv.Perm Agent) (slot : Fin k → Agent) (hslot : Function.Injective slot)
    (inventory : Finset Good)
    (hinventory : releasedGoods X perm (Finset.univ.image slot) = inventory)
    (D : Fin k → Finset Good) (hsub : ∀ j, D j ⊆ inventory)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    ∃ Y : Allocation Agent Good,
      DisjointBundles Y ∧
      (inventory ⊆ Finset.univ.biUnion D → Complete Y) ∧
      (∀ j, Y (slot j) = D j) ∧
      (∀ i, (¬ ∃ j, slot j = i) → Y i = X (perm i)) := by
  classical
  let rows := Finset.univ.image slot
  let blocks : Allocation Agent Good := fun i =>
    if h : ∃ j, slot j = i then D h.choose else ∅
  let Y : Allocation Agent Good := reassign X perm rows blocks
  have hrow : ∀ i, i ∈ rows ↔ ∃ j, slot j = i := by
    intro i
    simp only [rows, Finset.mem_image, Finset.mem_univ, true_and]
  have hblock : ∀ j, blocks (slot j) = D j := by
    intro j
    dsimp only [blocks]
    split_ifs with h
    · exact congrArg D (hslot h.choose_spec)
    · exact (h ⟨j, rfl⟩).elim
  have hnew : ∀ i, i ∈ rows → blocks i ⊆ releasedGoods X perm rows := by
    intro i hi
    obtain ⟨j, rfl⟩ := (hrow i).mp hi
    rw [hblock]
    simpa only [rows, hinventory] using hsub j
  have hpairs : ∀ i, i ∈ rows → ∀ j, j ∈ rows → i ≠ j → Disjoint (blocks i) (blocks j) := by
    intro i hi j hj hij
    obtain ⟨a, rfl⟩ := (hrow i).mp hi
    obtain ⟨b, rfl⟩ := (hrow j).mp hj
    have hab : a ≠ b := fun heq => hij (congrArg slot heq)
    simpa only [hblock] using hdisjoint a b hab
  have hYd : DisjointBundles Y := reassign_disjoint X hXd perm rows blocks hnew hpairs
  have hcomplete : inventory ⊆ Finset.univ.biUnion D → Complete Y := by
    intro hcover
    apply reassign_complete X perm rows blocks
    intro g hg
    have hgi : g ∈ inventory := by simpa only [rows, hinventory] using hg
    obtain ⟨j, _, hgj⟩ := Finset.mem_biUnion.mp (hcover hgi)
    exact Finset.mem_biUnion.mpr ⟨slot j, (hrow _).mpr ⟨j, rfl⟩,
      by simpa only [hblock] using hgj⟩
  refine ⟨Y, hYd, hcomplete, ?_, ?_⟩
  · intro j
    have hj : slot j ∈ rows := (hrow _).mpr ⟨j, rfl⟩
    simp only [Y, reassign, ite_eq_left hj, hblock]
  · intro i hi
    have hirow : i ∉ rows := fun h => hi ((hrow i).mp h)
    simp only [Y, reassign, ite_eq_right hirow]

def simultaneousPathPerm {Vertex : Type*} [DecidableEq Vertex]
    (left right : List Vertex) : Equiv.Perm Vertex := left.formPerm * right.formPerm

theorem simultaneousPathPerm_left {Vertex : Type*} [DecidableEq Vertex]
    (left right : List Vertex) (hdisjoint : ∀ z, z ∈ left → z ∈ right → False)
    (z : Vertex) (hz : z ∈ left) :
    simultaneousPathPerm left right z = left.formPerm z := by
  have hn : z ∉ right := fun h => hdisjoint z hz h
  simp only [simultaneousPathPerm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hn]

theorem simultaneousPathPerm_right {Vertex : Type*} [DecidableEq Vertex]
    (left right : List Vertex) (hdisjoint : ∀ z, z ∈ left → z ∈ right → False)
    (z : Vertex) (hz : z ∈ right) :
    simultaneousPathPerm left right z = right.formPerm z := by
  have hmem : right.formPerm z ∈ right := List.formPerm_apply_mem_of_mem hz
  have hn : right.formPerm z ∉ left := fun h => hdisjoint _ h hmem
  simp only [simultaneousPathPerm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hn]

theorem simultaneousPathPerm_fixed {Vertex : Type*} [DecidableEq Vertex]
    (left right : List Vertex) (z : Vertex) (hzL : z ∉ left) (hzR : z ∉ right) :
    simultaneousPathPerm left right z = z := by
  simp only [simultaneousPathPerm, Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hzR,
    List.formPerm_apply_of_notMem hzL]

theorem image_fin_four {A : Type*} [DecidableEq A] (f : Fin 4 → A) :
    Finset.univ.image f = {f 0, f 1, f 2, f 3} := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem biUnion_fin_four {A : Type*} [DecidableEq A] (f : Fin 4 → Finset A) :
    Finset.univ.biUnion f = f 0 ∪ f 1 ∪ f 2 ∪ f 3 := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, or_assoc]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

theorem core_eq_old_pairs (profile : ThreePairProfile X p) :
    profile.core = X profile.a ∪ X profile.b ∪ X profile.c ∪ {p} := by
  ext g
  simp only [core, profile.bundle_a, profile.bundle_b, profile.bundle_c,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pool_eq [Fintype Good] (profile : ThreePairProfile X p) : pool X = {p} := by
  ext g
  simp only [mem_pool, profile.free_iff, Finset.mem_singleton]

theorem singleton_owner_distinct (profile : ThreePairProfile X p)
    (entry : Fin n) (r : Good) (hentry : X entry = {r}) :
    entry ≠ profile.a ∧ entry ≠ profile.b ∧ entry ≠ profile.c := by
  have he : (X entry).card = 1 := by simp [hentry]
  have ha : (X profile.a).card = 2 := by simp [profile.bundle_a, profile.pair_a_ne]
  have hb : (X profile.b).card = 2 := by simp [profile.bundle_b, profile.pair_b_ne]
  have hc : (X profile.c).card = 2 := by simp [profile.bundle_c, profile.pair_c_ne]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h] at he
    omega
  · intro h
    rw [h] at he
    omega
  · intro h
    rw [h] at he
    omega

theorem singleton_outside_core (profile : ThreePairProfile X p)
    (hXd : DisjointBundles X) (entry : Fin n) (r : Good) (hentry : X entry = {r}) :
    r ∉ profile.core := by
  obtain ⟨hea, heb, hec⟩ := profile.singleton_owner_distinct entry r hentry
  have hre : r ∈ X entry := by simp [hentry]
  intro hr
  rw [profile.core_eq_old_pairs] at hr
  rcases Finset.mem_union.mp hr with hr | hr
  · rcases Finset.mem_union.mp hr with hr | hr
    · rcases Finset.mem_union.mp hr with hr | hr
      · exact Finset.disjoint_left.mp (hXd hea) hre hr
      · exact Finset.disjoint_left.mp (hXd heb) hre hr
    · exact Finset.disjoint_left.mp (hXd hec) hre hr
  · have hrp : r = p := Finset.mem_singleton.mp hr
    exact profile.free entry (hrp ▸ hre)

end ThreePairProfile

set_option maxHeartbeats 800000 in
/-- The complete low-entry assignment. A private old singleton is moved to
`a` and enlarged; the two path ends receive preferred core pairs, and `c`
receives a pair covering the private singleton and every core individual.
The permutation hypotheses specify physical donors, while the retained-row
inequality is supplied by the ordinary edges of the two shifted paths. -/
theorem low_private_entry_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (entry zeta t : Fin n) (rho ell d m : Good) (P D : Finset Good)
    (hentry : X entry = {rho})
    (hprivate : ∀ i, i ≠ profile.a → v i rho ≤ value v i (X i))
    (hgainA : value v profile.a (X profile.a) < v profile.a rho)
    (hgainP : value v zeta (X zeta) < value v zeta P)
    (hgainD : value v t (X t) < value v t D)
    (hell : ell ∈ profile.core) (hd : d ∈ profile.core) (hm : m ∈ profile.core)
    (hPshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ P = {u, w})
    (hDshape : ∃ u w, u ∈ profile.core ∧ w ∈ profile.core ∧ D = {u, w})
    (hpartition : {rho, ell} ∪ P ∪ D ∪ {d, m} = profile.core ∪ {rho})
    (hnewdisjoint : ∀ i j : Fin 4, i ≠ j →
      Disjoint (![({rho, ell} : Finset Good), P, D, {d, m}] i)
        (![({rho, ell} : Finset Good), P, D, {d, m}] j))
    (hcoreC : ∀ g ∈ profile.core, v profile.c g ≤ v profile.c d)
    (hrhoC : v profile.c rho ≤ value v profile.c {d, m})
    (perm : Equiv.Perm (Fin n))
    (hpermA : perm profile.a = entry) (hpermP : perm zeta = profile.a)
    (hpermD : perm t = profile.b) (hpermC : perm profile.c = profile.c)
    (hretained : ∀ i, i ≠ profile.a → i ≠ zeta → i ≠ t → i ≠ profile.c →
      value v i (X i) ≤ value v i (X (perm i))) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  classical
  have hnonneg := positive_nonnegative v hv
  obtain ⟨hea, heb, _⟩ := profile.singleton_owner_distinct entry rho hentry
  have haz : profile.a ≠ zeta := by
    intro h
    exact hea (hpermA.symm.trans ((congrArg perm h).trans hpermP))
  have hat : profile.a ≠ t := by
    intro h
    exact heb (hpermA.symm.trans ((congrArg perm h).trans hpermD))
  have hac : profile.a ≠ profile.c := profile.ac
  have hzc : zeta ≠ profile.c := by
    intro h
    exact profile.ac (hpermP.symm.trans ((congrArg perm h).trans hpermC))
  have htc : t ≠ profile.c := by
    intro h
    exact profile.bc (hpermD.symm.trans ((congrArg perm h).trans hpermC))
  have hzt : zeta ≠ t := by
    intro h
    exact profile.ab (hpermP.symm.trans ((congrArg perm h).trans hpermD))
  let slot : Fin 4 → Fin n := ![profile.a, zeta, t, profile.c]
  let blocks : Fin 4 → Finset Good := ![{rho, ell}, P, D, {d, m}]
  have hs0 : slot 0 = profile.a := rfl
  have hs1 : slot 1 = zeta := rfl
  have hs2 : slot 2 = t := rfl
  have hs3 : slot 3 = profile.c := rfl
  have hb0 : blocks 0 = {rho, ell} := rfl
  have hb1 : blocks 1 = P := rfl
  have hb2 : blocks 2 = D := rfl
  have hb3 : blocks 3 = {d, m} := rfl
  have hslot : Function.Injective slot := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [slot]
  have hinventory : releasedGoods X perm (Finset.univ.image slot) = profile.core ∪ {rho} := by
    rw [image_fin_four, hs0, hs1, hs2, hs3]
    ext g
    constructor
    · intro hg
      change g ∈ pool X ∪ ({profile.a, zeta, t, profile.c} : Finset (Fin n)).biUnion
        (fun i => X (perm i)) at hg
      rcases Finset.mem_union.mp hg with hg | hg
      · have hgp : g = p := (profile.free_iff g).mp ((mem_pool X g).mp hg)
        apply Finset.mem_union_left
        rw [profile.core_eq_old_pairs]
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hgp)
      · obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
        have hi' : i = profile.a ∨ i = zeta ∨ i = t ∨ i = profile.c := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
        rcases hi' with hia | hiz | hit | hic
        · subst i
          apply Finset.mem_union_right
          simpa only [hpermA, hentry] using hgi
        · subst i
          apply Finset.mem_union_left
          rw [profile.core_eq_old_pairs]
          apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply Finset.mem_union_left
          simpa only [hpermP] using hgi
        · subst i
          apply Finset.mem_union_left
          rw [profile.core_eq_old_pairs]
          apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          simpa only [hpermD] using hgi
        · subst i
          apply Finset.mem_union_left
          rw [profile.core_eq_old_pairs]
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          simpa only [hpermC] using hgi
    · intro hg
      change g ∈ pool X ∪ ({profile.a, zeta, t, profile.c} : Finset (Fin n)).biUnion
        (fun i => X (perm i))
      rcases Finset.mem_union.mp hg with hg | hg
      · rw [profile.core_eq_old_pairs] at hg
        rcases Finset.mem_union.mp hg with hg | hg
        · rcases Finset.mem_union.mp hg with hg | hg
          · rcases Finset.mem_union.mp hg with hg | hg
            · apply Finset.mem_union_right
              exact Finset.mem_biUnion.mpr ⟨zeta, by simp,
                by simpa only [hpermP] using hg⟩
            · apply Finset.mem_union_right
              exact Finset.mem_biUnion.mpr ⟨t, by simp,
                by simpa only [hpermD] using hg⟩
          · apply Finset.mem_union_right
            exact Finset.mem_biUnion.mpr ⟨profile.c, by simp,
              by simpa only [hpermC] using hg⟩
        · apply Finset.mem_union_left
          exact (mem_pool X g).mpr ((profile.free_iff g).mpr (Finset.mem_singleton.mp hg))
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨profile.a, by simp,
          by simpa only [hpermA, hentry] using hg⟩
  have hparts : Finset.univ.biUnion blocks = profile.core ∪ {rho} := by
    rw [biUnion_fin_four, hb0, hb1, hb2, hb3]
    exact hpartition
  have hsub : ∀ j, blocks j ⊆ profile.core ∪ {rho} := by
    intro j g hg
    rw [← hparts]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩
  obtain ⟨Y, hYd, hYcomplete, hYslots, hYretained⟩ := indexed_physical_reassignment
    X hXd perm slot hslot (profile.core ∪ {rho}) hinventory blocks hsub hnewdisjoint
  have hcomplete : Complete Y := hYcomplete hparts.symm.le
  have hYa : Y profile.a = {rho, ell} := by simpa only [hs0, hb0] using hYslots 0
  have hYz : Y zeta = P := by simpa only [hs1, hb1] using hYslots 1
  have hYt : Y t = D := by simpa only [hs2, hb2] using hYslots 2
  have hYc : Y profile.c = {d, m} := by simpa only [hs3, hb3] using hYslots 3
  have hnoSlot : ∀ i, i ≠ profile.a → i ≠ zeta → i ≠ t → i ≠ profile.c →
      ¬ ∃ j, slot j = i := by
    intro i hia hiz hit hic ⟨j, hj⟩
    fin_cases j <;> simp_all [slot]
  have hrow : ∀ i, i ≠ profile.a → i ≠ zeta → i ≠ t → i ≠ profile.c →
      Y i = X (perm i) := by
    intro i hia hiz hit hic
    exact hYretained i (hnoSlot i hia hiz hit hic)
  have hrhoA : v profile.a rho ≤ value v profile.a (Y profile.a) := by
    rw [hYa]
    have hsubrho : ({rho} : Finset Good) ⊆ {rho, ell} := by
      intro g hg
      have hgr := Finset.mem_singleton.mp hg
      subst g
      simp
    simpa only [value_singleton] using value_mono v hnonneg profile.a hsubrho
  have hfloor : ∀ i, i ≠ profile.c → value v i (X i) ≤ value v i (Y i) := by
    intro i hic
    by_cases hia : i = profile.a
    · subst i
      exact hgainA.le.trans hrhoA
    · by_cases hiz : i = zeta
      · subst i
        simpa only [hYz] using hgainP.le
      · by_cases hit : i = t
        · subst i
          simpa only [hYt] using hgainD.le
        · rw [hrow i hia hiz hit hic]
          exact hretained i hia hiz hit hic
  have hshape : ∀ j, (∃ z, Y j = {z}) ∨
      ∃ u w, u ∈ profile.core ∪ {rho} ∧ w ∈ profile.core ∪ {rho} ∧ Y j = {u, w} := by
    intro j
    by_cases hjs : ∃ k, slot k = j
    · obtain ⟨k, rfl⟩ := hjs
      rw [hYslots]
      fin_cases k
      · exact Or.inr ⟨rho, ell, by simp, Finset.mem_union_left _ hell, hb0⟩
      · obtain ⟨u, w, hu, hw, hP⟩ := hPshape
        exact Or.inr ⟨u, w, Finset.mem_union_left _ hu, Finset.mem_union_left _ hw, hb1.trans hP⟩
      · obtain ⟨u, w, hu, hw, hD⟩ := hDshape
        exact Or.inr ⟨u, w, Finset.mem_union_left _ hu, Finset.mem_union_left _ hw, hb2.trans hD⟩
      · exact Or.inr ⟨d, m, Finset.mem_union_left _ hd, Finset.mem_union_left _ hm, hb3⟩
    · have hja : perm j ≠ profile.a := by
        intro heq
        have hjz : j = zeta := perm.injective (heq.trans hpermP.symm)
        exact hjs ⟨1, hs1.trans hjz.symm⟩
      have hjb : perm j ≠ profile.b := by
        intro heq
        have hjt : j = t := perm.injective (heq.trans hpermD.symm)
        exact hjs ⟨2, hs2.trans hjt.symm⟩
      have hjc : perm j ≠ profile.c := by
        intro heq
        have hjc : j = profile.c := perm.injective (heq.trans hpermC.symm)
        exact hjs ⟨3, hs3.trans hjc.symm⟩
      obtain ⟨z, hz⟩ := profile.singletons (perm j) hja hjb hjc
      exact Or.inl ⟨z, (hYretained j hjs).trans hz⟩
  have hbound : ∀ i g, g ∈ profile.core ∪ {rho} → v i g ≤ value v i (Y i) := by
    intro i g hg
    by_cases hic : i = profile.c
    · subst i
      rw [hYc]
      rcases Finset.mem_union.mp hg with hg | hg
      · have hdPair : v profile.c d ≤ value v profile.c {d, m} := by
          have hsd : ({d} : Finset Good) ⊆ {d, m} := by
            intro z hz
            have hzd := Finset.mem_singleton.mp hz
            subst z
            simp
          simpa only [value_singleton] using value_mono v hnonneg profile.c hsd
        exact (hcoreC g hg).trans hdPair
      · have hgr := Finset.mem_singleton.mp hg
        subst g
        exact hrhoC
    · rcases Finset.mem_union.mp hg with hg | hg
      · exact (profile.core_individual_bound v hv hXd hXe hmax i g hg).trans (hfloor i hic)
      · have hgr := Finset.mem_singleton.mp hg
        subst g
        by_cases hia : i = profile.a
        · subst i
          exact hrhoA
        · exact (hprivate i hia).trans (hfloor i hic)
  exact ⟨Y, hYd, hcomplete, efx_pairs_from_tail_bounds v hnonneg Y _ hshape hbound⟩

end EFXExcessFour

#print axioms EFXExcessFour.disjoint_path_permutation
#print axioms EFXExcessFour.private_entry_in_three_pair_profile
#print axioms EFXExcessFour.minimal_entry_paths_disjoint
#print axioms EFXExcessFour.three_block_menu_reassignment
#print axioms EFXExcessFour.opposing_menu_unique_acceptance
#print axioms EFXExcessFour.opposing_menu_common_favourite
#print axioms EFXExcessFour.low_private_entry_completion
