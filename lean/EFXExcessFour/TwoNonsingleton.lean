module

public import EFXExcessFour.PathExchange
public import EFXExcessFour.Endgame
public import EFXExcessFour.Sources

/-!
# The two-nonsingleton escape

This module establishes the physical source-bundle splits and all four
exchanges in Appendix A. Its final exclusion uses a shorter exhaustive route:
choose the later of the two sources, and apply Case 2a or Case 2b according to
that source's strict comparison. Opposite-source champion reachability makes
the order of the two champion endpoints unnecessary for this route.
-/

@[expose] public section

namespace EFXExcessFour

theorem value_offered_gt
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Positive v)
    (X : Allocation Agent Good) (g : Good) (hg : Free X g) (e : Agent) :
    value v e (X e) < value v e (X e ∪ {g}) := by
  have hset : X e ∪ {g} = insert g (X e) := by
    ext x
    simp
  have hsum : value v e (X e ∪ {g}) = value v e (X e) + v e g := by
    simp [hset, value, hg e, add_comm]
  rw [hsum]
  linarith [hv e g]

/-- A free positive good offered with any old bundle has a globally safe
champion, with its actual subset and recipient explicitly returned. -/
theorem exists_offered_champion
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Positive v)
    (X : Allocation Agent Good) (g : Good) (hg : Free X g) (e : Agent) :
    ∃ t P, P ⊆ X e ∪ {g} ∧ value v t (X t) < value v t P ∧
      DeletionSafe v (fun i => value v i (X i)) P := by
  apply exists_champion v (fun i => value v i (X i)) (X e ∪ {g})
  exact ⟨e, X e ∪ {g}, Finset.Subset.refl _, value_offered_gt v hv X g hg e⟩

/-- A safe preferred subset offered at an old source contains the free good,
uses a nonempty proper part of the source's old bundle, and does not improve
the source itself. Every assertion concerns physical sets of goods. -/
theorem offered_champion_split
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (e t : Fin n)
    (hsource : ∀ i, ¬ Envy v X i e)
    (P : Finset Good) (hsubset : P ⊆ X e ∪ {g})
    (hgain : value v t (X t) < value v t P)
    (hsafe : DeletionSafe v (fun i => value v i (X i)) P) :
    g ∈ P ∧ (P.erase g).Nonempty ∧ (X e \ P).Nonempty ∧
      value v e P ≤ value v e (X e) := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hself : value v e P ≤ value v e (X e) := by
    by_contra hbad
    exact no_safe_preferred_return_path v X hXd hXe hmax g hg e e
      Relation.ReflTransGen.refl P hsubset hsafe (lt_of_not_ge hbad)
  have hgP : g ∈ P := by
    by_contra hnot
    have hPX : P ⊆ X e := by
      intro x hx
      rcases Finset.mem_union.mp (hsubset hx) with hXe | hxg
      · exact hXe
      · have hxg' := Finset.mem_singleton.mp hxg
        subst x
        exact (hnot hx).elim
    have hle := value_mono v hnonneg t hPX
    have hsource_le : value v t (X e) ≤ value v t (X t) :=
      le_of_not_gt (hsource t)
    exact (not_lt_of_ge (hle.trans hsource_le)) hgain
  have htop : (P.erase g).Nonempty := by
    by_contra hbad
    have hempty : P.erase g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbad
    have hPs : P ⊆ ({g} : Finset Good) := by
      intro x hx
      by_cases hxg : x = g
      · simp [hxg]
      · have herase : x ∈ P.erase g := Finset.mem_erase.mpr ⟨hxg, hx⟩
        rw [hempty] at herase
        simp at herase
    have hle := value_mono v hnonneg t hPs
    have hfree := free_good_le v hnonneg X hXd hXe hmax g hg t
    have hle' : value v t P ≤ value v t (X t) := by
      calc
        value v t P ≤ value v t {g} := hle
        _ = v t g := value_singleton v t g
        _ ≤ value v t (X t) := hfree
    exact (not_lt_of_ge hle') hgain
  have hbottom : (X e \ P).Nonempty := by
    by_contra hbad
    have hempty : X e \ P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbad
    have hXP : X e ⊆ P := by
      intro x hx
      by_contra hxP
      have hmem : x ∈ X e \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
      rw [hempty] at hmem
      simp at hmem
    have hS : X e ∪ {g} ⊆ P := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hXP hx
      · have hxg := Finset.mem_singleton.mp hx
        subst x
        exact hgP
    have hle := (value_mono v hnonneg e hS).trans hself
    exact (not_lt_of_ge hle) (value_offered_gt v hv X g hg e)
  exact ⟨hgP, htop, hbottom, hself⟩

/-- The selected champions of two source offers are reached from the opposite
sources along disjoint simple old-envy paths. This constructs the two-label
cycle interface without assuming a cycle or any path-disjointness premise. -/
theorem two_sources_crossing_champions
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (a b : Fin n)
    (hcover : ∀ i, Relation.ReflTransGen (Envy v X) a i ∨
      Relation.ReflTransGen (Envy v X) b i) :
    ∃ (ta tb : Fin n) (Pa Pb : Finset Good) (left right : List (Fin n)),
      (Pa ⊆ X a ∪ {g}) ∧
      (value v ta (X ta) < value v ta Pa) ∧
      DeletionSafe v (fun i => value v i (X i)) Pa ∧
      (Pb ⊆ X b ∪ {g}) ∧
      (value v tb (X tb) < value v tb Pb) ∧
      DeletionSafe v (fun i => value v i (X i)) Pb ∧
      SimpleDirectedPath (Envy v X) a tb left ∧
      SimpleDirectedPath (Envy v X) b ta right ∧
      (∀ i, i ∈ left → i ∈ right → False) := by
  obtain ⟨ta, Pa, hPa, hga, hsa⟩ := exists_offered_champion v hv X g hg a
  obtain ⟨tb, Pb, hPb, hgb, hsb⟩ := exists_offered_champion v hv X g hg b
  have hna : ¬ Relation.ReflTransGen (Envy v X) a ta := by
    intro hpath
    exact no_safe_preferred_return_path v X hXd hXe hmax g hg a ta hpath Pa hPa hsa hga
  have hnb : ¬ Relation.ReflTransGen (Envy v X) b tb := by
    intro hpath
    exact no_safe_preferred_return_path v X hXd hXe hmax g hg b tb hpath Pb hPb hsb hgb
  have hba : Relation.ReflTransGen (Envy v X) b ta := (hcover ta).resolve_left hna
  have hab : Relation.ReflTransGen (Envy v X) a tb := (hcover tb).resolve_right hnb
  obtain ⟨left, hleft⟩ := exists_simple_directed_path (Envy v X) hab
  obtain ⟨right, hright⟩ := exists_simple_directed_path (Envy v X) hba
  refine ⟨ta, tb, Pa, Pb, left, right, hPa, hga, hsa, hPb, hgb, hsb,
    hleft, hright, ?_⟩
  intro i hiL hiR
  obtain ⟨suffix, hsuffix⟩ := hright.suffix i hiR
  exact hna ((hleft.reaches_mem i hiL).trans hsuffix.reachable)

/-- Safe old targets can tolerate one lowered observer when that observer
holds one of the two nonsingleton target types and covers the whole other
target. Every singleton target has an empty deletion. -/
theorem efx_with_one_exceptional_observer
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (Y : Allocation Agent Good) (floor : Agent → ℝ)
    (exceptional : Agent) (other : Finset Good)
    (hsafe : ∀ j, DeletionSafe v floor (Y j))
    (hfloor : ∀ i, i ≠ exceptional → floor i ≤ value v i (Y i))
    (hshape : ∀ j, Y j = Y exceptional ∨ Y j = other ∨ ∃ g, Y j = {g})
    (hdom : value v exceptional other ≤ value v exceptional (Y exceptional)) :
    EFX v Y := by
  intro i j g hg
  by_cases hi : i = exceptional
  · subst i
    rcases hshape j with heq | heq | ⟨z, heq⟩
    · rw [heq]
      exact value_mono v hv exceptional (Finset.erase_subset g (Y exceptional))
    · rw [heq]
      exact (value_mono v hv exceptional (Finset.erase_subset g other)).trans hdom
    · have hgz : g = z := by simpa [heq] using hg
      subst g
      simpa [heq] using value_nonnegative v hv exceptional (Y exceptional)
  · exact (hsafe j i g hg).trans (hfloor i hi)

theorem contradiction_of_one_possible_loser
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X Y : Allocation (Fin n) Good)
    (hmax : LexMaximal v X) (hYd : DisjointBundles Y) (hYe : EFX v Y)
    (loser winner : Fin n) (hpriority : winner < loser)
    (hweak : ∀ i, i ≠ loser → value v i (X i) ≤ value v i (Y i))
    (hgain : value v winner (X winner) < value v winner (Y winner)) : False := by
  apply hmax Y hYd hYe
  apply lex_improves_of_gain_before_losses winner
  · intro i hi
    exact hweak i (ne_of_lt (hi.trans hpriority))
  · exact hgain

/-- A permutation of the old bundles with one safe champion replacement
has only two possible nonsingleton targets. If the one possibly lowered
observer receives the intact target and covers the replacement, an earlier
strictly improving row contradicts lexicographic maximality. -/
theorem two_target_permutation_contradiction
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g)
    (source preserved loser receiver winner : Fin n)
    (hpriority : winner < loser) (hrl : receiver ≠ loser)
    (hsingle : ∀ d, d ≠ source → d ≠ preserved → ∃ z, X d = {z})
    (perm : Equiv.Perm (Fin n))
    (hreceiver : perm receiver = source) (hloser : perm loser = preserved)
    (D : Finset Good) (hsubset : D ⊆ X source ∪ {g})
    (hsafe : DeletionSafe v (fun d => value v d (X d)) D)
    (hgain : value v receiver (X receiver) < value v receiver D)
    (hfloor : ∀ d, d ≠ loser → d ≠ receiver →
      value v d (X d) ≤ value v d (X (perm d)))
    (hwinner : winner = receiver ∨
      value v winner (X winner) < value v winner (X (perm winner)))
    (hdom : value v loser D ≤ value v loser (X preserved)) : False := by
  classical
  let Y : Allocation (Fin n) Good := Function.update (fun d => X (perm d)) receiver D
  have hsub : D ⊆ X (perm receiver) ∪ {g} := by simpa [hreceiver] using hsubset
  obtain ⟨hYd, htargets⟩ := permuted_replacement_valid v X hXd hXe g hg perm
    receiver D hsub hsafe
  have hYloser : Y loser = X preserved := by
    simp [Y, Function.update_of_ne (Ne.symm hrl), hloser]
  have hweak : ∀ d, d ≠ loser → value v d (X d) ≤ value v d (Y d) := by
    intro d hdl
    by_cases hdr : d = receiver
    · subst d
      simpa [Y] using hgain.le
    · simpa [Y, Function.update_of_ne hdr] using hfloor d hdl hdr
  have hYe : EFX v Y := by
    apply efx_with_one_exceptional_observer v hv Y
      (fun d => value v d (X d)) loser D htargets hweak
    · intro d
      by_cases hdr : d = receiver
      · subst d
        exact Or.inr (Or.inl (by simp [Y]))
      · by_cases hdp : perm d = preserved
        · exact Or.inl (by simp [Y, Function.update_of_ne hdr, hdp, hYloser])
        · have hds : perm d ≠ source := by
            intro heq
            exact hdr (perm.injective (heq.trans hreceiver.symm))
          obtain ⟨z, hz⟩ := hsingle (perm d) hds hdp
          exact Or.inr (Or.inr ⟨z, by simpa [Y, Function.update_of_ne hdr] using hz⟩)
    · simpa [hYloser] using hdom
  have hwin : value v winner (X winner) < value v winner (Y winner) := by
    by_cases hwr : winner = receiver
    · subst winner
      simpa [Y] using hgain
    · simpa [Y, Function.update_of_ne hwr] using hwinner.resolve_left hwr
  exact contradiction_of_one_possible_loser v X Y hmax hYd hYe loser winner
    hpriority hweak hwin

/-- Appendix A, Case 1a, for an arbitrary positive-length old-envy path.
The terminal singleton owner may lose utility, but the earlier source gains
and the terminal row covers the only other nonsingleton target. -/
theorem two_nonsingleton_case_1a
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (a b i : Fin n) (hbi : b < i)
    (hsingle : ∀ d, d ≠ a → d ≠ b → ∃ z, X d = {z})
    (vertices : List (Fin n))
    (path : SimpleDirectedPath (Envy v X) b i vertices)
    (D : Finset Good) (hsubset : D ⊆ X b ∪ {g})
    (hsafe : DeletionSafe v (fun d => value v d (X d)) D)
    (hdom : value v i (X a) < value v i D) : False := by
  classical
  let perm : Equiv.Perm (Fin n) := vertices.formPerm
  let Y : Allocation (Fin n) Good := Function.update (fun d => X (perm d)) i D
  have hpermi : perm i = b := path.formPerm_finish
  have hsub : D ⊆ X (perm i) ∪ {g} := by simpa [hpermi] using hsubset
  obtain ⟨hYd, htargets⟩ := permuted_replacement_valid v X hXd hXe g hg perm i D hsub hsafe
  have hweak : ∀ d, d ≠ i → value v d (X d) ≤ value v d (Y d) := by
    intro d hdi
    by_cases hd : d ∈ vertices
    · have h := (path.edge_to_successor d hd hdi).le
      simpa [Envy, Y, Function.update_of_ne hdi, perm] using h
    · have hp : perm d = d := List.formPerm_apply_of_notMem hd
      simp [Y, Function.update_of_ne hdi, hp]
  have hYe : EFX v Y := by
    apply efx_with_one_exceptional_observer v hv Y
      (fun d => value v d (X d)) i (X a) htargets hweak
    · intro d
      by_cases hdi : d = i
      · subst d
        exact Or.inl rfl
      · by_cases hda : perm d = a
        · exact Or.inr (Or.inl (by simp [Y, Function.update_of_ne hdi, hda]))
        · have hdb : perm d ≠ b := by
            intro heq
            exact hdi (perm.injective (heq.trans hpermi.symm))
          obtain ⟨z, hz⟩ := hsingle (perm d) hda hdb
          exact Or.inr (Or.inr ⟨z, by simpa [Y, Function.update_of_ne hdi] using hz⟩)
    · simpa [Y] using hdom.le
  have hwin : value v b (X b) < value v b (Y b) := by
    have h := path.edge_to_successor b path.start_mem (ne_of_lt hbi)
    simpa [Envy, Y, Function.update_of_ne (ne_of_lt hbi), perm] using h
  exact contradiction_of_one_possible_loser v X Y hmax hYd hYe i b hbi hweak hwin

/-- Appendix A, Case 2a. Prepending the later source to the opposite
old-envy path realizes the exchange even when that old path has no edges. -/
theorem two_nonsingleton_case_2a
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (i j k : Fin n) (hji : j < i)
    (hsingle : ∀ d, d ≠ i → d ≠ j → ∃ z, X d = {z})
    (hjk : Relation.ReflTransGen (Envy v X) j k)
    (P : Finset Good) (hsubset : P ⊆ X i ∪ {g})
    (hgain : value v k (X k) < value v k P)
    (hsafe : DeletionSafe v (fun d => value v d (X d)) P)
    (hdom : value v i P < value v i (X j)) : False := by
  classical
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v X) hjk
  have hnot : i ∉ vertices := by
    intro hi
    obtain ⟨suffix, hsuffix⟩ := path.suffix i hi
    exact no_safe_preferred_return_path v X hXd hXe hmax g hg i k
      hsuffix.reachable P hsubset hsafe hgain
  have hki : k ≠ i := by
    intro heq
    exact hnot (heq ▸ path.finish_mem)
  let Edge := fun d e => (Envy v X d e ∧ d ≠ i) ∨ (d = i ∧ e = j)
  have tail : SimpleDirectedPath Edge j k vertices :=
    (path.avoid_outgoing_from i (Or.inl hnot)).mono (fun _ _ h => Or.inl h)
  have full : SimpleDirectedPath Edge i k (i :: vertices) :=
    SimpleDirectedPath.cons (Or.inr ⟨rfl, rfl⟩) tail hnot
  let perm : Equiv.Perm (Fin n) := (i :: vertices).formPerm
  have hpermk : perm k = i := full.formPerm_finish
  have hpermi : perm i = j := by
    rcases full.edge_to_successor i full.start_mem (Ne.symm hki) with h | h
    · exact (h.2 rfl).elim
    · exact h.2
  apply two_target_permutation_contradiction v hv X hXd hXe hmax g hg
    i j i k j hji hki hsingle perm hpermk hpermi P hsubset hsafe hgain
  · intro d hdi hdk
    by_cases hd : d ∈ i :: vertices
    · rcases full.edge_to_successor d hd hdk with h | h
      · exact h.1.le
      · exact (hdi h.1).elim
    · have hp : perm d = d := List.formPerm_apply_of_notMem hd
      simp only [hp, le_refl]
  · by_cases hjk' : j = k
    · exact Or.inl hjk'
    · apply Or.inr
      have hjmem : j ∈ i :: vertices := List.mem_cons_of_mem i path.start_mem
      rcases full.edge_to_successor j hjmem hjk' with h | h
      · exact h.1
      · exact ((ne_of_lt hji) h.1).elim
  · exact hdom.le

/-- Appendix A, Case 1b. Joining the disjoint opposite paths with the one
intact-bundle edge gives a single physical permutation; only one occurrence
of the free good is used. -/
theorem two_nonsingleton_case_1b
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (a b i tb : Fin n) (hbi : b < i)
    (hsingle : ∀ d, d ≠ a → d ≠ b → ∃ z, X d = {z})
    (left right : List (Fin n))
    (hleft : SimpleDirectedPath (Envy v X) a tb left)
    (hright : SimpleDirectedPath (Envy v X) b i right)
    (hdisjoint : ∀ d, d ∈ left → d ∈ right → False)
    (P : Finset Good) (hsubset : P ⊆ X b ∪ {g})
    (hgain : value v tb (X tb) < value v tb P)
    (hsafe : DeletionSafe v (fun d => value v d (X d)) P)
    (hdom : value v i P < value v i (X a)) : False := by
  classical
  have hinot : i ∉ left := fun h => hdisjoint i h hright.finish_mem
  have htbi : tb ≠ i := by
    intro heq
    exact hinot (heq ▸ hleft.finish_mem)
  let Edge := fun d e => (Envy v X d e ∧ d ≠ i) ∨ (d = i ∧ e = a)
  have left' : SimpleDirectedPath Edge a tb left :=
    (hleft.avoid_outgoing_from i (Or.inl hinot)).mono (fun _ _ h => Or.inl h)
  have right' : SimpleDirectedPath Edge b i right :=
    (hright.avoid_outgoing_from i (Or.inr rfl)).mono (fun _ _ h => Or.inl h)
  have full : SimpleDirectedPath Edge b tb (right ++ left) :=
    right'.append_edge left' (Or.inr ⟨rfl, rfl⟩) (fun d hr hl => hdisjoint d hl hr)
  let perm : Equiv.Perm (Fin n) := (right ++ left).formPerm
  have hpermtb : perm tb = b := full.formPerm_finish
  have himem : i ∈ right ++ left := List.mem_append.mpr (Or.inl hright.finish_mem)
  have hpermi : perm i = a := by
    rcases full.edge_to_successor i himem (Ne.symm htbi) with h | h
    · exact (h.2 rfl).elim
    · exact h.2
  apply two_target_permutation_contradiction v hv X hXd hXe hmax g hg
    b a i tb b hbi htbi (fun d hdb hda => hsingle d hda hdb)
    perm hpermtb hpermi P hsubset hsafe hgain
  · intro d hdi hdt
    by_cases hd : d ∈ right ++ left
    · rcases full.edge_to_successor d hd hdt with h | h
      · exact h.1.le
      · exact (hdi h.1).elim
    · have hp : perm d = d := List.formPerm_apply_of_notMem hd
      simp only [hp, le_refl]
  · by_cases hbt : b = tb
    · exact Or.inl hbt
    · apply Or.inr
      rcases full.edge_to_successor b full.start_mem hbt with h | h
      · exact h.1
      · exact ((ne_of_lt hbi) h.1).elim
  · exact hdom.le

/-- Appendix A, Case 2b. The later source takes its own offered champion set,
possibly losing utility, and thereby becomes reachable from the earlier
source. A newly released physical good then funds a second champion exchange
at current utility floors. The resulting gain contradicts the original
priority maximum. -/
theorem two_nonsingleton_case_2b
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (i j k : Fin n) (hji : j < i)
    (hsource : ∀ d, ¬ Envy v X d i)
    (hsingle : ∀ d, d ≠ i → d ≠ j → ∃ z, X d = {z})
    (hcover : ∀ d, Relation.ReflTransGen (Envy v X) i d ∨
      Relation.ReflTransGen (Envy v X) j d)
    (hjk : Relation.ReflTransGen (Envy v X) j k)
    (P : Finset Good) (hsubset : P ⊆ X i ∪ {g})
    (hgain : value v k (X k) < value v k P)
    (hsafe : DeletionSafe v (fun d => value v d (X d)) P)
    (hdom : value v i (X j) < value v i P) : False := by
  classical
  have hnonneg := positive_nonnegative v hv
  have hneji : j ≠ i := ne_of_lt hji
  obtain ⟨_, _, hbottom, hself⟩ :=
    offered_champion_split v hv X hXd hXe hmax g hg i k hsource P hsubset hgain hsafe
  let Y : Allocation (Fin n) Good := Function.update X i P
  have hYd : DisjointBundles Y := by
    apply disjoint_update X hXd i P
    intro d hdi
    apply Finset.disjoint_left.mpr
    intro z hz hzd
    rcases Finset.mem_union.mp (hsubset hz) with hzi | hzg
    · exact Finset.disjoint_left.mp (hXd (Ne.symm hdi)) hzi hzd
    · have hzg' := Finset.mem_singleton.mp hzg
      subst z
      exact hg d hzd
  have htargets : ∀ d, DeletionSafe v (fun q => value v q (X q)) (Y d) := by
    intro d
    by_cases hdi : d = i
    · subst d
      simpa [Y] using hsafe
    · simpa [Y, Function.update_of_ne hdi] using old_bundle_safe v X hXe d
  have hYold : ∀ d, d ≠ i → Y d = X d := by
    intro d hdi
    simp [Y, Function.update_of_ne hdi]
  have hYe : EFX v Y := by
    apply efx_with_one_exceptional_observer v hnonneg Y
      (fun d => value v d (X d)) i (X j) htargets
    · intro d hdi
      simp only [hYold d hdi, le_refl]
    · intro d
      by_cases hdi : d = i
      · subst d
        exact Or.inl rfl
      · by_cases hdj : d = j
        · subst d
          exact Or.inr (Or.inl (hYold j hneji))
        · obtain ⟨z, hz⟩ := hsingle d hdi hdj
          exact Or.inr (Or.inr ⟨z, (hYold d hdi).trans hz⟩)
    · simpa [Y] using hdom.le
  have holdedge : ∀ {d e}, Envy v X d e → Envy v Y d e := by
    intro d e hde
    by_cases hei : e = i
    · subst e
      exact (hsource d hde).elim
    · by_cases hdi : d = i
      · subst d
        have hlt : value v i P < value v i (X e) := hself.trans_lt hde
        simpa [Envy, Y, Function.update_of_ne hei] using hlt
      · simpa [Envy, hYold d hdi, hYold e hei] using hde
  have holdreach : ∀ {d e}, Relation.ReflTransGen (Envy v X) d e →
      Relation.ReflTransGen (Envy v Y) d e := by
    intro d e hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail hpath hedge ih => exact ih.tail (holdedge hedge)
  have hkni : k ≠ i := by
    intro heq
    subst k
    exact (not_lt_of_ge hself) hgain
  have hnew : Envy v Y k i := by
    simpa [Envy, Y, Function.update_of_ne hkni] using hgain
  have hj_i : Relation.ReflTransGen (Envy v Y) j i :=
    (holdreach hjk).tail hnew
  have huniversal : ∀ d, Relation.ReflTransGen (Envy v Y) j d := by
    intro d
    rcases hcover d with h | h
    · exact hj_i.trans (holdreach h)
    · exact holdreach h
  obtain ⟨g', hg'⟩ := hbottom
  have hg'Xi : g' ∈ X i := (Finset.mem_sdiff.mp hg').1
  have hg'P : g' ∉ P := (Finset.mem_sdiff.mp hg').2
  have hg'free : Free Y g' := by
    intro d hmem
    by_cases hdi : d = i
    · subst d
      exact hg'P (by simpa [Y] using hmem)
    · have hmemX : g' ∈ X d := by simpa [hYold d hdi] using hmem
      exact Finset.disjoint_left.mp (hXd (Ne.symm hdi)) hg'Xi hmemX
  obtain ⟨w, H, hHsubset, hHgain, hHsafe⟩ :=
    exists_offered_champion v hv Y g' hg'free j
  obtain ⟨vertices, path⟩ := exists_simple_directed_path (Envy v Y) (huniversal w)
  obtain ⟨Z, hZd, hZe, hweak, hstrict, _⟩ :=
    safe_champion_path_exchange v Y hYd hYe g' hg'free path H hHsubset hHsafe hHgain
  apply contradiction_of_one_possible_loser v X Z hmax hZd hZe i j hji
  · intro d hdi
    simpa [hYold d hdi] using hweak d
  · simpa [hYold j hneji] using hstrict j path.start_mem

/-- Once the two sources cover the old envy graph, the later source's one
strict comparison suffices. The ordering of the champion endpoints is not
needed: every champion of this source is reached from the other source. -/
theorem two_source_escape_ordered
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (i j : Fin n) (hji : j < i)
    (hsource : ∀ d, ¬ Envy v X d i)
    (hsingle : ∀ d, d ≠ i → d ≠ j → ∃ z, X d = {z})
    (hcover : ∀ d, Relation.ReflTransGen (Envy v X) i d ∨
      Relation.ReflTransGen (Envy v X) j d) : False := by
  obtain ⟨k, P, hsubset, hgain, hsafe⟩ := exists_offered_champion v hv X g hg i
  have hnot : ¬ Relation.ReflTransGen (Envy v X) i k := by
    intro hpath
    exact no_safe_preferred_return_path v X hXd hXe hmax g hg i k hpath
      P hsubset hsafe hgain
  have hjk : Relation.ReflTransGen (Envy v X) j k := (hcover k).resolve_left hnot
  obtain ⟨hgP, _, _, _⟩ :=
    offered_champion_split v hv X hXd hXe hmax g hg i k hsource P hsubset hgain hsafe
  have hne : value v i P ≠ value v i (X j) := by
    intro heq
    have hsets : P = X j := hgeneric i heq
    exact hg j (hsets ▸ hgP)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact two_nonsingleton_case_2a v (positive_nonnegative v hv) X hXd hXe hmax
      g hg i j k hji hsingle hjk P hsubset hgain hsafe hlt
  · exact two_nonsingleton_case_2b v hv X hXd hXe hmax g hg i j k hji hsource
      hsingle hcover hjk P hsubset hgain hsafe hgt

/-- The full arbitrary-size two-nonsingleton escape. No path, champion,
source, or reachability assumption remains: they are all derived from the
partial lexicographic maximum and the two possible nonsingleton owners.
The two displayed bundles need not be pairs and need not be assumed large. -/
theorem two_nonsingleton_escape
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good)
    (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (g : Good) (hg : Free X g) (a b : Fin n) (hab : a ≠ b)
    (hsingle : ∀ d, d ≠ a → d ≠ b → ∃ z, X d = {z}) : False := by
  have hsource_cases : ∀ s, (∀ d, ¬ Envy v X d s) → s = a ∨ s = b := by
    intro s hs
    by_cases hsa : s = a
    · exact Or.inl hsa
    · by_cases hsb : s = b
      · exact Or.inr hsb
      · have hcard := source_has_at_least_two_goods v hv X hXd hXe hmax g hg s hs
        obtain ⟨z, hz⟩ := hsingle s hsa hsb
        simp [hz] at hcard
  have ha : ∀ d, ¬ Envy v X d a := by
    obtain ⟨s, hsb, hs⟩ := exists_source_distinct_from v hv X hXd hXe hmax g hg b
    rcases hsource_cases s hs with hsa | hsb'
    · simpa [hsa] using hs
    · exact (hsb hsb').elim
  have hb : ∀ d, ¬ Envy v X d b := by
    obtain ⟨s, hsa, hs⟩ := exists_source_distinct_from v hv X hXd hXe hmax g hg a
    rcases hsource_cases s hs with hsa' | hsb
    · exact (hsa hsa').elim
    · simpa [hsb] using hs
  have hcover : ∀ d, Relation.ReflTransGen (Envy v X) a d ∨
      Relation.ReflTransGen (Envy v X) b d := by
    intro d
    obtain ⟨s, hs, hpath⟩ := maximal_source_ancestor v X hXd hXe hmax d
    rcases hsource_cases s hs with hsa | hsb
    · exact Or.inl (by simpa [hsa] using hpath)
    · exact Or.inr (by simpa [hsb] using hpath)
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · exact two_source_escape_ordered v hv hgeneric X hXd hXe hmax g hg b a hab' hb
      (fun d hdb hda => hsingle d hda hdb) (fun d => (hcover d).symm)
  · exact two_source_escape_ordered v hv hgeneric X hXd hXe hmax g hg a b hba' ha
      hsingle hcover

end EFXExcessFour

#print axioms EFXExcessFour.offered_champion_split
#print axioms EFXExcessFour.two_sources_crossing_champions
#print axioms EFXExcessFour.two_nonsingleton_case_2b
#print axioms EFXExcessFour.two_nonsingleton_escape
