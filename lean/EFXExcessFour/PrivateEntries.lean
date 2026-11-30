module

public import EFXExcessFour.Sources

/-!
# Minimal nonsource ancestors and physical private entries

An exclusive source region contains a minimal nonsource ancestor of each
nonsource endpoint. Its incoming neighbours are sources. Consequently, when
only one source can reach the endpoint, its old singleton is preferred by
that source and covered by every other old utility. No bound on path length
or on the number of agents is used.
-/

@[expose] public section

namespace EFXExcessFour

theorem reachable_map {A B : Type*} (R : A → A → Prop) (S : B → B → Prop)
    (f : A → B) (hf : ∀ a b, R a b → S (f a) (f b)) {a b : A}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen S (f a) (f b) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a c hac hcb ih => exact Relation.ReflTransGen.head (hf a c hac) ih

/-- A nonsource in a finite acyclic graph has a nonsource ancestor all of
whose incoming neighbours are sources in the original graph. -/
theorem minimal_nonsource_ancestor {Vertex : Type*} [Fintype Vertex]
    (Edge : Vertex → Vertex → Prop) (hacyc : DirectedAcyclic Edge)
    (target : Vertex) (htarget : ∃ w, Edge w target) :
    ∃ entry, (∃ w, Edge w entry) ∧ Relation.ReflTransGen Edge entry target ∧
      (∀ w, Edge w entry → ∀ z, ¬ Edge z w) := by
  classical
  let Nonsource := {v : Vertex // ∃ w, Edge w v}
  let subEdge : Nonsource → Nonsource → Prop := fun a b => Edge a.val b.val
  have hac : DirectedAcyclic subEdge := by
    intro a b hab hba
    apply hacyc a.val b.val hab
    exact reachable_map subEdge Edge Subtype.val (fun _ _ h => h) hba
  obtain ⟨entry, hentry, hpath⟩ :=
    finite_source_ancestor subEdge hac (⟨target, htarget⟩ : Nonsource)
  refine ⟨entry.val, entry.property,
    reachable_map subEdge Edge Subtype.val (fun _ _ h => h) hpath, ?_⟩
  intro w hwe z hzw
  exact hentry (⟨w, z, hzw⟩ : Nonsource) hwe

/-- With exclusive ancestry from `source`, a minimal nonsource entry has
exactly `source` as an incoming neighbour. -/
theorem exclusive_source_entry {Vertex : Type*} [Fintype Vertex]
    (Edge : Vertex → Vertex → Prop) (hacyc : DirectedAcyclic Edge)
    (source target : Vertex) (htarget : ∃ w, Edge w target)
    (hexclusive : ∀ s, (∀ w, ¬ Edge w s) →
      Relation.ReflTransGen Edge s target → s = source) :
    ∃ entry, Edge source entry ∧ Relation.ReflTransGen Edge entry target ∧
      (∀ w, w ≠ source → ¬ Edge w entry) ∧
      (∀ w, Edge w entry → ∀ z, ¬ Edge z w) := by
  obtain ⟨entry, ⟨pred, hpred⟩, hpath, hminimal⟩ :=
    minimal_nonsource_ancestor Edge hacyc target htarget
  have hpredSource : pred = source :=
    hexclusive pred (hminimal pred hpred) (Relation.ReflTransGen.head hpred hpath)
  subst pred
  refine ⟨entry, hpred, hpath, ?_, hminimal⟩
  intro w hne hwe
  exact hne (hexclusive w (hminimal w hwe) (Relation.ReflTransGen.head hwe hpath))

/-- A private entry is an actual old singleton, not a symbolic representative
of a value. Its privacy inequalities quantify over every original observer.
The hypothesis that nonsingleton owners are sources belongs to the separate
three-source structural reduction. -/
theorem physical_private_entry {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (g : Good) (hg : Free X g)
    (hnonsingleton : ∀ i, 2 ≤ (X i).card → ∀ j, ¬ Envy v X j i)
    (source target : Fin n) (htarget : ∃ w, Envy v X w target)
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
    exact hnonsingleton entry htwo source hedge
  have hone : (X entry).card = 1 := by omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
  refine ⟨entry, r, hr, ?_, ?_, hpath, hminimal⟩
  · simpa [Envy, hr] using hedge
  · intro i hi
    have hle := le_of_not_gt (hprivacy i hi)
    simpa [Envy, hr] using hle

end EFXExcessFour

#print axioms EFXExcessFour.minimal_nonsource_ancestor
#print axioms EFXExcessFour.physical_private_entry
