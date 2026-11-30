module

public import EFXExcessFour.SharedEntries
public import EFXExcessFour.CutCompletion
public import EFXExcessFour.OptimalCapture
public import EFXExcessFour.PathOrientation
public import EFXExcessFour.BestPair

/-!
# The physical old-singleton rows of a three-pair profile

The matching family uses the actual nonsource rows and their actual old
goods. Its old-good labels are injective and disjoint from the seven core
goods. Restricted old-envy paths map back to paths in the original graph.
-/

@[expose] public section

namespace EFXExcessFour

theorem map_reachable
    {A B : Type*} (E : A → A → Prop) (F : B → B → Prop)
    (f : A → B) (hmap : ∀ i j, E i j → F (f i) (f j))
    {a b : A} (h : Relation.ReflTransGen E a b) :
    Relation.ReflTransGen F (f a) (f b) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head i j hij _ ih => exact Relation.ReflTransGen.head (hmap i j hij) ih

theorem SimpleDirectedPath.map_injective
    {A B : Type*} {E : A → A → Prop} {F : B → B → Prop}
    (f : A → B) (hinj : Function.Injective f)
    (hmap : ∀ i j, E i j → F (f i) (f j))
    {a b : A} {vertices : List A} (path : SimpleDirectedPath E a b vertices) :
    SimpleDirectedPath F (f a) (f b) (vertices.map f) := by
  induction path with
  | single a => exact SimpleDirectedPath.single (f a)
  | @cons a b c vertices hedge _ hfresh ih =>
    apply SimpleDirectedPath.cons (hmap a b hedge) ih
    intro hmem
    obtain ⟨i, hi, hieq⟩ := List.mem_map.mp hmem
    exact hfresh ((hinj hieq) ▸ hi)

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

abbrev SingletonRow (profile : ThreePairProfile X p) :=
  { i : Fin n // i ≠ profile.a ∧ i ≠ profile.b ∧ i ≠ profile.c }

noncomputable def oldSingleton (profile : ThreePairProfile X p)
    (i : profile.SingletonRow) : Good :=
  Classical.choose (profile.singletons i.val i.property.1 i.property.2.1 i.property.2.2)

theorem oldSingleton_bundle (profile : ThreePairProfile X p) (i : profile.SingletonRow) :
    X i.val = {profile.oldSingleton i} :=
  Classical.choose_spec (profile.singletons i.val i.property.1 i.property.2.1 i.property.2.2)

theorem oldSingleton_eq (profile : ThreePairProfile X p) (i : profile.SingletonRow)
    (g : Good) (h : X i.val = {g}) : profile.oldSingleton i = g := by
  have hsets := (profile.oldSingleton_bundle i).symm.trans h
  exact Finset.singleton_inj.mp hsets

theorem oldSingleton_injective (profile : ThreePairProfile X p) (hXd : DisjointBundles X) :
    Function.Injective profile.oldSingleton := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have hi : profile.oldSingleton i ∈ X i.val := by rw [profile.oldSingleton_bundle]; simp
  have hj : profile.oldSingleton i ∈ X j.val := by rw [profile.oldSingleton_bundle, hij]; simp
  exact Finset.disjoint_left.mp (hXd hne) hi hj

theorem oldSingleton_outside_core (profile : ThreePairProfile X p)
    (hXd : DisjointBundles X) (i : profile.SingletonRow) : profile.oldSingleton i ∉ profile.core :=
  profile.singleton_outside_core hXd i.val (profile.oldSingleton i) (profile.oldSingleton_bundle i)

noncomputable def oldSingletonGoods (profile : ThreePairProfile X p) : Finset Good :=
  Finset.univ.image profile.oldSingleton

theorem mem_oldSingletonGoods (profile : ThreePairProfile X p) (g : Good) :
    g ∈ profile.oldSingletonGoods ↔ ∃ i : profile.SingletonRow, profile.oldSingleton i = g := by
  classical
  simp only [oldSingletonGoods, Finset.mem_image, Finset.mem_univ, true_and]

theorem oldSingletonGoods_disjoint_core (profile : ThreePairProfile X p) (hXd : DisjointBundles X) :
    Disjoint profile.oldSingletonGoods profile.core := by
  apply Finset.disjoint_left.mpr
  intro g hg hgK
  obtain ⟨i, rfl⟩ := (profile.mem_oldSingletonGoods g).mp hg
  exact profile.oldSingleton_outside_core hXd i hgK

theorem core_or_oldSingletonGoods (profile : ThreePairProfile X p) (g : Good) :
    g ∈ profile.core ∨ g ∈ profile.oldSingletonGoods := by
  rcases profile.core_or_nonsource_good g with h | ⟨i, hia, hib, hic, hgi⟩
  · exact Or.inl h
  · right
    let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
    apply (profile.mem_oldSingletonGoods g).mpr
    refine ⟨row, ?_⟩
    have h : g = profile.oldSingleton row := by
      change g ∈ X row.val at hgi
      rw [profile.oldSingleton_bundle row] at hgi
      exact Finset.mem_singleton.mp hgi
    exact h.symm

abbrev singletonValuation (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) : Valuation profile.SingletonRow Good := fun i => v i.val

theorem singletonValuation_generic (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hgeneric : Generic v) : Generic (profile.singletonValuation v) :=
  fun i => hgeneric i.val

theorem singleton_old_envy (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (i j : profile.SingletonRow) :
    Envy (profile.singletonValuation v) (fun k => {profile.oldSingleton k}) i j ↔
      Envy v X i.val j.val := by
  change value v i.val {profile.oldSingleton i} < value v i.val {profile.oldSingleton j} ↔ _
  rw [← profile.oldSingleton_bundle i, ← profile.oldSingleton_bundle j]
  rfl

theorem singleton_old_reachable (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) {i j : profile.SingletonRow}
    (h : Relation.ReflTransGen
      (Envy (profile.singletonValuation v) (fun k => {profile.oldSingleton k})) i j) :
    Relation.ReflTransGen (Envy v X) i.val j.val :=
  map_reachable _ _ Subtype.val (fun a b hab => (profile.singleton_old_envy v a b).mp hab) h

theorem singleton_old_path (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) {i j : profile.SingletonRow} {vertices : List profile.SingletonRow}
    (path : SimpleDirectedPath
      (Envy (profile.singletonValuation v) (fun k => {profile.oldSingleton k})) i j vertices) :
    SimpleDirectedPath (Envy v X) i.val j.val (vertices.map Subtype.val) :=
  path.map_injective Subtype.val Subtype.val_injective
    (fun a b hab => (profile.singleton_old_envy v a b).mp hab)

theorem singleton_old_acyclic (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) :
    DirectedAcyclic (Envy (profile.singletonValuation v) (fun i => {profile.oldSingleton i})) := by
  intro i j hij hji
  exact maximal_envy_acyclic v X hXd hXe hmax i.val j.val
    ((profile.singleton_old_envy v i j).mp hij) (profile.singleton_old_reachable v hji)

end ThreePairProfile

end EFXExcessFour

#print axioms EFXExcessFour.ThreePairProfile.oldSingleton_injective
#print axioms EFXExcessFour.ThreePairProfile.singleton_old_acyclic
