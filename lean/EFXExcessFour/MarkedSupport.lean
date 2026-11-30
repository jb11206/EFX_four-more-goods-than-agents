module

public import EFXExcessFour.OpposingPaths
public import EFXExcessFour.PriorityPaths

/-!
# Utility coverage at a marked endpoint

The proof uses an actual earlier vertex on an old path. It derives strict
coverage of the free good from the forbidden path exchange, then covers all
allocated core individuals through the chosen favourite. No marked-edge
exclusion is assumed here.
-/

@[expose] public section

namespace EFXExcessFour

namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

def allocatedCore (profile : ThreePairProfile X p) : Finset Good :=
  {profile.x, profile.alpha, profile.y, profile.beta, profile.d, profile.e}

theorem pair_deletion_le {Agent : Type*} (v : Valuation Agent Good)
    (i : Agent) (B : Finset Good) (hcard : B.card = 2) (bound : ℝ)
    (hbound : ∀ g ∈ B, v i g ≤ bound) (g : Good) (hg : g ∈ B) :
    value v i (B.erase g) ≤ bound := by
  have hone : (B.erase g).card = 1 := by
    rw [Finset.card_erase_of_mem hg, hcard]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
  have hzmem : z ∈ B := Finset.erase_subset g B (by simp [hz])
  simpa only [hz, value_singleton] using hbound z hzmem

/-- Every old nonempty deletion is an allocated-core individual or the
empty deletion of an old singleton. -/
theorem old_deletion_bounded_by_favourite
    (profile : ThreePairProfile X p)
    (v : Valuation (Fin n) Good) (hv : Nonnegative v) (i : Fin n) (f : Good)
    (hf : ∀ g ∈ profile.allocatedCore, v i g ≤ v i f)
    (j : Fin n) (g : Good) (hg : g ∈ X j) :
    value v i ((X j).erase g) ≤ v i f := by
  by_cases hja : j = profile.a
  · subst j
    apply pair_deletion_le v i (X profile.a)
      (by simp [profile.bundle_a, profile.pair_a_ne]) (v i f) _ g hg
    intro z hz
    apply hf z
    have hz' : z = profile.x ∨ z = profile.alpha := by simpa [profile.bundle_a] using hz
    rcases hz' with rfl | rfl <;> simp [allocatedCore]
  · by_cases hjb : j = profile.b
    · subst j
      apply pair_deletion_le v i (X profile.b)
        (by simp [profile.bundle_b, profile.pair_b_ne]) (v i f) _ g hg
      intro z hz
      apply hf z
      have hz' : z = profile.y ∨ z = profile.beta := by simpa [profile.bundle_b] using hz
      rcases hz' with rfl | rfl <;> simp [allocatedCore]
    · by_cases hjc : j = profile.c
      · subst j
        apply pair_deletion_le v i (X profile.c)
          (by simp [profile.bundle_c, profile.pair_c_ne]) (v i f) _ g hg
        intro z hz
        apply hf z
        have hz' : z = profile.d ∨ z = profile.e := by simpa [profile.bundle_c] using hz
        rcases hz' with rfl | rfl <;> simp [allocatedCore]
      · obtain ⟨z, hz⟩ := profile.singletons j hja hjb hjc
        have hgz : g = z := by simpa [hz] using hg
        subst g
        simpa [hz] using hv i f

end ThreePairProfile

/-- Every physical individual in an unenvied bundle lies below every old
utility, regardless of the bundle's size. -/
theorem unenvied_bundle_individual_bound {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v)
    (X : Allocation Agent Good) (s : Agent) (hs : ∀ i, ¬ Envy v X i s)
    (g : Good) (hg : g ∈ X s) : ∀ i, v i g ≤ value v i (X i) := by
  intro i
  have hm := value_mono v hv i (Finset.singleton_subset_iff.mpr hg)
  simpa only [value_singleton] using hm.trans (le_of_not_gt (hs i))

/-- The one-path bound implies that the allocated-core favourite exceeds
the whole proposed replacement at the endpoint. -/
theorem marked_endpoint_replacement_bound {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    {r w : Fin n} {vertices : List (Fin n)}
    (path : SimpleDirectedPath (Envy v X) r w vertices)
    (earlier : Fin n) (hearlier : earlier ∈ vertices) (hpriority : earlier < w)
    (f : Good) (hf : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f)
    (D : Finset Good) (hsub : D ⊆ X r ∪ {p})
    (hsafe : DeletionSafe v (fun i => value v i (X i)) D) :
    value v w D < v w f := by
  obtain ⟨j, _, g, hg, hlt⟩ :=
    one_path_retained_deletion_witness v hv X hXd hXe hmax p profile.free
      path earlier hearlier hpriority D hsub hsafe
  exact hlt.trans_le (profile.old_deletion_bounded_by_favourite v hv w f hf j g hg)

/-- A marked endpoint's allocated-core favourite strictly exceeds the free
good and therefore covers the entire seven-good core. -/
theorem marked_endpoint_core_coverage {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    {r w : Fin n} {vertices : List (Fin n)}
    (hr : ∀ i, ¬ Envy v X i r)
    (path : SimpleDirectedPath (Envy v X) r w vertices)
    (earlier : Fin n) (hearlier : earlier ∈ vertices) (hpriority : earlier < w)
    (f : Good) (hf : ∀ g ∈ profile.allocatedCore, v w g ≤ v w f) :
    v w p < v w f ∧ ∀ g ∈ profile.core, v w g ≤ v w f := by
  have hnonneg := positive_nonnegative v hv
  obtain ⟨h, hh⟩ := maximal_bundles_nonempty v hv X hXd hXe hmax p profile.free r
  have hph : p ≠ h := by
    intro heq
    subst h
    exact profile.free r hh
  have hsafe : DeletionSafe v (fun i => value v i (X i)) {p, h} :=
    pair_safe v _ p h (fun i => value_nonnegative v hnonneg i (X i))
      (free_good_le v hnonneg X hXd hXe hmax p profile.free)
      (unenvied_bundle_individual_bound v hnonneg X r hr h hh)
  have hsub : {p, h} ⊆ X r ∪ {p} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp
    · exact Finset.mem_union_left _ hh
  have hlt := marked_endpoint_replacement_bound v hnonneg X hXd hXe hmax p profile
    path earlier hearlier hpriority f hf {p, h} hsub hsafe
  have hsum : value v w {p, h} = v w p + v w h := by simp [value, hph]
  have hpf : v w p < v w f := by rw [hsum] at hlt; linarith [hv w h]
  refine ⟨hpf, ?_⟩
  intro g hg
  have hcases : g = p ∨ g ∈ profile.allocatedCore := by
    simpa [ThreePairProfile.core, ThreePairProfile.allocatedCore] using hg
  rcases hcases with rfl | hg
  · exact hpf.le
  · exact hf g hg

/-- Any actual bundle containing that favourite protects the marked row
against every core-pair deletion, even if its old utility decreases. -/
theorem marked_endpoint_bundle_coverage {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Nonnegative v)
    (profileCore : Finset Good) (w : Fin n) (f : Good)
    (hcover : ∀ g ∈ profileCore, v w g ≤ v w f)
    (D : Finset Good) (hf : f ∈ D) :
    ∀ g ∈ profileCore, v w g ≤ value v w D := by
  intro g hg
  have hm := value_mono v hv w (Finset.singleton_subset_iff.mpr hf)
  exact (hcover g hg).trans (by simpa using hm)

end EFXExcessFour

#print axioms EFXExcessFour.marked_endpoint_core_coverage
