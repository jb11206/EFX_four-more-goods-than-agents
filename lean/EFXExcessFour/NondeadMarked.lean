module

public import EFXExcessFour.SoleMarkedGraph
public import EFXExcessFour.Arithmetic

/-!
# The nondead marked configuration

The named data are obtained by finite maximization and relabelling actual
physical goods. All paths, favourite comparisons, and ancestry exclusions
are consequences of the concrete allocation and source graph.
-/

@[expose] public section

namespace EFXExcessFour

structure NondeadMarkedData
    {n : ℕ} {Good : Type*} [DecidableEq Good]
    (v : Valuation (Fin n) Good) (X : Allocation (Fin n) Good)
    (p : Good) (profile : ThreePairProfile X p) where
  w : Fin n
  xi : Fin n
  eta : Fin n
  earlier : Fin n
  left : List (Fin n)
  middle : List (Fin n)
  right : List (Fin n)
  path_a : SimpleDirectedPath (Envy v X) profile.a w left
  path_b : SimpleDirectedPath (Envy v X) profile.b xi middle
  path_c : SimpleDirectedPath (Envy v X) profile.c eta right
  source_a : ∀ i, ¬ Envy v X i profile.a
  source_b : ∀ i, ¬ Envy v X i profile.b
  source_c : ∀ i, ¬ Envy v X i profile.c
  earlier_mem : earlier ∈ left
  earlier_lt : earlier < w
  favourite_w : ∀ g ∈ profile.allocatedCore, v w g ≤ v w profile.d
  favourite_eta : ∀ g ∈ profile.allocatedCore, v eta g ≤ v eta profile.y
  favourite_xi_a : ∀ g ∈ X profile.a, v xi g ≤ v xi profile.x
  gain_w : value v w (X w) < value v w {p, profile.d}
  gain_xi : value v xi (X xi) < value v xi {p, profile.x}
  gain_eta : value v eta (X eta) < value v eta {p, profile.y}
  not_c_w : ¬ Relation.ReflTransGen (Envy v X) profile.c w
  not_a_xi : ¬ Relation.ReflTransGen (Envy v X) profile.a xi
  not_c_xi : ¬ Relation.ReflTransGen (Envy v X) profile.c xi
  not_a_eta : ¬ Relation.ReflTransGen (Envy v X) profile.a eta
  not_b_eta : ¬ Relation.ReflTransGen (Envy v X) profile.b eta

namespace NondeadMarkedData

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

theorem sources (data : NondeadMarkedData v X p profile) :
    ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s := by
  intro s hs
  rcases (profile.mem_pairOwners s).mp hs with hs | hs | hs
  · subst s
    exact data.source_a
  · subst s
    exact data.source_b
  · subst s
    exact data.source_c

theorem mark (data : NondeadMarkedData v X p profile) :
    MarkedSourceEdge v X p profile profile.a profile.c :=
  ⟨data.w, profile.d, data.left, data.path_a, by simp [profile.bundle_c],
    data.favourite_w, data.gain_w, data.earlier, data.earlier_mem, data.earlier_lt⟩

theorem disjoint_ab (data : NondeadMarkedData v X p profile) :
    ∀ i, i ∈ data.left → i ∈ data.middle → False :=
  simple_paths_disjoint_of_unreachable data.path_a data.path_b data.not_a_xi

theorem disjoint_ac (data : NondeadMarkedData v X p profile) :
    ∀ i, i ∈ data.left → i ∈ data.right → False := by
  intro i hiA hiC
  exact simple_paths_disjoint_of_unreachable data.path_c data.path_a data.not_c_w i hiC hiA

theorem disjoint_bc (data : NondeadMarkedData v X p profile) :
    ∀ i, i ∈ data.middle → i ∈ data.right → False := by
  intro i hiB hiC
  exact simple_paths_disjoint_of_unreachable data.path_c data.path_b data.not_c_xi i hiC hiB

end NondeadMarkedData

/-- Choose actual favourites, name them inside their existing pairs, and
derive the full ancestry information of the nondead configuration. -/
theorem exists_nondead_marked_data
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v) (hgeneric : Generic v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (hSources : ∀ s ∈ profile.pairOwners, ∀ i, ¬ Envy v X i s)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (hmark : MarkedSourceEdge v X p profile profile.a profile.c)
    (hcLive : ¬ DeadSource v X p profile profile.c) :
    ∃ q : ThreePairProfile X p, q.a = profile.a ∧ q.b = profile.b ∧ q.c = profile.c ∧
      q.allocatedCore = profile.allocatedCore ∧ Nonempty (NondeadMarkedData v X p q) := by
  classical
  obtain ⟨xi, g, hxi, hg, hxiGain⟩ :=
    marked_ac_forces_ba v hv X hXd hXe hmax p profile hSources hmark
  obtain ⟨x, hx, hbestA⟩ := Finset.exists_max_image (X profile.a) (v xi) ⟨g, hg⟩
  have hxiGainX : value v xi (X xi) < value v xi {p, x} := by
    have hpg : p ≠ g := fun heq => profile.free profile.a
      (Eq.mp (congrArg (fun z : Good => z ∈ X profile.a) heq.symm) hg)
    have hpx : p ≠ x := fun heq => profile.free profile.a
      (Eq.mp (congrArg (fun z : Good => z ∈ X profile.a) heq.symm) hx)
    have hG : value v xi {p, g} = v xi p + v xi g := by simp [value, hpg]
    have hF : value v xi {p, x} = v xi p + v xi x := by simp [value, hpx]
    rw [hG] at hxiGain
    rw [hF]
    linarith [hbestA g hg]
  obtain ⟨eta, k, heta, hk, hetaGain⟩ :=
    marked_ac_nondead_forces_cb v hv X hXd hXe hmax p profile hSources hmark hcLive
  have hetaActive : CoreActive v X p profile eta :=
    ⟨k, (profile.mem_allocatedCore_iff k).mpr ⟨profile.b, by simp, hk⟩, hetaGain⟩
  obtain ⟨y, hyCore, hbestEta, hetaGainY⟩ := coreActive_exists_favorite v X p profile eta hetaActive
  have hy : y ∈ X profile.b := by
    obtain ⟨s, hs, hys⟩ := (profile.mem_allocatedCore_iff y).mp hyCore
    rcases (profile.mem_pairOwners s).mp hs with hs | hs | hs
    · subst s
      exact False.elim (markedSourceEdge_no_reverse v hv X hXd hXe hmax p profile hSources
        profile.a profile.c (by simp) (by simp) hmark ⟨eta, y, heta, hys, hetaGainY⟩)
    · subst s
      exact hys
    · subst s
      exact False.elim (profile_sourceEdge_irrefl v hv X hXd hXe hmax p profile profile.c (by simp)
        ⟨eta, y, heta, hys, hetaGainY⟩)
  obtain ⟨w, d, left, pa, hd, hbestW, hgainW, earlier, hearlier, hpriority⟩ := hmark
  obtain ⟨q, hqa, hqb, hqc, hqx, hqy, hqd, hcore, howners⟩ :=
    profile.exists_named_three_goods x y d hx hy hd
  have hSourcesQ : ∀ s ∈ q.pairOwners, ∀ i, ¬ Envy v X i s := by
    intro s hs
    apply hSources s
    simpa only [howners] using hs
  have hmarkQ : MarkedSourceEdge v X p q q.a q.c := by
    rw [hqa, hqc]
    apply markedSourceEdge_of_same_core v X p profile q hcore
    exact ⟨w, d, left, pa, hd, hbestW, hgainW, earlier, hearlier, hpriority⟩
  have hxiGainQ : value v xi (X xi) < value v xi {p, q.x} := by simpa only [hqx] using hxiGainX
  have hetaGainQ : value v eta (X eta) < value v eta {p, q.y} := by simpa only [hqy] using hetaGainY
  have hxiQ : Relation.ReflTransGen (Envy v X) q.b xi := by simpa only [hqb] using hxi
  have hetaQ : Relation.ReflTransGen (Envy v X) q.c eta := by simpa only [hqc] using heta
  have hcLiveQ : ¬ DeadSource v X p q q.c := by
    intro hdead
    exact hdead eta hetaQ ⟨q.y, by simp [ThreePairProfile.allocatedCore], hetaGainQ⟩
  have hnoAB := marked_nondead_no_ab v hv hgeneric X hXd hXe hmax p q hSourcesQ hnone hmarkQ hcLiveQ
  obtain ⟨middle, pb⟩ := exists_simple_directed_path (Envy v X) hxiQ
  obtain ⟨right, pc⟩ := exists_simple_directed_path (Envy v X) hetaQ
  have hxiEx := marked_b_to_a_exclusive v hv X hXd hXe hmax p q hSourcesQ hmarkQ
    xi q.x (by simp [q.bundle_a]) hxiGainQ
  refine ⟨q, hqa, hqb, hqc, hcore, ⟨{
    w := w, xi := xi, eta := eta, earlier := earlier,
    left := left, middle := middle, right := right,
    path_a := by simpa only [hqa] using pa,
    path_b := pb, path_c := pc,
    source_a := hSourcesQ q.a (by simp), source_b := hSourcesQ q.b (by simp),
    source_c := hSourcesQ q.c (by simp), earlier_mem := hearlier, earlier_lt := hpriority,
    favourite_w := by simpa only [hcore, hqd] using hbestW,
    favourite_eta := by simpa only [hcore, hqy] using hbestEta,
    favourite_xi_a := by simpa only [hqa, hqx] using hbestA,
    gain_w := by simpa only [hqd] using hgainW,
    gain_xi := hxiGainQ, gain_eta := hetaGainQ,
    not_c_w := ?_, not_a_xi := hxiEx.1, not_c_xi := hxiEx.2,
    not_a_eta := ?_, not_b_eta := ?_ }⟩⟩
  · intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p q q.c (by simp)
      ⟨w, q.d, hpath, by simp [q.bundle_c], by simpa only [hqd] using hgainW⟩
  · intro hpath
    exact hnoAB ⟨eta, q.y, hpath, by simp [q.bundle_b], hetaGainQ⟩
  · intro hpath
    exact profile_sourceEdge_irrefl v hv X hXd hXe hmax p q q.b (by simp)
      ⟨eta, q.y, hpath, by simp [q.bundle_b], hetaGainQ⟩

end EFXExcessFour

#print axioms EFXExcessFour.exists_nondead_marked_data
