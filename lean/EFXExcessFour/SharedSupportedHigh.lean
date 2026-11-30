module

public import EFXExcessFour.OutsideCapturedMatching
public import EFXExcessFour.SharedSupportedTests

/-! The two actual high-source exits of the supported-pair matching kernel. -/

@[expose] public section

namespace EFXExcessFour

theorem accepts_singletons_and_pair
    {Agent Good : Type*} [DecidableEq Good]
    (v : Valuation Agent Good) (hv : Nonnegative v) (i : Agent) (own : Finset Good)
    (a r g c : Good) (hr : v i r ≤ value v i own) (hg : v i g ≤ value v i own) :
    AcceptsThree v i own {a} {r, g} {c} := by
  intro D hD f hf
  rcases hD with rfl | rfl | rfl
  · have hfa := Finset.mem_singleton.mp hf
    subst f
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i own
  · exact deletion_bound_card_le_two v i {r, g} _ (value_nonnegative v hv i own)
      Finset.card_le_two (by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzr | hzg
        · simpa only [hzr] using hr
        · simpa only [Finset.mem_singleton.mp hzg] using hg) f hf
  · have hfc := Finset.mem_singleton.mp hf
    subst f
    simpa only [Finset.erase_singleton, value_empty] using value_nonnegative v hv i own

set_option maxHeartbeats 600000 in
/-- Once the actual three-hole exchange has restored every ordinary old
floor, a high exposed label is placed only in a singleton. The sole old
pair tail is r, which all nonsources cover by its original privacy. -/
theorem shared_supported_high_source_completion
    {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
    (v : Valuation (Fin n) Good) (hv : Positive v)
    (X : Allocation (Fin n) Good) (hXd : DisjointBundles X) (hXe : EFX v X)
    (hmax : LexMaximal v X) (p : Good) (profile : ThreePairProfile X p)
    (data : SharedEntryData v X p profile)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (z g : Good) (hzK : z ∉ profile.core) (hzr : z ≠ data.r) (hzh : z ≠ data.h)
    (hgK : g ∈ profile.core)
    (Z : Allocation profile.SingletonRow Good)
    (hinv : profile.NonsourceInventory Z {data.r, data.h, z, g})
    (hfloor : ∀ i, value v i.val (X i.val) ≤ value v i.val (Z i))
    (hshape : ∀ i, ((Z i).card ≤ 2 ∧ Z i ⊆ profile.core) ∨ ∃ old, Z i = {old})
    (hattain : profile.coreMaximum v profile.c ≤
      max (value v profile.c {p, profile.d}) (v profile.c data.r))
    (hhigh : v profile.a data.h < v profile.a z ∨
      max (value v profile.c {p, profile.d}) (v profile.c data.r) < v profile.c z) :
    ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
  have hnonneg := positive_nonnegative v hv
  have hhK := profile.singleton_outside_core hXd data.entryH data.h data.h_singleton
  have hrh := data.goods_distinct hXd
  have horder := shared_source_a_entry_order v hv X hXd hXe hmax p profile data hnone
  have hrB := shared_source_b_entry_bound v hv X hXd hXe hmax p profile data hnone
  have hBcover : ∀ f ∈ profile.core ∪ {data.r},
      v profile.b f ≤ value v profile.b {data.r, g} := by
    have hrOwn := individual_le_pair_left v hnonneg profile.b data.r g
    exact cover_core_and_entry_of_coreMaximum v X p profile profile.b {data.r, g} data.r
      (((profile.coreMaximum_le_iff v profile.b _).mpr data.favourite_b).trans
        (hrB.le.trans hrOwn)) hrOwn
  have finish (u w : Good) (huK : u ∉ profile.core) (hwK : w ∉ profile.core)
      (hur : u ≠ data.r) (hwr : w ≠ data.r) (huw : u ≠ w)
      (hpart : ({u} : Finset Good) ∪ {data.r, g} ∪ {w} = {data.r, data.h, z, g})
      (hcoverA : ∀ f ∈ profile.core ∪ {data.r}, v profile.a f ≤ v profile.a u)
      (hcoverC : ∀ f ∈ profile.core ∪ {data.r}, v profile.c f ≤ v profile.c w) :
      ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y := by
    have hug : u ≠ g := fun heq => huK (heq.symm ▸ hgK)
    have hwg : w ≠ g := fun heq => hwK (heq.symm ▸ hgK)
    have hAB : Disjoint ({u} : Finset Good) {data.r, g} := by
      simpa only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or]
        using And.intro hur hug
    have hAC : Disjoint ({u} : Finset Good) {w} := by simpa using huw
    have hBC : Disjoint ({data.r, g} : Finset Good) {w} := by
      simpa only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_singleton] using And.intro hwr.symm hwg.symm
    have hA : ({u} : Finset Good) ⊆ {data.r, data.h, z, g} := by
      rw [← hpart]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    have hB : ({data.r, g} : Finset Good) ⊆ {data.r, data.h, z, g} := by
      rw [← hpart]
      exact Finset.subset_union_right.trans Finset.subset_union_left
    have hC : ({w} : Finset Good) ⊆ {data.r, data.h, z, g} := by
      rw [← hpart]
      exact Finset.subset_union_right
    obtain ⟨hYd, hYcomplete⟩ := profile.assembleSources_inventory Z _ hinv
      {u} {data.r, g} {w} hA hB hC hAB hAC hBC
    have hcore := profile.assembleSources_core_coverage v hv hXd hXe hmax Z
      {u} {data.r, g} {w} hfloor
      (fun f hf => by simpa only [value_singleton] using hcoverA f (Finset.mem_union_left _ hf))
      (fun f hf => hBcover f (Finset.mem_union_left _ hf))
      (fun f hf => by simpa only [value_singleton] using hcoverC f (Finset.mem_union_left _ hf))
    have hrAll : ∀ i, v i data.r ≤ value v i (profile.assembleSources Z {u} {data.r, g} {w} i) := by
      intro i
      by_cases hia : i = profile.a
      · subst i
        simpa only [profile.assembleSources_a, value_singleton] using hcoverA data.r (by simp)
      by_cases hib : i = profile.b
      · subst i
        simpa only [profile.assembleSources_b] using hBcover data.r (by simp)
      by_cases hic : i = profile.c
      · subst i
        simpa only [profile.assembleSources_c, value_singleton] using hcoverC data.r (by simp)
      let row : profile.SingletonRow := ⟨i, hia, hib, hic⟩
      rw [profile.assembleSources_row Z {u} {data.r, g} {w} row]
      exact (data.private_r i hia).trans (hfloor row)
    have hYe := profile.assembleSources_efx v hnonneg Z {u} {data.r, g} {w} hshape hcore
      (fun i => accepts_singletons_and_pair v hnonneg i _ u data.r g w
        (hrAll i) (hcore i g hgK))
    exact ⟨profile.assembleSources Z {u} {data.r, g} {w}, hYd,
      hYcomplete (by rw [hpart]), hYe⟩
  rcases hhigh with haHigh | hcHigh
  · refine finish z data.h hzK hhK hzr hrh.symm hzh ?_ ?_ ?_
    · ext f
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have hcover := cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {z} data.r
        (by simpa only [value_singleton] using (data.gain_h_a.trans haHigh).le)
        (by simpa only [value_singleton] using (horder.trans haHigh).le)
      simpa only [value_singleton] using hcover
    · have hcover := cover_core_and_entry v hv X hXd hXe hmax p profile profile.c {data.h} data.r
        (by simpa only [value_singleton] using data.gain_h_c.le)
        (by simpa only [value_singleton] using
          (data.private_r profile.c profile.ac.symm).trans data.gain_h_c.le)
      simpa only [value_singleton] using hcover
  · refine finish data.h z hhK hzK hrh.symm hzr hzh.symm ?_ ?_ ?_
    · ext f
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have hcover := cover_core_and_entry v hv X hXd hXe hmax p profile profile.a {data.h} data.r
        (by simpa only [value_singleton] using data.gain_h_a.le)
        (by simpa only [value_singleton] using horder.le)
      simpa only [value_singleton] using hcover
    · have hcover := cover_core_and_entry_of_coreMaximum v X p profile profile.c {z} data.r
        (by simpa only [value_singleton] using hattain.trans hcHigh.le)
        (by simpa only [value_singleton] using (le_max_right _ _).trans hcHigh.le)
      simpa only [value_singleton] using hcover

end EFXExcessFour

#print axioms EFXExcessFour.shared_supported_high_source_completion
