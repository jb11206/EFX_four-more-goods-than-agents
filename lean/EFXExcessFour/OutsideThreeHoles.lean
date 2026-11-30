module

public import EFXExcessFour.OutsideOldReference
public import EFXExcessFour.Matching

/-! The two genuine old-only references in the three-released-good exchange. -/

@[expose] public section

namespace EFXExcessFour
namespace SharedEntryData

variable {n : ℕ} {Good : Type*} [Fintype Good] [DecidableEq Good]
variable {v : Valuation (Fin n) Good} {X : Allocation (Fin n) Good}
variable {p : Good} {profile : ThreePairProfile X p}

noncomputable def threeReleasedOld (data : SharedEntryData v X p profile) (z : Good) : Finset Good :=
  profile.oldSingletonGoods \ {data.r, data.h, z}

/-- The first reference combines captured outside singletons with the
original inside r suffix; the second uses the original r and h suffixes.
Their maps saturate the identical actual old-good set. Hall's three-hole
exchange then leaves s,t and exactly one of the two outside pair candidates. -/
theorem outside_three_hole_exchange (data : SharedEntryData v X p profile)
    (hv : Positive v) (hXd : DisjointBundles X) (hXe : EFX v X) (hmax : LexMaximal v X)
    (hnone : ¬ ∃ Y : Allocation (Fin n) Good, DisjointBundles Y ∧ Complete Y ∧ EFX v Y)
    (z : Good) (hz : z ∈ data.outsideOld) (o k : data.OutsideRow) (hok : o ≠ k)
    (O : Allocation data.OutsideRow Good)
    (hO : OldSingletonMatching data.outsideValuation (data.outsideOld.erase z)
      data.outsideFloor {o, k} O)
    (t : Fin n) (ht : Relation.ReflTransGen (Envy v X) data.entryH t) :
    ∃ (tRow e : profile.SingletonRow)
      (mu : {g : Good // g ∈ data.threeReleasedOld z} → profile.SingletonRow),
      tRow.val = t ∧ Function.Injective mu ∧
      (∀ g, data.singletonFloor (mu g) ≤ v (mu g).val g.val) ∧
      (e = o.val ∨ e = k.val) ∧
      (∀ i, (¬ ∃ g, mu g = i) ↔ i = data.fixedRow ∨ i = tRow ∨ i = e) ∧
      data.fixedRow ≠ tRow ∧ data.fixedRow ≠ e ∧ tRow ≠ e := by
  classical
  obtain ⟨S, hS⟩ := data.outside_capture_old_reference hv hXd hXe hmax hnone z hz o k O hO
  obtain ⟨sigma, hSigma, hSigmaFloor, hSigmaHoles, hcard⟩ := hS.injection
  obtain ⟨tRow, N, htRow, hst, hN⟩ := data.two_suffix_old_reference hXd t ht
  obtain ⟨nuFull, hNuFull, hNuFloor, hNuHoles, _⟩ := hN.injection
  let G := {g : Good // g ∈ data.threeReleasedOld z}
  let G₀ := {g : Good // g ∈ profile.oldSingletonGoods \ {data.r, data.h}}
  have hsub : data.threeReleasedOld z ⊆ profile.oldSingletonGoods \ {data.r, data.h} := by
    intro g hg
    obtain ⟨hgOld, hgNot⟩ := Finset.mem_sdiff.mp hg
    refine Finset.mem_sdiff.mpr ⟨hgOld, ?_⟩
    intro hm
    apply hgNot
    rcases Finset.mem_insert.mp hm with hgr | hgh
    · exact Finset.mem_insert.mpr (Or.inl hgr)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hgh)))
  let goodInclusion : G → G₀ := fun g => ⟨g.val, hsub g.property⟩
  have hinclude : Function.Injective goodInclusion := by
    intro g h heq
    apply Subtype.ext
    exact congrArg (fun x : G₀ => x.val) heq
  let nu : G → profile.SingletonRow := fun g => nuFull (goodInclusion g)
  have hNu : Function.Injective nu := hNuFull.comp hinclude
  have hsCut : data.InCut data.fixedRow.val := data.s_in_cut hv hXd hXe hmax hnone
  have hso : data.fixedRow ≠ o.val := fun heq => o.property (congrArg Subtype.val heq ▸ hsCut)
  have hsk : data.fixedRow ≠ k.val := fun heq => k.property (congrArg Subtype.val heq ▸ hsCut)
  have hokVal : o.val ≠ k.val := fun heq => hok (Subtype.ext heq)
  have hcard' : Fintype.card profile.SingletonRow = Fintype.card G + 3 := by
    have hholesCard :
        ({data.fixedRow, o.val, k.val} : Finset profile.SingletonRow).card = 3 := by
      simp [hso, hsk, hokVal]
    change Fintype.card profile.SingletonRow =
      Fintype.card G +
        ({data.fixedRow, o.val, k.val} : Finset profile.SingletonRow).card at hcard
    rw [hholesCard] at hcard
    exact hcard
  have hSigmaAvoid : ∀ g : G,
      sigma g ≠ data.fixedRow ∧ sigma g ≠ o.val ∧ sigma g ≠ k.val := by
    intro g
    have hnot : sigma g ∉ ({data.fixedRow, o.val, k.val} : Finset profile.SingletonRow) := by
      intro hmem
      exact ((hSigmaHoles (sigma g)).mpr hmem) ⟨g, rfl⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
  have hNuAvoid : ∀ g : G, nu g ≠ data.fixedRow ∧ nu g ≠ tRow := by
    intro g
    have hnot : nuFull (goodInclusion g) ∉ ({data.fixedRow, tRow} : Finset profile.SingletonRow) := by
      intro hmem
      exact ((hNuHoles (nuFull (goodInclusion g))).mpr hmem) ⟨goodInclusion g, rfl⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
  obtain ⟨mu, e, hmu, hfloor, he, hholes⟩ := three_released_goods
    (fun g : G => fun i : profile.SingletonRow => data.singletonFloor i ≤ v i.val g.val)
    sigma nu hSigma hNu data.fixedRow tRow o.val k.val hst hso hsk hokVal hcard'
    hSigmaFloor (fun g => hNuFloor (goodInclusion g)) hSigmaAvoid hNuAvoid
  have hse : data.fixedRow ≠ e := by rcases he with rfl | rfl <;> assumption
  have hte : tRow ≠ e := by
    intro heq
    have hholeCard := injection_vacancy_card mu hmu ({data.fixedRow, tRow, e} : Finset profile.SingletonRow)
      (by intro i; simpa only [Finset.mem_insert, Finset.mem_singleton] using hholes i)
    have htwo : ({data.fixedRow, tRow, e} : Finset profile.SingletonRow).card = 2 := by
      rw [← heq]
      simp [hst]
    rw [htwo] at hholeCard
    omega
  exact ⟨tRow, e, mu, htRow, hmu, hfloor, he, hholes, hst, hse, hte⟩

end SharedEntryData
end EFXExcessFour

#print axioms EFXExcessFour.SharedEntryData.outside_three_hole_exchange
