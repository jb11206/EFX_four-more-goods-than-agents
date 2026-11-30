module

public import EFXExcessFour.SourceAssembly

/-! A physical permutation followed by replacing one old singleton. -/

@[expose] public section

namespace EFXExcessFour
namespace ThreePairProfile

variable {n : ℕ} {Good : Type*} [DecidableEq Good]
variable {X : Allocation (Fin n) Good} {p : Good}

theorem replace_permuted_singleton_inventory (profile : ThreePairProfile X p)
    (Z : Allocation profile.SingletonRow Good) (released : Finset Good)
    (hinv : profile.NonsourceInventory Z released)
    (perm : Equiv.Perm profile.SingletonRow) (receiver donor : profile.SingletonRow)
    (hperm : perm receiver = donor) (r : Good) (hDonor : Z donor = {r})
    (A : Finset Good) (hA : A ⊆ released) :
    profile.NonsourceInventory
      (Function.update (fun i => Z (perm i)) receiver A) ((released \ A) ∪ {r}) := by
  classical
  let Y : Allocation profile.SingletonRow Good :=
    Function.update (fun i => Z (perm i)) receiver A
  have hreceiver : Y receiver = A := by simp [Y]
  have hother (i : profile.SingletonRow) (hi : i ≠ receiver) : Y i = Z (perm i) := by
    simp only [Y, Function.update_of_ne hi]
  have hrDonor : r ∈ Z donor := by rw [hDonor]; simp
  have hrReleased : r ∉ released := fun hr =>
    Finset.disjoint_left.mp (hinv.released_disjoint donor) hr hrDonor
  have hrA : r ∉ A := fun hr => hrReleased (hA hr)
  have hZd : DisjointBundles (fun i => Z (perm i)) := by
    intro i j hij
    exact hinv.disjoint (fun heq => hij (perm.injective heq))
  have hYd : DisjointBundles Y := by
    apply disjoint_update (fun i => Z (perm i)) hZd receiver A
    intro i _
    exact (hinv.released_disjoint (perm i)).mono_left hA
  refine ⟨hYd, ?_, ?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro g hg hgY
    by_cases hi : i = receiver
    · subst i
      change g ∈ Y receiver at hgY
      rw [hreceiver] at hgY
      rcases Finset.mem_union.mp hg with hg | hg
      · exact (Finset.mem_sdiff.mp hg).2 hgY
      · exact hrA ((Finset.mem_singleton.mp hg) ▸ hgY)
    · change g ∈ Y i at hgY
      rw [hother i hi] at hgY
      rcases Finset.mem_union.mp hg with hg | hg
      · exact Finset.disjoint_left.mp (hinv.released_disjoint (perm i))
          (Finset.mem_sdiff.mp hg).1 hgY
      · have hgEq := Finset.mem_singleton.mp hg
        have hnotDonor : perm i ≠ donor := fun heq => hi (perm.injective (heq.trans hperm.symm))
        exact Finset.disjoint_left.mp (hinv.disjoint hnotDonor) (hgEq ▸ hgY) hrDonor
  · intro g
    rcases hinv.covers g with hg | ⟨i, hgi⟩
    · by_cases hgA : g ∈ A
      · exact Or.inr ⟨receiver, by
          change g ∈ Y receiver
          rw [hreceiver]
          exact hgA⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg, hgA⟩))
    · by_cases hi : i = donor
      · subst i
        have hgr : g = r := by simpa only [hDonor, Finset.mem_singleton] using hgi
        exact Or.inl (Finset.mem_union_right _ (Finset.mem_singleton.mpr hgr))
      · have hpre : perm.symm i ≠ receiver := by
          intro heq
          exact hi ((perm.apply_symm_apply i).symm.trans ((congrArg perm heq).trans hperm))
        exact Or.inr ⟨perm.symm i, by
          change g ∈ Y (perm.symm i)
          rw [hother _ hpre, perm.apply_symm_apply]
          exact hgi⟩

end ThreePairProfile

theorem replace_singleton_release_identity {Good : Type*} [DecidableEq Good]
    (A B : Finset Good) (h g r : Good) (hAB : Disjoint A B)
    (hh : h ∉ A) (hg : g ∉ A) :
    ((insert h (A ∪ B ∪ {g})) \ A) ∪ {r} = insert h (B ∪ {r} ∪ {g}) := by
  ext f
  have hdis : f ∈ A → f ∉ B := fun hf hfB => Finset.disjoint_left.mp hAB hf hfB
  have hfh : f = h → f ∉ A := fun heq hf => hh (heq ▸ hf)
  have hfg : f = g → f ∉ A := fun heq hf => hg (heq ▸ hf)
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  tauto

end EFXExcessFour

#print axioms EFXExcessFour.ThreePairProfile.replace_permuted_singleton_inventory
