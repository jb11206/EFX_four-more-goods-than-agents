module

public import Mathlib

@[expose] public section

/-!
# The three released goods exchange

This file proves an abstract matching lemma used by the excess-four argument.
The proof uses Hall's theorem, with one additional dummy good whose two possible
recipients are the two initially vacant rows. All sets of agents and goods are
arbitrary finite types; there is no bound on the length of an alternating path.
-/

namespace EFXExcessFour

open Function

/-- If `sigma` avoids `o,k` and `nu` avoids `t`, a matching using only edges of
these two matchings can avoid `t` and one of `o,k` simultaneously. -/
theorem matching_exchange_two_vacancies
    {Good Agent : Type*} [Fintype Good]
    (sigma nu : Good → Agent)
    (hsigma : Injective sigma) (hnu : Injective nu)
    (t o k : Agent) (hok : o ≠ k)
    (hsigma_o : ∀ g, sigma g ≠ o)
    (hsigma_k : ∀ g, sigma g ≠ k)
    (hnu_t : ∀ g, nu g ≠ t) :
    ∃ (mu : Good → Agent) (v : Agent),
      Injective mu ∧
      (∀ g, mu g = sigma g ∨ mu g = nu g) ∧
      (v = o ∨ v = k) ∧
      (∀ g, mu g ≠ t ∧ mu g ≠ v) := by
  classical
  let candidates : Option Good → Finset Agent
    | none => {o, k}
    | some g => ({sigma g, nu g} : Finset Agent).erase t
  have hsome : Injective (some : Good → Option Good) := by
    intro a b h
    cases h
    rfl
  have hall : ∀ A : Finset (Option Good),
      A.card ≤ (A.biUnion candidates).card := by
    intro A
    let B : Finset Good := Finset.univ.filter (fun g => some g ∈ A)
    let C : Finset Agent := A.biUnion candidates
    have hB : ∀ g, g ∈ B ↔ some g ∈ A := by
      intro g
      simp [B]
    have hnu_sub : B.image nu ⊆ C := by
      intro a ha
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_biUnion.mpr
      refine ⟨some g, (hB g).mp hg, ?_⟩
      simp only [candidates, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hnu_t g, Or.inr trivial⟩
    by_cases hnone : (none : Option Good) ∈ A
    · have hA : A = insert none (B.image some) := by
        ext x
        cases x with
        | none => simp [hnone]
        | some g => simp [B]
      have hA_card : A.card = B.card + 1 := by
        rw [hA, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective B hsome]
      let D : Finset Agent := (B.image sigma).erase t
      have hD_sub : D ⊆ C := by
        intro a ha
        obtain ⟨hat, ha⟩ := Finset.mem_erase.mp ha
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
        apply Finset.mem_biUnion.mpr
        refine ⟨some g, (hB g).mp hg, ?_⟩
        simp only [candidates, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨hat, Or.inl trivial⟩
      have hpair_sub : ({o, k} : Finset Agent) ⊆ C := by
        intro a ha
        exact Finset.mem_biUnion.mpr ⟨none, hnone, ha⟩
      have hdisjoint : Disjoint D ({o, k} : Finset Agent) := by
        apply Finset.disjoint_left.mpr
        intro a ha hp
        obtain ⟨g, hg, rfl⟩ :=
          Finset.mem_image.mp (Finset.mem_erase.mp ha).2
        rcases Finset.mem_insert.mp hp with ho | hk
        · exact hsigma_o g ho
        · exact hsigma_k g (Finset.mem_singleton.mp hk)
      have hD_card : B.card ≤ D.card + 1 := by
        have himage := Finset.card_image_of_injective B hsigma
        by_cases ht : t ∈ B.image sigma
        · have herase := Finset.card_erase_add_one ht
          change B.card ≤ ((B.image sigma).erase t).card + 1
          omega
        · have herase : D.card = B.card := by
            simp [D, ht, himage]
          omega
      have hsize : D.card + 2 ≤ C.card := by
        have hsub : D ∪ ({o, k} : Finset Agent) ⊆ C :=
          Finset.union_subset hD_sub hpair_sub
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjoint] at hc
        simpa [hok] using hc
      change A.card ≤ C.card
      omega
    · have hA : A = B.image some := by
        ext x
        cases x with
        | none => simp [hnone]
        | some g => simp [B]
      have hA_card : A.card = B.card := by
        rw [hA, Finset.card_image_of_injective B hsome]
      have hc := Finset.card_le_card hnu_sub
      rw [Finset.card_image_of_injective B hnu] at hc
      change A.card ≤ C.card
      omega
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
  refine ⟨fun g => f (some g), f none, hf.comp hsome, ?_, ?_, ?_⟩
  · intro g
    have hg := hmem (some g)
    simp only [candidates, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hg
    exact hg.2
  · simpa only [candidates, Finset.mem_insert, Finset.mem_singleton]
      using hmem none
  · intro g
    have hg := hmem (some g)
    simp only [candidates, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hg
    refine ⟨hg.1, ?_⟩
    intro heq
    have h := hf heq
    cases h

/-- A finite injective matching which avoids three distinct rows has exactly
those three vacancies when there are three more rows than goods. -/
theorem exactly_three_vacancies
    {Good Agent : Type*} [Fintype Good] [Fintype Agent]
    (mu : Good → Agent) (hmu : Injective mu)
    (s t v : Agent) (hst : s ≠ t) (hsv : s ≠ v) (htv : t ≠ v)
    (hcard : Fintype.card Agent = Fintype.card Good + 3)
    (havoid : ∀ g, mu g ≠ s ∧ mu g ≠ t ∧ mu g ≠ v) :
    ∀ a, (¬ ∃ g, mu g = a) ↔ a = s ∨ a = t ∨ a = v := by
  classical
  let I : Finset Agent := Finset.univ.image mu
  let V : Finset Agent := {s, t, v}
  have hI_card : I.card = Fintype.card Good := by
    simp [I, Finset.card_image_of_injective _ hmu]
  have hV_card : V.card = 3 := by
    simp [V, hst, hsv, htv]
  have hdisjoint : Disjoint I V := by
    apply Finset.disjoint_left.mpr
    intro a ha hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    have h := havoid g
    simp [V, h.1, h.2.1, h.2.2] at hv
  have hfull : I ∪ V = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisjoint, hI_card, hV_card]
    simpa using hcard.le
  intro a
  constructor
  · intro hnot
    have ha : a ∈ I ∪ V := by rw [hfull]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp ha with hi | hv
    · obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hi
      exact (hnot ⟨g, heq⟩).elim
    · simpa [V] using hv
  · intro h hmatched
    obtain ⟨g, hg⟩ := hmatched
    rcases h with rfl | rfl | rfl
    · exact (havoid g).1 hg
    · exact (havoid g).2.1 hg
    · exact (havoid g).2.2 hg

/-- The three-released-goods lemma, expressed for an arbitrary eligibility
relation. The first matching has vacancies `s,o,k`; the second avoids `s,t`.
The resulting matching has precisely `s,t,o` or precisely `s,t,k` vacant.

The hypotheses on the second matching are weaker than requiring its exact
vacant set to be `{s,t,l}`, so this statement includes that manuscript case.
-/
theorem three_released_goods
    {Good Agent : Type*} [Fintype Good] [Fintype Agent]
    (Eligible : Good → Agent → Prop)
    (sigma nu : Good → Agent)
    (hsigma : Injective sigma) (hnu : Injective nu)
    (s t o k : Agent)
    (hst : s ≠ t) (hso : s ≠ o) (hsk : s ≠ k) (hok : o ≠ k)
    (hcard : Fintype.card Agent = Fintype.card Good + 3)
    (hsigma_valid : ∀ g, Eligible g (sigma g))
    (hnu_valid : ∀ g, Eligible g (nu g))
    (hsigma_avoid : ∀ g, sigma g ≠ s ∧ sigma g ≠ o ∧ sigma g ≠ k)
    (hnu_avoid : ∀ g, nu g ≠ s ∧ nu g ≠ t) :
    ∃ (mu : Good → Agent) (v : Agent),
      Injective mu ∧ (∀ g, Eligible g (mu g)) ∧
      (v = o ∨ v = k) ∧
      (∀ a, (¬ ∃ g, mu g = a) ↔ a = s ∨ a = t ∨ a = v) := by
  classical
  by_cases hto : t = o
  · subst t
    refine ⟨sigma, k, hsigma, hsigma_valid, Or.inr rfl, ?_⟩
    exact exactly_three_vacancies sigma hsigma s o k hso hsk hok hcard
      hsigma_avoid
  by_cases htk : t = k
  · subst t
    refine ⟨sigma, o, hsigma, hsigma_valid, Or.inl rfl, ?_⟩
    apply exactly_three_vacancies sigma hsigma s k o hsk hso hok.symm hcard
    intro g
    exact ⟨(hsigma_avoid g).1, (hsigma_avoid g).2.2, (hsigma_avoid g).2.1⟩
  obtain ⟨mu, v, hmu, hedges, hv, havoid⟩ :=
    matching_exchange_two_vacancies sigma nu hsigma hnu t o k hok
      (fun g => (hsigma_avoid g).2.1)
      (fun g => (hsigma_avoid g).2.2)
      (fun g => (hnu_avoid g).2)
  have hsv : s ≠ v := by rcases hv with rfl | rfl <;> assumption
  have htv : t ≠ v := by rcases hv with rfl | rfl <;> assumption
  have hmu_s : ∀ g, mu g ≠ s := by
    intro g
    rcases hedges g with heq | heq
    · rw [heq]
      exact (hsigma_avoid g).1
    · rw [heq]
      exact (hnu_avoid g).1
  refine ⟨mu, v, hmu, ?_, hv, ?_⟩
  · intro g
    rcases hedges g with heq | heq
    · rw [heq]
      exact hsigma_valid g
    · rw [heq]
      exact hnu_valid g
  · apply exactly_three_vacancies mu hmu s t v hst hsv htv hcard
    intro g
    exact ⟨hmu_s g, (havoid g).1, (havoid g).2⟩

end EFXExcessFour

#print axioms EFXExcessFour.three_released_goods
