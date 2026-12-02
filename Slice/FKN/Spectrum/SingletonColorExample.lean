import Slice.FKN.Spectrum.ExpansionBound

/-!
# A tight multislice family with singleton colors

For composition `(1, 1, 2)`, take the words in which the first color is
at coordinate zero or one. This is a half-volume family with a
degree-one indicator, so it attains the spectral expansion bound.
It cannot be a dictator, since at each possible dictator coordinate
there are words of the second color on both sides of the family.
-/

open scoped BigOperators

namespace Slice.FKN.SingletonColorExample

/-- Two singleton colors and a color of multiplicity two. -/
def weights : Fin 3 → ℕ := ![1, 1, 2]

abbrev Word := Multislice 4 3 weights

theorem weights_sum : ∑ i, weights i = 4 := by decide

theorem weights_pos (i : Fin 3) : 0 < weights i := by
  fin_cases i <;> decide

theorem balanced : IsBalanced 4 3 weights (1 / 4) := by
  intro i
  fin_cases i <;> norm_num [weights]

/-- The first singleton color appears in one of the first two positions. -/
noncomputable def family : Finset Word :=
  Finset.univ.filter (fun u => u.val 0 = 0 ∨ u.val 1 = 0)

@[simp]
theorem mem_family (u : Word) : u ∈ family ↔ u.val 0 = 0 ∨ u.val 1 = 0 := by
  simp [family]

theorem family_nonempty : family.Nonempty := by
  refine ⟨⟨![0, 1, 2, 2], by decide⟩, ?_⟩
  exact (mem_family _).2 (Or.inl rfl)

theorem indicator_family (u : Word) :
    (if u ∈ family then (1 : ℝ) else 0) =
      coordIndicator 0 0 u + coordIndicator 1 0 u := by
  rw [show (if u ∈ family then (1 : ℝ) else 0) =
    if u.val 0 = 0 ∨ u.val 1 = 0 then 1 else 0 by simp]
  by_cases h₀ : u.val 0 = 0 <;> by_cases h₁ : u.val 1 = 0
  · exfalso
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun j => u.val j = 0) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [h₀, h₁]
    have h := Finset.card_le_card hsub
    rw [u.property, show ({0, 1} : Finset (Fin 4)).card = 2 by decide] at h
    exact (by decide : ¬ 2 ≤ weights 0) h
  · simp [coordIndicator, h₀, h₁]
  · simp [coordIndicator, h₀, h₁]
  · simp [coordIndicator, h₀, h₁]

theorem family_volume : vol family = 1 / 2 := by
  have h := Probability.avg_indicator_finset family
  change Probability.avg (fun u => if u ∈ family then (1 : ℝ) else 0) = vol family at h
  rw [funext indicator_family, Probability.avg_add, avg_coordIndicator weights_sum,
    avg_coordIndicator weights_sum] at h
  norm_num [weights] at h
  exact h.symm

theorem family_degreeOne : IsDegreeOne (fun u => if u ∈ family then (1 : ℝ) else 0) := by
  rw [funext indicator_family]
  exact (isPolyDegreeOne_coordIndicator 0 0).add (isPolyDegreeOne_coordIndicator 1 0)

theorem family_tight : expansion family = 2 * (1 - vol family) / (4 - 1 : ℝ) :=
  expansion_eq_spectral_bound_of_isDegreeOne_indicator (by decide) weights_sum weights_pos
    family family_nonempty family_degreeOne

theorem family_color_mass : vol family * 4 = ∑ i ∈ ({0, 1} : Finset (Fin 3)), (weights i : ℝ) := by
  rw [family_volume, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [weights]

theorem exists_agreeing_words (j : Fin 4) :
    ∃ u v : Word, u.val j = v.val j ∧ u ∈ family ∧ v ∉ family := by
  fin_cases j
  · refine ⟨⟨![1, 0, 2, 2], by decide⟩, ⟨![1, 2, 0, 2], by decide⟩, ?_⟩
    simp only [mem_family]
    decide
  · refine ⟨⟨![0, 1, 2, 2], by decide⟩, ⟨![2, 1, 0, 2], by decide⟩, ?_⟩
    simp only [mem_family]
    decide
  · refine ⟨⟨![0, 2, 1, 2], by decide⟩, ⟨![2, 2, 1, 0], by decide⟩, ?_⟩
    simp only [mem_family]
    decide
  · refine ⟨⟨![0, 2, 2, 1], by decide⟩, ⟨![2, 2, 0, 1], by decide⟩, ?_⟩
    simp only [mem_family]
    decide

theorem card_word : Fintype.card Word = 12 := by
  have h := Multislice.card weights_sum
  rw [show (∏ i, Nat.factorial (weights i)) = 2 by decide] at h
  change Fintype.card Word * 2 = 24 at h
  omega

/-- Every dictator makes at least one error on the 12 words. -/
theorem dictator_disagreement_ge (j : Fin 4) (S : Finset (Fin 3)) :
    (1 / 12 : ℝ) ≤ (((family \ dictatorSet j S) ∪ (dictatorSet j S \ family)).card : ℝ) /
      Fintype.card Word := by
  classical
  obtain ⟨u, v, hcoord, hu, hv⟩ := exists_agreeing_words j
  have hmem : u ∈ dictatorSet j S ↔ v ∈ dictatorSet j S := by
    simp only [dictatorSet, Finset.mem_filter, Finset.mem_univ, true_and, hcoord]
  have hne : ((family \ dictatorSet j S) ∪ (dictatorSet j S \ family)).Nonempty := by
    by_cases h : u ∈ dictatorSet j S
    · exact ⟨v, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hmem.1 h, hv⟩)⟩
    · exact ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hu, h⟩)⟩
  rw [card_word]
  have hcard : (1 : ℝ) ≤ ↑((family \ dictatorSet j S) ∪ (dictatorSet j S \ family)).card := by
    exact_mod_cast hne.card_pos
  exact div_le_div_of_nonneg_right hcard (by norm_num)

theorem family_ne_dictator (j : Fin 4) (S : Finset (Fin 3)) : family ≠ dictatorSet j S := by
  intro h
  have hgap := dictator_disagreement_ge j S
  rw [h, card_word] at hgap
  norm_num at hgap

/-- At fixed balance `1/4`, no stability constant works without the
repeated-color condition at small sizes. -/
theorem unrestricted_stability_fails (K : ℝ) (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧
      expansion family ≤ (1 + ε) * (2 * (1 - vol family) / (4 - 1 : ℝ)) ∧
      ∀ (j : Fin 4) (S : Finset (Fin 3)),
        K * vol family * (1 - vol family) * ε <
          (((family \ dictatorSet j S) ∪ (dictatorSet j S \ family)).card : ℝ) / Fintype.card Word := by
  let ε := 1 / (6 * K)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_, ?_⟩
  · rw [family_tight, family_volume]
    linarith
  · intro j S
    apply lt_of_lt_of_le _ (dictator_disagreement_ge j S)
    rw [family_volume]
    dsimp [ε]
    field_simp [hK.ne']
    nlinarith

end Slice.FKN.SingletonColorExample
