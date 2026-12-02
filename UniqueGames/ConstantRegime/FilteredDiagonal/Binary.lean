import Boolean.FiniteGroup.Cayley
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Binary

Binary `d = 4` filtered-diagonal support calculus on three labels.

This file formalizes the concrete `q = 2`, `d = 4`, `m = 3` part of
the filtered-diagonal route:

* folded supports are exactly odd-cardinality supports;
* among nonempty folded supports on `Fin 3`, the only possibilities are singletons and `univ`;
* the singleton acceptance coefficient is `7 / 8`;
* the only other folded nonconstant coefficient is `91 / 128`;
* weighted acceptance above the `91 / 128` baseline forces singleton mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section BinaryFilteredDiagonal

/-- In the binary filtered-diagonal model on three labels, the folded sector is the odd-cardinality
support sector. -/
def triangleFoldedSupport (S : Finset (Fin 3)) : Prop :=
  S.card % 2 = 1

/-- Raw coefficient `(3/4)^|S|` in the binary `d = 4` filtered-diagonal model. -/
def triangleFilteredDiagonalRawCoeff (S : Finset (Fin 3)) : ℝ :=
  ((3 : ℝ) / 4) ^ S.card

/-- Equality-test acceptance coefficient `(1 + λ(S)) / 2`. -/
def triangleFilteredDiagonalAcceptCoeff (S : Finset (Fin 3)) : ℝ :=
  (1 + triangleFilteredDiagonalRawCoeff S) / 2

/-- Total weight on singleton supports. -/
def triangleFilteredSingletonMass (w : Finset (Fin 3) → ℝ) : ℝ :=
  Finset.sum (Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)) fun S => w S

/-- Total weight on the full folded support `univ`. -/
def triangleFilteredTripleMass (w : Finset (Fin 3) → ℝ) : ℝ :=
  w Finset.univ

/-- Weighted filtered-diagonal acceptance over support weights. -/
def triangleFilteredWeightedAcceptance (w : Finset (Fin 3) → ℝ) : ℝ :=
  ∑ S : Finset (Fin 3), w S * triangleFilteredDiagonalAcceptCoeff S

theorem triangleFoldedSupport_iff_card_eq_one_or_three
    (S : Finset (Fin 3)) :
    triangleFoldedSupport S ↔ S.card = 1 ∨ S.card = 3 := by
  have hcardle : S.card ≤ 3 := by
    simpa using S.card_le_univ
  constructor
  · intro hfold
    have hodd : S.card % 2 = 1 := hfold
    omega
  · intro hcard
    rcases hcard with h1 | h3
    · simp [triangleFoldedSupport, h1]
    · simp [triangleFoldedSupport, h3]

theorem triangleFoldedSupport_nonempty_iff_singleton_or_univ
    (S : Finset (Fin 3)) :
    triangleFoldedSupport S ∧ S.Nonempty
      ↔ (∃ i : Fin 3, S = {i}) ∨ S = Finset.univ := by
  constructor
  · rintro ⟨hfold, hne⟩
    have hcard := (triangleFoldedSupport_iff_card_eq_one_or_three S).mp hfold
    rcases hcard with h1 | h3
    · left
      exact Finset.card_eq_one.mp h1
    · right
      have hcard' : S.card = Fintype.card (Fin 3) := by
        simpa using h3
      exact S.card_eq_iff_eq_univ.mp hcard'
  · intro h
    rcases h with hs | hs
    · rcases hs with ⟨i, rfl⟩
      constructor
      · simp [triangleFoldedSupport]
      · simp
    · subst hs
      constructor
      · simp [triangleFoldedSupport]
      · simp

theorem triangleFilteredDiagonalRawCoeff_singleton
    (i : Fin 3) :
    triangleFilteredDiagonalRawCoeff ({i} : Finset (Fin 3)) = (3 : ℝ) / 4 := by
  simp [triangleFilteredDiagonalRawCoeff]

theorem triangleFilteredDiagonalRawCoeff_univ :
    triangleFilteredDiagonalRawCoeff (Finset.univ : Finset (Fin 3)) = (27 : ℝ) / 64 := by
  simp [triangleFilteredDiagonalRawCoeff]
  ring

theorem triangleFilteredDiagonalAcceptCoeff_singleton
    (i : Fin 3) :
    triangleFilteredDiagonalAcceptCoeff ({i} : Finset (Fin 3)) = (7 : ℝ) / 8 := by
  simp [triangleFilteredDiagonalAcceptCoeff, triangleFilteredDiagonalRawCoeff_singleton]
  ring

theorem triangleFilteredDiagonalAcceptCoeff_univ :
    triangleFilteredDiagonalAcceptCoeff (Finset.univ : Finset (Fin 3)) = (91 : ℝ) / 128 := by
  simp [triangleFilteredDiagonalAcceptCoeff, triangleFilteredDiagonalRawCoeff_univ]
  ring

theorem triangleFilteredDiagonalAcceptCoeff_eq_bad_of_folded_nonempty_nonsingleton
    {S : Finset (Fin 3)}
    (hfold : triangleFoldedSupport S)
    (hne : S.Nonempty)
    (hcard : S.card ≠ 1) :
    triangleFilteredDiagonalAcceptCoeff S = (91 : ℝ) / 128 := by
  rcases (triangleFoldedSupport_nonempty_iff_singleton_or_univ S).mp ⟨hfold, hne⟩ with hs | hs
  · rcases hs with ⟨i, hi⟩
    exfalso
    apply hcard
    simp [hi]
  · subst hs
    exact triangleFilteredDiagonalAcceptCoeff_univ

theorem triangleFilteredSingletonMass_eq_sum_singletons
    (w : Finset (Fin 3) → ℝ) :
    triangleFilteredSingletonMass w = ∑ i : Fin 3, w ({i} : Finset (Fin 3)) := by
  unfold triangleFilteredSingletonMass
  classical
  have hfilter :
      Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 1)
        =
      ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) := by
    native_decide
  rw [hfilter]
  rw [Fin.sum_univ_three]
  rw [Finset.sum_insert]
  · rw [Finset.sum_insert]
    · rw [Finset.sum_singleton]
      ring
    · decide
  · decide

theorem triangleFilteredWeightedAcceptance_eq_goodSingleton_add_badTriple
    (w : Finset (Fin 3) → ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty) :
    triangleFilteredWeightedAcceptance w
      =
    (7 : ℝ) / 8 * triangleFilteredSingletonMass w
      + (91 : ℝ) / 128 * triangleFilteredTripleMass w := by
  classical
  unfold triangleFilteredWeightedAcceptance triangleFilteredTripleMass
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin 3))))
      (p := fun S : Finset (Fin 3) => S.card = 1)
      (f := fun S : Finset (Fin 3) => w S * triangleFilteredDiagonalAcceptCoeff S)
  rw [← hsplit]
  congr 1
  · unfold triangleFilteredSingletonMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hcard : S.card = 1 := by
      simpa using (Finset.mem_filter.mp hS).2
    rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
    rw [hi, triangleFilteredDiagonalAcceptCoeff_singleton]
    ring
  · have hsingle :
      ∑ S ∈ Finset.univ.filter fun S : Finset (Fin 3) => ¬S.card = 1,
          w S * triangleFilteredDiagonalAcceptCoeff S
        =
      w Finset.univ * triangleFilteredDiagonalAcceptCoeff (Finset.univ : Finset (Fin 3)) := by
      have hfilter :
          Finset.univ.filter (fun S : Finset (Fin 3) => ¬S.card = 1)
            =
          ({(∅ : Finset (Fin 3)), {0, 1}, {0, 2}, {1, 2}, (Finset.univ : Finset (Fin 3))} :
            Finset (Finset (Fin 3))) := by
        native_decide
      rw [hfilter]
      have h0 : w (∅ : Finset (Fin 3)) = 0 := by
        by_cases hw : w (∅ : Finset (Fin 3)) = 0
        · exact hw
        · have hs := hsupp ∅ hw
          exact False.elim (Finset.not_nonempty_empty hs.2)
      have h01 : w ({0, 1} : Finset (Fin 3)) = 0 := by
        by_cases hw : w ({0, 1} : Finset (Fin 3)) = 0
        · exact hw
        · have hs := hsupp ({0, 1} : Finset (Fin 3)) hw
          have hnot : ¬ triangleFoldedSupport ({0, 1} : Finset (Fin 3)) := by
            simp [triangleFoldedSupport]
          exact False.elim (hnot hs.1)
      have h02 : w ({0, 2} : Finset (Fin 3)) = 0 := by
        by_cases hw : w ({0, 2} : Finset (Fin 3)) = 0
        · exact hw
        · have hs := hsupp ({0, 2} : Finset (Fin 3)) hw
          have hnot : ¬ triangleFoldedSupport ({0, 2} : Finset (Fin 3)) := by
            simp [triangleFoldedSupport]
          exact False.elim (hnot hs.1)
      have h12 : w ({1, 2} : Finset (Fin 3)) = 0 := by
        by_cases hw : w ({1, 2} : Finset (Fin 3)) = 0
        · exact hw
        · have hs := hsupp ({1, 2} : Finset (Fin 3)) hw
          have hnot : ¬ triangleFoldedSupport ({1, 2} : Finset (Fin 3)) := by
            simp [triangleFoldedSupport]
          exact False.elim (hnot hs.1)
      simp [h0, h01, h02, h12]
    rw [hsingle, triangleFilteredDiagonalAcceptCoeff_univ]
    ring

theorem triangleFilteredSingletonMass_add_triangleFilteredTripleMass_eq_one
    (w : Finset (Fin 3) → ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1) :
    triangleFilteredSingletonMass w + triangleFilteredTripleMass w = 1 := by
  classical
  unfold triangleFilteredSingletonMass triangleFilteredTripleMass
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin 3))))
      (p := fun S : Finset (Fin 3) => S.card = 1)
      (f := fun S : Finset (Fin 3) => w S)
  rw [← hsum, ← hsplit]
  congr 1
  have hsingle :
      ∑ S ∈ Finset.univ.filter fun S : Finset (Fin 3) => ¬S.card = 1, w S = w Finset.univ := by
    have hfilter :
        Finset.univ.filter (fun S : Finset (Fin 3) => ¬S.card = 1)
          =
        ({(∅ : Finset (Fin 3)), {0, 1}, {0, 2}, {1, 2}, (Finset.univ : Finset (Fin 3))} :
          Finset (Finset (Fin 3))) := by
      native_decide
    rw [hfilter]
    have h0 : w (∅ : Finset (Fin 3)) = 0 := by
      by_cases hw : w (∅ : Finset (Fin 3)) = 0
      · exact hw
      · have hs := hsupp ∅ hw
        exact False.elim (Finset.not_nonempty_empty hs.2)
    have h01 : w ({0, 1} : Finset (Fin 3)) = 0 := by
      by_cases hw : w ({0, 1} : Finset (Fin 3)) = 0
      · exact hw
      · have hs := hsupp ({0, 1} : Finset (Fin 3)) hw
        have hnot : ¬ triangleFoldedSupport ({0, 1} : Finset (Fin 3)) := by
          simp [triangleFoldedSupport]
        exact False.elim (hnot hs.1)
    have h02 : w ({0, 2} : Finset (Fin 3)) = 0 := by
      by_cases hw : w ({0, 2} : Finset (Fin 3)) = 0
      · exact hw
      · have hs := hsupp ({0, 2} : Finset (Fin 3)) hw
        have hnot : ¬ triangleFoldedSupport ({0, 2} : Finset (Fin 3)) := by
          simp [triangleFoldedSupport]
        exact False.elim (hnot hs.1)
    have h12 : w ({1, 2} : Finset (Fin 3)) = 0 := by
      by_cases hw : w ({1, 2} : Finset (Fin 3)) = 0
      · exact hw
      · have hs := hsupp ({1, 2} : Finset (Fin 3)) hw
        have hnot : ¬ triangleFoldedSupport ({1, 2} : Finset (Fin 3)) := by
          simp [triangleFoldedSupport]
        exact False.elim (hnot hs.1)
    simp [h0, h01, h02, h12]
  rw [hsingle]

theorem triangleFilteredWeightedAcceptance_eq_bad_add_gap_singletonMass
    (w : Finset (Fin 3) → ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1) :
    triangleFilteredWeightedAcceptance w
      =
    (91 : ℝ) / 128 + (21 : ℝ) / 128 * triangleFilteredSingletonMass w := by
  have hacc :=
    triangleFilteredWeightedAcceptance_eq_goodSingleton_add_badTriple
      (w := w) hsupp
  have hmass :=
    triangleFilteredSingletonMass_add_triangleFilteredTripleMass_eq_one
      (w := w) hsupp hsum
  have htriple : triangleFilteredTripleMass w = 1 - triangleFilteredSingletonMass w := by
    linarith
  rw [hacc, htriple]
  ring

theorem le_triangleFilteredSingletonMass_of_weightedAcceptance_above_baseline
    (w : Finset (Fin 3) → ℝ)
    (ε : ℝ)
    (hsupp :
      ∀ S : Finset (Fin 3), w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hacc :
      (91 : ℝ) / 128 + ε ≤ triangleFilteredWeightedAcceptance w) :
    (128 : ℝ) / 21 * ε ≤ triangleFilteredSingletonMass w := by
  have hEq :=
    triangleFilteredWeightedAcceptance_eq_bad_add_gap_singletonMass
      (w := w) hsupp hsum
  linarith [hacc, hEq]

theorem exists_singleton_of_triangleFilteredSingletonMass_pos
    (w : Finset (Fin 3) → ℝ)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hmass : 0 < triangleFilteredSingletonMass w) :
    ∃ i : Fin 3, 0 < w ({i} : Finset (Fin 3)) := by
  rw [triangleFilteredSingletonMass_eq_sum_singletons] at hmass
  by_contra hnot
  have hzero : ∀ i : Fin 3, w ({i} : Finset (Fin 3)) = 0 := by
    intro i
    have hnoti : ¬ 0 < w ({i} : Finset (Fin 3)) := by
      intro hi
      exact hnot ⟨i, hi⟩
    have hle : w ({i} : Finset (Fin 3)) ≤ 0 := le_of_not_gt hnoti
    linarith [hw_nonneg ({i} : Finset (Fin 3))]
  simp [hzero] at hmass

theorem exists_triangleFilteredSingletonMass_ge_third
    (w : Finset (Fin 3) → ℝ)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S) :
    ∃ i : Fin 3, triangleFilteredSingletonMass w / 3 ≤ w ({i} : Finset (Fin 3)) := by
  have hsum :
      triangleFilteredSingletonMass w
        =
      w ({0} : Finset (Fin 3))
        + w ({1} : Finset (Fin 3))
        + w ({2} : Finset (Fin 3)) := by
    rw [triangleFilteredSingletonMass_eq_sum_singletons]
    rw [Fin.sum_univ_three]
  by_cases h0 : triangleFilteredSingletonMass w / 3 ≤ w ({0} : Finset (Fin 3))
  · exact ⟨0, h0⟩
  by_cases h1 : triangleFilteredSingletonMass w / 3 ≤ w ({1} : Finset (Fin 3))
  · exact ⟨1, h1⟩
  refine ⟨2, ?_⟩
  have hw0 := hw_nonneg ({0} : Finset (Fin 3))
  have hw1 := hw_nonneg ({1} : Finset (Fin 3))
  have hw2 := hw_nonneg ({2} : Finset (Fin 3))
  have h0' : w ({0} : Finset (Fin 3)) < triangleFilteredSingletonMass w / 3 := by
    linarith
  have h1' : w ({1} : Finset (Fin 3)) < triangleFilteredSingletonMass w / 3 := by
    linarith
  rw [hsum]
  linarith

theorem exists_singleton_of_triangleFilteredWeightedAcceptance_above_baseline
    (w : Finset (Fin 3) → ℝ)
    (ε : ℝ)
    (hw_nonneg : ∀ S : Finset (Fin 3), 0 ≤ w S)
    (hsupp :
      ∀ S : Finset (Fin 3), w S ≠ 0 → triangleFoldedSupport S ∧ S.Nonempty)
    (hsum : ∑ S : Finset (Fin 3), w S = 1)
    (hacc :
      (91 : ℝ) / 128 + ε ≤ triangleFilteredWeightedAcceptance w) :
    ∃ i : Fin 3, (128 : ℝ) / 63 * ε ≤ w ({i} : Finset (Fin 3)) := by
  have hmass :
      (128 : ℝ) / 21 * ε ≤ triangleFilteredSingletonMass w := by
    exact le_triangleFilteredSingletonMass_of_weightedAcceptance_above_baseline
      (w := w) (ε := ε) hsupp hsum hacc
  obtain ⟨i, hi⟩ := exists_triangleFilteredSingletonMass_ge_third (w := w) hw_nonneg
  refine ⟨i, ?_⟩
  have hdiv :
      (128 : ℝ) / 63 * ε = ((128 : ℝ) / 21 * ε) / 3 := by
    ring
  rw [hdiv]
  exact (div_le_div_of_nonneg_right hmass (show (0 : ℝ) ≤ 3 by norm_num)).trans hi

end BinaryFilteredDiagonal

end

end UniqueGames.ConstantRegime
