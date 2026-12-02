import Invariance.Mossel.Multilinear.LowHighDegree

/-!
# Degree support and influences of the low-degree part

The proof of Theorem 4.2 of Mossel, "Gaussian bounds for noise correlation of functions" (the
smoothed invariance theorem), replaces a polynomial by its low-degree part and bounds the
high-degree tail separately. This file proves the coefficient facts about this replacement: the
degree-`≤ d` part has no coefficients above degree `d`, the high-degree part none at or below
`d`, and the influences of the degree-`≤ d` part at any cutoff `e ≥ d` are the degree-`≤ d`
influences of the original polynomial. The vector-valued versions follow coordinatewise.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- `Q` is supported on degrees at most `d`: every coefficient of a monomial of degree greater
than `d` vanishes. -/
def supportedDegreeLE (d : ℕ) : Prop :=
  ∀ σ : MultiIndex n m, d < Q.degree σ → Q.coeff σ = 0

theorem coeffSq_lowDegreePart (d : ℕ) (σ : MultiIndex n m) :
    (Q.lowDegreePart d).coeffSq σ =
      if Q.degree σ ≤ d then Q.coeffSq σ else 0 := by
  by_cases hdeg : Q.degree σ ≤ d
  · simp [coeffSq, lowDegreePart, hdeg]
  · simp [coeffSq, lowDegreePart, hdeg]

theorem coeffSq_highDegreePart (d : ℕ) (σ : MultiIndex n m) :
    (Q.highDegreePart d).coeffSq σ =
      if d < Q.degree σ then Q.coeffSq σ else 0 := by
  by_cases hdeg : d < Q.degree σ
  · simp [coeffSq, highDegreePart, hdeg]
  · simp [coeffSq, highDegreePart, hdeg]

theorem lowDegreePart_supportedDegreeLE (d : ℕ) :
    (Q.lowDegreePart d).supportedDegreeLE d := by
  intro σ hdeg
  have hnot : ¬ Q.degree σ ≤ d := Nat.not_le_of_gt hdeg
  simp [lowDegreePart, hnot]

theorem highDegreePart_coeff_eq_zero_of_degree_le
    {d : ℕ} {σ : MultiIndex n m} (hdeg : Q.degree σ ≤ d) :
    (Q.highDegreePart d).coeff σ = 0 := by
  have hnot : ¬ d < Q.degree σ := not_lt.mpr hdeg
  simp [highDegreePart, hnot]

theorem lowDegreePart_coeff_eq_self_of_degree_le
    {d : ℕ} {σ : MultiIndex n m} (hdeg : Q.degree σ ≤ d) :
    (Q.lowDegreePart d).coeff σ = Q.coeff σ := by
  simp [lowDegreePart, hdeg]

theorem lowDegreePart_coeff_eq_zero_of_degree_lt
    {d : ℕ} {σ : MultiIndex n m} (hdeg : d < Q.degree σ) :
    (Q.lowDegreePart d).coeff σ = 0 := by
  have hnot : ¬ Q.degree σ ≤ d := Nat.not_le_of_gt hdeg
  simp [lowDegreePart, hnot]

theorem lowDegreeInfluence_lowDegreePart_eq (d : ℕ) (i : Fin n) :
    (Q.lowDegreePart d).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hterm : Q.degree σ ≤ d ∧ σ i ≠ 0
  · simp [hterm, Q.coeffSq_lowDegreePart]
  · simp [hterm]

/--
For `d ≤ e`, the degree-`≤ e` influence of the degree-`≤ d` part of `Q` equals the degree-`≤ d`
influence of `Q`.
-/
theorem lowDegreeInfluence_lowDegreePart_eq_of_le
    {d e : ℕ} (hde : d ≤ e) (i : Fin n) :
    (Q.lowDegreePart d).lowDegreeInfluence e i =
      Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hlow : Q.degree σ ≤ d
  · have he : Q.degree σ ≤ e := hlow.trans hde
    by_cases hi : σ i ≠ 0
    · simp [hlow, he, hi, Q.coeffSq_lowDegreePart]
    · simp [hlow, hi]
  · by_cases he : Q.degree σ ≤ e
    · by_cases hi : σ i ≠ 0
      · simp [hlow, he, hi, Q.coeffSq_lowDegreePart]
      · simp [hlow, hi]
    · simp [hlow, he]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- A vector coefficient model is supported on degrees at most `d` in every coordinate. -/
def supportedDegreeLE (d : ℕ) : Prop :=
  ∀ j : Fin k, (Q.coord j).supportedDegreeLE d

theorem lowDegreePart_supportedDegreeLE (d : ℕ) :
    (Q.lowDegreePart d).supportedDegreeLE d := by
  intro j
  exact (Q.coord j).lowDegreePart_supportedDegreeLE d

theorem lowDegreeInfluence_lowDegreePart_eq (d : ℕ) (i : Fin n) :
    (Q.lowDegreePart d).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence lowDegreePart
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).lowDegreeInfluence_lowDegreePart_eq d i

theorem lowDegreeInfluence_lowDegreePart_eq_of_le
    {d e : ℕ} (hde : d ≤ e) (i : Fin n) :
    (Q.lowDegreePart d).lowDegreeInfluence e i =
      Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence lowDegreePart
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).lowDegreeInfluence_lowDegreePart_eq_of_le hde i

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
