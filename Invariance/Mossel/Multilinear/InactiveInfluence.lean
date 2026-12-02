import Invariance.Mossel.CJ.TensorPrefix.ZetaTaylor

/-!
# Low-degree influences of coordinate-inactive parts

The averaging step in Proposition 1.15 of Mossel, "Gaussian bounds for noise correlation of
functions", replaces a function by its conditional expectation with coordinate `i` averaged out.
On coefficients this is `coordinateInactivePart Q i`, which keeps the monomials constant in
coordinate `i`. This file shows that it has zero degree-`≤ d` influence at `i` and does not
increase the degree-`≤ d` influence of any coordinate.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/--
Passing to the part inactive in coordinate `i` does not increase the degree-`≤ d` influence of
any coordinate `j`.
-/
theorem coordinateInactivePart_lowDegreeInfluence_le
    (Q : MultilinearCoefficientModel n m) (i j : Fin n) (d : ℕ) :
    (Q.coordinateInactivePart i).lowDegreeInfluence d j ≤
      Q.lowDegreeInfluence d j := by
  unfold lowDegreeInfluence
  refine Finset.sum_le_sum ?_
  intro σ _hσ
  by_cases hterm : Q.degree σ ≤ d ∧ σ j ≠ 0
  · have hcoeff :
        (Q.coordinateInactivePart i).coeffSq σ ≤ Q.coeffSq σ := by
      unfold coeffSq coordinateInactivePart
      by_cases hσi : σ i = 0
      · simp [hσi]
      · simp [hσi, sq_nonneg (Q.coeff σ)]
    have hterm_inactive :
        (Q.coordinateInactivePart i).degree σ ≤ d ∧ σ j ≠ 0 := hterm
    rw [ite_eq_left hterm_inactive, ite_eq_left hterm]
    exact hcoeff
  · have hterm_inactive :
        (Q.coordinateInactivePart i).degree σ ≤ d ∧ σ j ≠ 0 ↔
          Q.degree σ ≤ d ∧ σ j ≠ 0 := by
      rfl
    simp [hterm, hterm_inactive]

/--
The part inactive in coordinate `i` has zero degree-`≤ d` influence at `i`.
-/
theorem coordinateInactivePart_lowDegreeInfluence_self
    (Q : MultilinearCoefficientModel n m) (i : Fin n) (d : ℕ) :
    (Q.coordinateInactivePart i).lowDegreeInfluence d i = 0 := by
  unfold lowDegreeInfluence
  refine Finset.sum_eq_zero ?_
  intro σ _hσ
  by_cases hterm : Q.degree σ ≤ d ∧ σ i ≠ 0
  · have hσi : σ i ≠ 0 := hterm.2
    have hterm_inactive :
        (Q.coordinateInactivePart i).degree σ ≤ d ∧ σ i ≠ 0 := hterm
    rw [ite_eq_left hterm_inactive]
    unfold coeffSq coordinateInactivePart
    simp [hσi]
  · have hterm_inactive :
        (Q.coordinateInactivePart i).degree σ ≤ d ∧ σ i ≠ 0 ↔
          Q.degree σ ≤ d ∧ σ i ≠ 0 := by
      rfl
    simp [hterm, hterm_inactive]

end MultilinearCoefficientModel

end

end Invariance.Mossel
