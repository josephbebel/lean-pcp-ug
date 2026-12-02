import Invariance.Mossel.Multilinear.InactiveInfluence

/-!
# Influences of coordinate-inactive parts

`coordinateInactivePart Q i` keeps the monomials of `Q` that are constant in coordinate `i`; it is
the coefficient form of averaging out coordinate `i`. This file shows that it has zero influence
at `i` and does not increase the influence of any coordinate. These are the analogues for the
full influence `influence` of the degree-`≤ d` lemmas in
`Invariance.Mossel.Multilinear.InactiveInfluence`; the relaxed averaging step uses the full
influence.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/-- Passing to the part inactive in coordinate `i` does not increase the influence of any
coordinate `j`. -/
theorem coordinateInactivePart_influence_le
    (Q : MultilinearCoefficientModel n m) (i j : Fin n) :
    (Q.coordinateInactivePart i).influence j ≤ Q.influence j := by
  unfold influence
  exact Finset.sum_le_sum fun σ _hσ => by
    have hcoeff_le :
        (Q.coordinateInactivePart i).coeffSq σ ≤ Q.coeffSq σ := by
      unfold coeffSq coordinateInactivePart
      by_cases hσi : σ i = 0
      · simp [hσi]
      · simp [hσi, sq_nonneg (Q.coeff σ)]
    by_cases hσj : σ j ≠ 0
    · simp [hσj, hcoeff_le]
    · simp [hσj]

/-- The part inactive in coordinate `i` has zero influence at `i`. -/
theorem coordinateInactivePart_influence_self
    (Q : MultilinearCoefficientModel n m) (i : Fin n) :
    (Q.coordinateInactivePart i).influence i = 0 := by
  unfold influence
  refine Finset.sum_eq_zero ?_
  intro σ _hσ
  by_cases hσi : σ i = 0
  · simp [hσi]
  · unfold coeffSq coordinateInactivePart
    simp [hσi]

end MultilinearCoefficientModel

end

end Invariance.Mossel
