import Slice.Fourier.Projection.LagrangeProduct

/-!
# Degree projections commute with the Markov operator

`degreeProj s` commutes with `markovOpLinear` (`degreeProj_commutes_markovOpLinear`), since both
are polynomials in the same operator.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- `degreeProj s` commutes with `markovOpLinear`: both are polynomials in `markovOpLinear`
(`markovOpLinear = aeval X`), and `L_s · X = X · L_s` in `ℝ[X]`. -/
lemma degreeProj_commutes_markovOpLinear (s : ℕ) (f : Slice n m → ℝ) :
    degreeProj s (markovOpLinear f) = markovOpLinear (degreeProj s f) := by
  unfold degreeProj
  have hX : (@markovOpLinear n m _) = Polynomial.aeval (@markovOpLinear n m _) (Polynomial.X : Polynomial ℝ) := (Polynomial.aeval_X _).symm
  calc Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) ((@markovOpLinear n m _) f)
      = Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) ((Polynomial.aeval (@markovOpLinear n m _) (Polynomial.X : Polynomial ℝ)) f) := by rw [← hX]
    _ = (Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) * Polynomial.aeval (@markovOpLinear n m _) (Polynomial.X : Polynomial ℝ)) f := rfl
    _ = (Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s * (Polynomial.X : Polynomial ℝ))) f := by rw [← map_mul]
    _ = (Polynomial.aeval (@markovOpLinear n m _) ((Polynomial.X : Polynomial ℝ) * lagrangeProj n m s)) f := by rw [mul_comm]
    _ = (Polynomial.aeval (@markovOpLinear n m _) (Polynomial.X : Polynomial ℝ) * Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s)) f := by rw [map_mul]
    _ = (Polynomial.aeval (@markovOpLinear n m _) (Polynomial.X : Polynomial ℝ)) (Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) f) := rfl
    _ = (@markovOpLinear n m _) (Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) f) := by
        congr 1
        exact hX.symm

end Slice.Fourier
