import Slice.Fourier.Projection.CommutesMarkovOp

/-!
# The Lagrange projections sum to the identity

Evaluated at the Markov operator of the Johnson walk, the Lagrange polynomials `L_s` sum to the
identity operator: `∑_s aeval(L_s) = 1` (`aeval_lagrangeProj_sum_eq_one`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Evaluated at the Johnson Markov operator, the Lagrange polynomials sum to the identity:
`∑_{s ≤ maxDeg} aeval(L_s) = 1`, for `0 < m < n`. -/
lemma aeval_lagrangeProj_sum_eq_one (hm : 0 < m) (hmn : m < n) :
    ∑ s ∈ Finset.range (maxDeg n m + 1), Polynomial.aeval (@markovOpLinear n m _) (lagrangeProj n m s) =
    (1 : (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ)) := by
  have h_poly_sum := lagrangeProj_sum_eq_one hm hmn
  have h1 : (Polynomial.aeval (@markovOpLinear n m _))
              (∑ s ∈ Finset.range (maxDeg n m + 1), lagrangeProj n m s) =
            (1 : (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ)) := by
    rw [h_poly_sum]
    simp
  convert h1.symm.symm using 1
  rw [map_sum]

end Slice.Fourier
