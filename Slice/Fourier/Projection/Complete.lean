import Slice.Fourier.Projection.AevalLagrangeSum

/-!
# Completeness of the degree projections

Every function on the Johnson slice is the sum of its degree projections
(`degreeProj_complete`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Completeness of the degree decomposition: for `0 < m < n`, every function on the slice is the
sum of its degree projections `degreeProj s f`, `s ≤ maxDeg n m`. -/
lemma degreeProj_complete (hm : 0 < m) (hmn : m < n) (f : Slice n m → ℝ) :
    f = fun S => ∑ s ∈ Finset.range (maxDeg n m + 1), degreeProj s f S := by
  ext S
  have h_aeval := aeval_lagrangeProj_sum_eq_one hm hmn
  -- `f = 1 f = (∑_s aeval(L_s)) f = ∑_s degreeProj s f`.
  calc f S
      = ((1 : (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ)) f) S := rfl
    _ = (∑ s ∈ Finset.range (maxDeg n m + 1), Polynomial.aeval (markovOpLinear) (lagrangeProj n m s)) f S := by
        rw [← h_aeval]
    _ = ∑ s ∈ Finset.range (maxDeg n m + 1), (Polynomial.aeval (markovOpLinear) (lagrangeProj n m s)) f S := by
        simp only [LinearMap.sum_apply, Finset.sum_apply]
    _ = ∑ s ∈ Finset.range (maxDeg n m + 1), degreeProj s f S := by
        congr 1

end Slice.Fourier
