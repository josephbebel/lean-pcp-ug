import Probability.Average.Basic
import Probability.Average.L2Triangle

/-!
# Normalized Cauchy--Schwarz for nonnegative square-root masses
-/

noncomputable section

namespace Probability

/-- Normalized Cauchy--Schwarz for square roots of two nonnegative finite
masses. -/
theorem avg_sqrt_mul_sqrt_le_sqrt_avgs
    {X : Type*} [Fintype X] [Nonempty X]
    (firstMass secondMass : X → ℝ)
    (hfirst : ∀ x, 0 ≤ firstMass x) (hsecond : ∀ x, 0 ≤ secondMass x) :
    Probability.avg (fun x => √(firstMass x) * √(secondMass x)) ≤
      √(Probability.avg firstMass) * √(Probability.avg secondMass) := by
  have hsq := avg_mul_sq_le_avg_sq_mul_avg_sq
    (fun x => √(firstMass x)) (fun x => √(secondMass x))
  simp_rw [fun x => Real.sq_sqrt (hfirst x), fun x => Real.sq_sqrt (hsecond x)] at hsq
  rw [← Real.sqrt_mul (avg_nonneg hfirst)]
  exact Real.le_sqrt_of_sq_le hsq

end Probability
