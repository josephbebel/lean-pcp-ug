import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exponential moments of `|z|` for Gaussians

`exp (c * |z|)` is integrable for every one-dimensional Gaussian and every real `c`.
-/

namespace Gaussian

open _root_.MeasureTheory ProbabilityTheory

/-- `exp (c * |z|)` is integrable with respect to any one-dimensional Gaussian. -/
lemma integrable_exp_mul_abs_gaussianReal {μ : ℝ} {v : NNReal} (c : ℝ) :
    Integrable (fun z : ℝ => Real.exp (c * |z|)) (gaussianReal μ v) := by
  have hpos : Integrable (fun z : ℝ => Real.exp (c * z)) (gaussianReal μ v) := by
    simpa using (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := v) c)
  have hneg : Integrable (fun z : ℝ => Real.exp (-c * z)) (gaussianReal μ v) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-c))
  simpa using
    (ProbabilityTheory.integrable_exp_mul_abs (μ := gaussianReal μ v) (X := fun z : ℝ => z)
      (t := c) hpos hneg)

end Gaussian
