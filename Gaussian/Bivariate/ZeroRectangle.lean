import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Zero
import Gaussian.CDF.Basic

/-!
# Rectangle probabilities at correlation zero

At `ρ = 0`, `P[X ≤ a, Y ≤ b] = Φ(a) Φ(b)`.
-/

namespace Gaussian
/-- At `ρ = 0`, `P[X ≤ a, Y ≤ b] = Φ(a) Φ(b)`. -/
lemma bivariateGaussian_zero_rectangle (a b : ℝ) :
    (bivariateGaussian 0).real (Set.Iic a ×ˢ Set.Iic b) =
      stdNormalCDF a * stdNormalCDF b := by
  rw [bivariateGaussian_at_zero]
  -- The measure of a product set under a product measure is the product of the measures
  set μ := ProbabilityTheory.gaussianReal 0 1 with hμ_def
  have : MeasureTheory.IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  rw [MeasureTheory.Measure.real]
  rw [MeasureTheory.Measure.prod_prod (Set.Iic a) (Set.Iic b)]
  rw [ENNReal.toReal_mul]
  unfold stdNormalCDF
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  rfl
end Gaussian
