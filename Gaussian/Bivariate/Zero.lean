import Gaussian.Bivariate.Defs

/-!
# The bivariate Gaussian at correlation zero

At `ρ = 0` the bivariate Gaussian is the product of two standard Gaussians.
-/

namespace Gaussian
/-- At ρ=0, the bivariate Gaussian is the product of two independent standard normals. -/
lemma bivariateGaussian_at_zero :
    bivariateGaussian 0 = (ProbabilityTheory.gaussianReal 0 1).prod
                            (ProbabilityTheory.gaussianReal 0 1) := by
  unfold bivariateGaussian
  rw [gaussianCoupling_at_zero]
  change MeasureTheory.Measure.map id _ = _
  rw [MeasureTheory.Measure.map_id]
end Gaussian
