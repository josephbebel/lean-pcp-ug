import Gaussian.Measure.Mean

/-!
# Gaussian expectation

`expectedValue f` is the expectation of `f : ℝⁿ → ℝ` under the standard Gaussian `γⁿ`.
-/

namespace Gaussian

/-- The Gaussian expectation `E_γⁿ[f]` of `f : ℝⁿ → ℝ`; by definition it is `gaussianMean n f`. -/
noncomputable def expectedValue {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  gaussianMean n f

end Gaussian
