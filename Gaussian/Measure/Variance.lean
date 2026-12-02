import Gaussian.Measure.Mean

/-!
# Gaussian variance

`gaussianVariance' n f = E[(f - E f)²]` under the standard Gaussian `γⁿ`.
-/

namespace Gaussian
/-- The Gaussian variance `Var_γⁿ[f] = E[(f - E[f])²]` of `f : ℝⁿ → ℝ` under the standard
Gaussian measure `γⁿ`. For square-integrable `f` it equals `E[f²] - E[f]²`. -/
noncomputable def gaussianVariance' (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  _root_.gaussianMean n (fun x => (f x - _root_.gaussianMean n f)^2)
end Gaussian
