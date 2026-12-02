import Gaussian.Measure.Mean

/-!
# Coordinate gradient and expected gradient

Defines the coordinate gradient `gradient'` on `Fin n → ℝ` (partial derivatives along the
coordinate lines) and the expected gradient `E_γⁿ[∇f]` under the standard Gaussian measure.
-/

namespace Gaussian
/-- The coordinate gradient of `f` at `x`: its i-th component is the derivative of
`t ↦ f (Function.update x i t)` at `t = x i`. -/
noncomputable def gradient' {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ (f ∘ (fun t => Function.update x i t)) (x i) 1

/-- The expected gradient `E_γⁿ[∇f]`: the vector whose `i`-th component is the mean of the
`i`-th coordinate partial derivative `gradient' f x i` under the standard Gaussian measure on
`ℝⁿ` (`gaussianMean`). -/
noncomputable def expectedGradient {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Fin n → ℝ :=
  fun i => _root_.gaussianMean n (fun x => gradient' f x i)
end Gaussian
