import Gaussian.Bivariate.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-function Gaussian correlation

`gaussianCorrelation' n ρ f g = E[f(X) g(Y)]` for `ρ`-correlated standard Gaussians `(X, Y)`.
-/

namespace Gaussian

/-- The two-function Gaussian correlation `E[f(X) g(Y)]` for `ρ`-correlated standard Gaussian
vectors `(X, Y)` in `ℝⁿ` (coordinate pairs independent, each drawn from `bivariateGaussian ρ`). -/
noncomputable def gaussianCorrelation' (n : ℕ) (ρ : ℝ) (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn

end Gaussian
