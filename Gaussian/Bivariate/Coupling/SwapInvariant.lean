import Gaussian.Bivariate.Coupling.CharFun
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Swap invariance of the Gaussian coupling

For `ρ² ≤ 1`, swapping the coordinates of the Gaussian coupling does not change its law.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- Swap invariance of the Gaussian coupling: for `ρ² ≤ 1` and `(z₁, z₂)` i.i.d. `N(0,1)`, the
laws of `(z₁, ρz₁ + √(1-ρ²)z₂)` and `(ρz₁ + √(1-ρ²)z₂, z₁)` are equal.

Both have characteristic function `exp(-(L₁² + 2ρL₁L₂ + L₂²)/2)`
(`charFunDual_gaussianCoupling`, `charFunDual_swap_gaussianCoupling`), and a probability measure
is determined by its characteristic function (`Measure.ext_of_charFunDual`). -/
lemma gaussianCoupling_swap_invariant (ρ : ℝ) (hρ : ρ^2 ≤ 1) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    (μ.prod μ).map (Prod.swap ∘ gaussianCoupling ρ) = (μ.prod μ).map (gaussianCoupling ρ) := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_swap_gaussianCoupling ρ hρ L, charFunDual_gaussianCoupling ρ hρ L]
end Gaussian
