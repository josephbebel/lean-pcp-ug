import Gaussian.BakryLedoux.Helpers
import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
import Gaussian.Borell.BivariateIBP.Differentiability
import Gaussian.OU.Gradient
import Gaussian.Measure.StdNormal
import ForMathlib.Data.Real.CastOneCompat

/-!
# Differentiation rules for `gradient'`

The derivative of the standard normal CDF, and the chain and product rules for the coordinate
gradient `gradient'`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- The derivative of `stdNormalCDF` is `stdNormalPDF`. -/
lemma stdNormalCDF_deriv' (x : ℝ) : deriv stdNormalCDF x = stdNormalPDF x := by
  rw [← gaussianPDF01_eq_stdNormalPDF]
  exact (stdNormalCDF_hasDerivAt x).deriv

/-- `stdNormalCDF` has derivative `stdNormalPDF x` at every `x`. -/
lemma stdNormalCDF_hasDerivAt' (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  convert stdNormalCDF_hasDerivAt x using 1
  exact (gaussianPDF01_eq_stdNormalPDF x).symm

/-- **Chain rule for gradients.**
If f : ℝ → ℝ is differentiable at g(x) and g : (Fin n → ℝ) → ℝ is differentiable at x, then:
  gradient' (f ∘ g) x j = (deriv f (g x)) * gradient' g x j -/
lemma gradient_comp {n : ℕ} (f : ℝ → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n)
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    gradient' (f ∘ g) x j = (deriv f (g x)) * gradient' g x j := by
  rw [gradient_eq_fderiv j (hf.comp x hg), gradient_eq_fderiv j hg]
  rw [fderiv_comp x hf hg]
  simp only [ContinuousLinearMap.comp_apply]
  -- fderiv ℝ f (g x) is a continuous linear map ℝ → ℝ, which acts as scalar multiplication
  rw [fderiv_eq_deriv_mul (𝕜 := ℝ)]

/-- **Gradient of a product with a constant.**
If g is differentiable at x and c is a constant:
  gradient' (fun x' => g x' * c) x = c • gradient' g x -/
lemma gradient_mul_const' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (c : ℝ) (x : Fin n → ℝ)
    (hg : DifferentiableAt ℝ g x) :
    gradient' (fun x' => g x' * c) x = c • gradient' g x := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [gradient_eq_fderiv j (hg.mul_const c), gradient_eq_fderiv j hg]
  rw [fderiv_mul_const hg]
  simp only [smul_apply, smul_eq_mul]

/-- **Product rule for gradient.**
If A and B are differentiable at x:
  gradient' (fun x' => A x' * B x') x j = gradient' A x j * B x + A x * gradient' B x j -/
lemma gradient_mul {n : ℕ} (A B : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    gradient' (fun x' => A x' * B x') x j = gradient' A x j * B x + A x * gradient' B x j := by
  have heq : (fun x' => A x' * B x') = (A * B) := rfl
  rw [heq, gradient_eq_fderiv j (hA.mul hB)]
  rw [fderiv_mul hA hB]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← gradient_eq_fderiv j hA, ← gradient_eq_fderiv j hB]
  ring

end Gaussian
