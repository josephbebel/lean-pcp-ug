import Mathlib.Probability.Distributions.Gaussian.Real
import Gaussian.Calculus.Arithmetic
import Gaussian.Calculus.ExpDecay
import Gaussian.Measure.DensitySimp

namespace Gaussian
open ProbabilityTheory

/-!
# Pointwise bounds for growth functions times the Gaussian density

Pointwise bounds on products of the standard Gaussian density `φ = gaussianPDFReal 0 1` with
functions bounded by `C (1 + z²) exp(z²/4)`. Since `exp(z²/4) φ(z) ≤ exp(-z²/4)`, such products
are dominated by the integrable function `C (1 + z²) exp(-z²/4)`.

## Main results

* `polynomial_growth_gaussianPDF_bound`:
  `C * (1 + z²) * exp(z²/4) * φ(z) ≤ C * (1 + z²) * exp(-z²/4)`.
* `norm_mul_gaussianPDF_le`: if `|f z| ≤ C * (1 + |z|²) * exp(z²/4)`, then
  `‖f z * φ z‖ ≤ C * (1 + z²) * exp(-z²/4)`.
* `norm_z_mul_gaussianPDF_le`: under the same hypothesis,
  `‖z * f z * φ z‖ ≤ C * |z| * (1 + z²) * exp(-z²/4)`.
-/

/-- For `C ≥ 0`, `C * (1 + z²) * exp(z²/4) * gaussianPDF(z) ≤ C * (1 + z²) * exp(-z²/4)`;
the normalization constant `(√(2π))⁻¹ ≤ 1` is dropped. -/
lemma polynomial_growth_gaussianPDF_bound (C z : ℝ) (hC : 0 ≤ C) :
    C * (1 + z^2) * Real.exp (z^2 / 4) * gaussianPDFReal 0 1 z ≤
    C * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
  rw [gaussianPDFReal_standard_eq]
  calc C * (1 + z^2) * Real.exp (z^2 / 4) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z^2 / 2)))
    _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + z^2) * (Real.exp (z^2 / 4) * Real.exp (-(z^2 / 2))) := by ring
    _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + z^2) * Real.exp (-(z^2 / 4)) := by rw [exp_quarter_mul_exp_neg_half]
    _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + z^2) * Real.exp (-(1/4) * z^2) := by rw [neg_quarter_sq_eq]
    _ = C * ((Real.sqrt (2 * Real.pi))⁻¹ * ((1 + z^2) * Real.exp (-(1/4) * z^2))) := by ring
    _ ≤ C * (1 * ((1 + z^2) * Real.exp (-(1/4) * z^2))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_one
        exact one_add_sq_mul_exp_nonneg z (1/4)
    _ = C * (1 + z^2) * Real.exp (-(1/4) * z^2) := by ring

/-- Pointwise bound for `f * gaussianPDF`: if `|f z| ≤ C * (1 + |z|²) * exp(z²/4)` with `C ≥ 0`,
then `‖f z * φ z‖ ≤ C * (1 + z²) * exp(-z²/4)`. -/
lemma norm_mul_gaussianPDF_le (f : ℝ → ℝ) (C z : ℝ) (hC_nonneg : 0 ≤ C)
    (hf_bound : |f z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    ‖f z * gaussianPDFReal 0 1 z‖ ≤ C * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
  have h_pdf_nonneg : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
  calc ‖f z * gaussianPDFReal 0 1 z‖
    _ = |f z| * gaussianPDFReal 0 1 z := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h_pdf_nonneg]
    _ ≤ (C * (1 + |z|^2) * Real.exp (z^2 / 4)) * gaussianPDFReal 0 1 z :=
        mul_le_mul_of_nonneg_right hf_bound h_pdf_nonneg
    _ = (C * (1 + z^2) * Real.exp (z^2 / 4)) * gaussianPDFReal 0 1 z := by
        rw [sq_abs]
    _ ≤ C * (1 + z^2) * Real.exp (-(1/4) * z^2) :=
        polynomial_growth_gaussianPDF_bound C z hC_nonneg

/-- Pointwise bound for `z * f * gaussianPDF`: if `|f z| ≤ C * (1 + |z|²) * exp(z²/4)` with
`C ≥ 0`, then `‖z * f z * φ z‖ ≤ C * |z| * (1 + z²) * exp(-z²/4)`. -/
lemma norm_z_mul_gaussianPDF_le (f : ℝ → ℝ) (C z : ℝ) (hC_nonneg : 0 ≤ C)
    (hf_bound : |f z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    ‖z * f z * gaussianPDFReal 0 1 z‖ ≤ C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
  have h_pdf_nonneg : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
  calc ‖z * f z * gaussianPDFReal 0 1 z‖
    _ = |z| * |f z| * gaussianPDFReal 0 1 z := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h_pdf_nonneg]
    _ ≤ |z| * (C * (1 + |z|^2) * Real.exp (z^2 / 4)) * gaussianPDFReal 0 1 z := by
        gcongr
    _ = |z| * (C * (1 + z^2) * Real.exp (z^2 / 4)) * gaussianPDFReal 0 1 z := by
        rw [sq_abs]
    _ = |z| * (C * (1 + z^2) * Real.exp (z^2 / 4) * gaussianPDFReal 0 1 z) := by ring
    _ ≤ |z| * (C * (1 + z^2) * Real.exp (-(1/4) * z^2)) := by
        apply mul_le_mul_of_nonneg_left (polynomial_growth_gaussianPDF_bound C z hC_nonneg)
        exact abs_nonneg z
    _ = C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by ring
end Gaussian
