import Gaussian.Measure.DensitySimp
import Gaussian.Integrability.QuarterExp
import Gaussian.Measure.DensityDeriv
import Gaussian.Calculus.ExpDecay
import Gaussian.OU.PolynomialGrowth.Bounds
import Gaussian.Calculus.Arithmetic

namespace Gaussian
open _root_.MeasureTheory ProbabilityTheory
/-!
# Integrability of growth-bounded functions against the Gaussian density

Integrability on `ℝ` of products of functions of controlled growth with the standard Gaussian
density `φ` and its derivative. They are the integrability inputs to Gaussian integration by
parts.

## Main results

* `integrable_deriv_mul_gaussianPDF_of_polynomial_growth`: integrability of `deriv g · φ`
* `integrable_z_mul_f_mul_gaussianPDF_of_polynomial_growth`: integrability of `z · f · φ`
* `integrable_f_mul_deriv_gaussianPDF_of_polynomial_growth`: integrability of `f · φ'`
* `integrable_f_mul_gaussianPDF_of_polynomial_growth`: integrability of `f · φ`
* `integrable_product_deriv_gaussianPDF`: integrability of `(g φ)' = g' φ + g φ'`

The growth hypotheses have the form `|f z| ≤ C * (1 + |z|²) * exp(z²/4)` (or the same bound for
`|f z| + |deriv f z|`); the factor `exp(z²/4)` is absorbed by `φ(z) ∝ exp(-z²/2)`.
-/

/-! ## Integrability for `deriv g · φ` -/

/-- Integrability of `deriv g · gaussianPDF` when `g` has polynomial growth.
Given the bound `|g z| + |deriv g z| ≤ C * (1 + |z|²) * exp(z²/4)`, the product
`deriv g · φ` is integrable. -/
lemma integrable_deriv_mul_gaussianPDF_of_polynomial_growth (g : ℝ → ℝ)
    (hg_growth : ∃ C : ℝ, ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => deriv g z * gaussianPDFReal 0 1 z) := by
  obtain ⟨C, hC⟩ := hg_growth
  have hC_nonneg : 0 ≤ C := C_nonneg_of_polynomial_growth_bound g (deriv g) hC
  have h_bound_integrable := integrable_const_mul_one_add_sq_mul_exp_neg_quarter_sq C
  have h_meas := aestronglyMeasurable_deriv_mul_gaussianPDF g
  have h_pointwise : ∀ z, ‖deriv g z * gaussianPDFReal 0 1 z‖ ≤
      C * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
    intro z
    have hf_bound : |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) :=
      calc |deriv g z|
        _ ≤ |g z| + |deriv g z| := abs_le_abs_add_abs_right _ _
        _ ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := hC z
    exact norm_mul_gaussianPDF_le (deriv g) C z hC_nonneg hf_bound
  exact Integrable.mono' h_bound_integrable h_meas (ae_of_all _ h_pointwise)

/-! ## Integrability for `z · f · φ` -/

/-- Integrability of `z · f · gaussianPDF` when `f` has polynomial growth.
Given the bound `|f z| ≤ C * (1 + |z|²) * exp(z²/4)`, the product
`z · f · φ` is integrable. -/
lemma integrable_z_mul_f_mul_gaussianPDF_of_polynomial_growth (f : ℝ → ℝ) (hf : Continuous f)
    (hf_growth : ∃ C : ℝ, ∀ z, |f z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => z * f z * gaussianPDFReal 0 1 z) := by
  obtain ⟨C, hC⟩ := hf_growth
  have hC_nonneg : 0 ≤ C := C_nonneg_of_single_growth_bound f hC
  have h_bound_with_z := integrable_const_mul_abs_z_mul_one_add_sq_mul_exp_neg_quarter_sq C
  have h_meas := aestronglyMeasurable_z_mul_f_mul_gaussianPDF f hf
  have h_pointwise : ∀ z, ‖z * f z * gaussianPDFReal 0 1 z‖ ≤
      C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
    intro z
    exact norm_z_mul_gaussianPDF_le f C z hC_nonneg (hC z)
  exact Integrable.mono' h_bound_with_z h_meas (ae_of_all _ h_pointwise)

/-- Variant with the combined growth bound for both `g` and `deriv g`. -/
lemma integrable_z_mul_g_mul_gaussianPDF_of_polynomial_growth' (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => z * g z * gaussianPDFReal 0 1 z) := by
  obtain ⟨C, hC⟩ := hg_growth
  have hg_single : ∃ C : ℝ, ∀ z, |g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := by
    use C
    intro z
    calc |g z|
      _ ≤ |g z| + |deriv g z| := abs_le_abs_add_abs_left _ _
      _ ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := hC z
  exact integrable_z_mul_f_mul_gaussianPDF_of_polynomial_growth g hg.continuous hg_single

/-! ## Integrability for `f · φ` -/

/-- Integrability of `f · gaussianPDF` when `f` has polynomial growth.
Given the bound `|f z| ≤ C * (1 + |z|²) * exp(z²/4)`, the product `f · φ` is integrable. -/
lemma integrable_f_mul_gaussianPDF_of_polynomial_growth (f : ℝ → ℝ) (hf : Continuous f)
    (hf_growth : ∃ C : ℝ, ∀ z, |f z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => f z * gaussianPDFReal 0 1 z) := by
  obtain ⟨C, hC⟩ := hf_growth
  have hC_nonneg : 0 ≤ C := C_nonneg_of_single_growth_bound f hC
  have h_bound_integrable := integrable_const_mul_one_add_sq_mul_exp_neg_quarter_sq C
  have h_meas := aestronglyMeasurable_mul_gaussianPDF f hf
  have h_pointwise : ∀ z, ‖f z * gaussianPDFReal 0 1 z‖ ≤
      C * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
    intro z
    exact norm_mul_gaussianPDF_le f C z hC_nonneg (hC z)
  exact Integrable.mono' h_bound_integrable h_meas (ae_of_all _ h_pointwise)

/-- Variant with the combined growth bound for both `g` and `deriv g`. -/
lemma integrable_g_mul_gaussianPDF_of_polynomial_growth' (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => g z * gaussianPDFReal 0 1 z) := by
  obtain ⟨C, hC⟩ := hg_growth
  have hg_single : ∃ C : ℝ, ∀ z, |g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := by
    use C
    intro z
    calc |g z|
      _ ≤ |g z| + |deriv g z| := abs_le_abs_add_abs_left _ _
      _ ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := hC z
  exact integrable_f_mul_gaussianPDF_of_polynomial_growth g hg.continuous hg_single

/-! ## Integrability for `f · deriv φ` -/

/-- AEStronglyMeasurable for `f · deriv gaussianPDF` when `f` is continuous.
Uses that `deriv φ z = -z * φ z`. -/
lemma aestronglyMeasurable_f_mul_deriv_gaussianPDF (f : ℝ → ℝ) (hf : Continuous f) :
    AEStronglyMeasurable (fun z => f z * deriv (gaussianPDFReal 0 1) z) volume := by
  have h_deriv_eq : deriv (gaussianPDFReal 0 1) = fun z => -z * gaussianPDFReal 0 1 z := by
    funext z; exact deriv_gaussianPDFReal_standard z
  rw [h_deriv_eq]
  apply AEStronglyMeasurable.mul
  · exact hf.aestronglyMeasurable
  · apply AEStronglyMeasurable.mul
    · apply AEStronglyMeasurable.neg
      exact aestronglyMeasurable_id
    · exact (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable

/-- Integrability of `f · deriv gaussianPDF` when `f` has polynomial growth.
Given the bound `|f z| ≤ C * (1 + |z|²) * exp(z²/4)`, the product `f · φ'` is integrable.
Uses that `φ'(z) = -z · φ(z)`. -/
lemma integrable_f_mul_deriv_gaussianPDF_of_polynomial_growth (f : ℝ → ℝ) (hf : Continuous f)
    (hf_growth : ∃ C : ℝ, ∀ z, |f z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => f z * deriv (gaussianPDFReal 0 1) z) := by
  obtain ⟨C, hC⟩ := hf_growth
  have hC_nonneg : 0 ≤ C := C_nonneg_of_single_growth_bound f hC
  -- Dominating function `C |z| (1 + z²) exp(-z²/4)`
  have h_bound_with_z := integrable_const_mul_abs_z_mul_one_add_sq_mul_exp_neg_quarter_sq C
  have h_meas := aestronglyMeasurable_f_mul_deriv_gaussianPDF f hf
  have h_pointwise : ∀ z, ‖f z * deriv (gaussianPDFReal 0 1) z‖ ≤
      C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
    intro z
    rw [deriv_gaussianPDFReal_standard z]
    have h_pdf_nonneg : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
    calc ‖f z * (-z * gaussianPDFReal 0 1 z)‖
      _ = |f z * (-z * gaussianPDFReal 0 1 z)| := Real.norm_eq_abs _
      _ = |f z| * |-z * gaussianPDFReal 0 1 z| := abs_mul _ _
      _ = |f z| * (|-z| * |gaussianPDFReal 0 1 z|) := by rw [abs_mul]
      _ = |f z| * (|z| * gaussianPDFReal 0 1 z) := by
          simp only [abs_neg, abs_of_nonneg h_pdf_nonneg]
      _ ≤ (C * (1 + |z|^2) * Real.exp (z^2 / 4)) * (|z| * gaussianPDFReal 0 1 z) := by
          apply mul_le_mul_of_nonneg_right (hC z)
          exact mul_nonneg (abs_nonneg _) h_pdf_nonneg
      _ = C * (1 + z^2) * Real.exp (z^2 / 4) * |z| * gaussianPDFReal 0 1 z := by
          rw [sq_abs]; ring
      _ = C * (1 + z^2) * Real.exp (z^2 / 4) * |z| *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z^2 / 2))) := by
          rw [gaussianPDFReal_standard_eq]
      _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * |z| * (1 + z^2) *
          (Real.exp (z^2 / 4) * Real.exp (-(z^2 / 2))) := by ring
      _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * |z| * (1 + z^2) * Real.exp (-(z^2 / 4)) := by
          rw [exp_quarter_mul_exp_neg_half]
      _ ≤ C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
          have h_pos_factors : 0 ≤ |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) :=
            abs_mul_one_add_sq_mul_exp_nonneg z (1/4)
          calc C * (Real.sqrt (2 * Real.pi))⁻¹ * |z| * (1 + z^2) * Real.exp (-(z^2 / 4))
            _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by
                ring_nf
            _ = C * ((Real.sqrt (2 * Real.pi))⁻¹ * (|z| * (1 + z^2) * Real.exp (-(1/4) * z^2))) := by
                ring
            _ ≤ C * (1 * (|z| * (1 + z^2) * Real.exp (-(1/4) * z^2))) := by
                apply mul_le_mul_of_nonneg_left _ hC_nonneg
                apply mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_one h_pos_factors
            _ = C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2) := by ring
  exact Integrable.mono' h_bound_with_z h_meas (ae_of_all _ h_pointwise)

/-- Variant with the combined growth bound for both `g` and `deriv g`. -/
lemma integrable_g_mul_deriv_gaussianPDF_of_polynomial_growth' (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => g z * deriv (gaussianPDFReal 0 1) z) := by
  obtain ⟨C, hC⟩ := hg_growth
  have hg_single : ∃ C : ℝ, ∀ z, |g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := by
    use C
    intro z
    calc |g z|
      _ ≤ |g z| + |deriv g z| := abs_le_abs_add_abs_left _ _
      _ ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4) := hC z
  exact integrable_f_mul_deriv_gaussianPDF_of_polynomial_growth g hg.continuous hg_single

/-! ## Combined integrability for IBP -/

/-- The derivative term `deriv g · φ + g · deriv φ` is integrable when `g` satisfies the growth
bound `|g z| + |deriv g z| ≤ C (1 + |z|²) exp(z²/4)`. This is the integrand `(g φ)'` whose
integral over `ℝ` vanishes in Gaussian integration by parts. -/
lemma integrable_product_deriv_gaussianPDF (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    Integrable (fun z => deriv g z * gaussianPDFReal 0 1 z +
                         g z * deriv (gaussianPDFReal 0 1) z) := by
  exact (integrable_deriv_mul_gaussianPDF_of_polynomial_growth g hg_growth).add
        (integrable_g_mul_deriv_gaussianPDF_of_polynomial_growth' g hg hg_growth)
end Gaussian
