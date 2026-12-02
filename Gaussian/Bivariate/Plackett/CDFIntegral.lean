import Gaussian.Bivariate.Density.HasPDF
import Gaussian.Bivariate.Density.QuadraticForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# The bivariate Gaussian CDF as a double integral

For `|ρ| < 1`, `P[X ≤ a, Y ≤ b] = ∫_{x ≤ a} ∫_{y ≤ b} bivariateGaussianPDF ρ x y` under
`bivariateGaussian ρ` (`bivariateGaussian_cdf_eq_integral`). Along the way the file proves the
factorization of the density after completing the square, its `y`-marginal
`∫ y, f(x, y) = φ(x)`, and its integrability on `ℝ²`. -/

/-! ### Arithmetic Lemmas -/

/-- `0 ≤ 2π`. -/
private lemma two_pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]

/-! ### PDF Factorization -/

/-- For `0 < 1 - ρ²`,
`exp(-((y-ρx)² + (1-ρ²)x²)/(2(1-ρ²))) = exp(-x²/2) · exp(-(y-ρx)²/(2(1-ρ²)))`. -/
lemma bivariateGaussianPDF_exp_split (ρ x y : ℝ) (hσsq_pos : 0 < 1 - ρ^2) :
    Real.exp (-((y - ρ*x)^2 + (1 - ρ^2)*x^2) / (2 * (1 - ρ^2))) =
    Real.exp (-x^2/2) * Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ*x)^2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- For `|ρ| < 1`, the density factors as
`(2π√(1-ρ²))⁻¹ · exp(-x²/2) · exp(-(y-ρx)²/(2(1-ρ²)))`. -/
lemma bivariateGaussianPDF_factor_y (ρ x y : ℝ) (hρ : |ρ| < 1) :
    bivariateGaussianPDF ρ x y =
    (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
    Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  unfold bivariateGaussianPDF
  rw [quadratic_completion_y, bivariateGaussianPDF_exp_split ρ x y hσsq_pos]
  ring

/-! ### Marginal Integrability -/

/-- For `|ρ| < 1` and each fixed `x`, `y ↦ bivariateGaussianPDF ρ x y` is integrable. -/
lemma integrable_bivariateGaussianPDF_y (ρ x : ℝ) (hρ : |ρ| < 1) :
    Integrable (fun y => bivariateGaussianPDF ρ x y) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_coeff_pos : 0 < (2 * (1 - ρ^2))⁻¹ := by positivity
  have h_base : Integrable (fun z : ℝ => Real.exp (-(2 * (1 - ρ^2))⁻¹ * z^2)) :=
    integrable_exp_neg_mul_sq h_coeff_pos
  have h_shifted : Integrable (fun y : ℝ => Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2)) := by
    have := h_base.comp_sub_right (ρ * x)
    convert this using 2
  exact (h_shifted.const_mul
    ((2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2))).congr
    (Filter.Eventually.of_forall fun y => (bivariateGaussianPDF_factor_y ρ x y hρ).symm)

/-- For `|ρ| < 1`, `∫ y, bivariateGaussianPDF ρ x y = (1/√(2π)) exp(-x²/2)`, the standard
Gaussian density. -/
lemma marginal_integral_bivariateGaussianPDF_y (ρ x : ℝ) (hρ : |ρ| < 1) :
    ∫ y, bivariateGaussianPDF ρ x y = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x^2/2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos_of_pos hσsq_pos
  have h_coeff_pos : 0 < (2 * (1 - ρ^2))⁻¹ := by positivity
  calc ∫ y, bivariateGaussianPDF ρ x y
      = ∫ y, (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
          Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2) := by
        apply MeasureTheory.integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => bivariateGaussianPDF_factor_y ρ x y hρ)
    _ = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
          ∫ y, Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2) := by
        let c : ℝ := (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ * Real.exp (-x ^ 2 / 2)
        let g : ℝ → ℝ := fun y => Real.exp (-(2 * (1 - ρ ^ 2))⁻¹ * (y - ρ * x) ^ 2)
        have hconst : ∫ y, c * g y = c * ∫ y, g y := by
          simpa using (MeasureTheory.integral_const_mul (μ := MeasureTheory.volume) (r := c) (f := g))
        simpa [c, g] using hconst
    _ = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
          Real.sqrt (Real.pi / (2 * (1 - ρ^2))⁻¹) := by
        have h_shift := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
            (fun z : ℝ => Real.exp (-(2 * (1 - ρ^2))⁻¹ * z^2)) (ρ * x)
        rw [h_shift, integral_gaussian ((2 * (1 - ρ^2))⁻¹)]
    _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x^2/2) := by
        have h_sqrt_eq : Real.sqrt (Real.pi / (2 * (1 - ρ^2))⁻¹) =
            Real.sqrt (2 * Real.pi * (1 - ρ^2)) := by congr 1; field_simp
        rw [h_sqrt_eq]
        have h_sqrt_prod : Real.sqrt (2 * Real.pi * (1 - ρ^2)) =
            Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ^2) := by
          rw [Real.sqrt_mul two_pi_nonneg]
        rw [h_sqrt_prod]
        field_simp
        rw [Real.sq_sqrt two_pi_nonneg]

/-- For `|ρ| < 1`, `x ↦ ∫ y, ‖bivariateGaussianPDF ρ x y‖` is integrable. -/
lemma integrable_norm_marginal_bivariateGaussianPDF (ρ : ℝ) (hρ : |ρ| < 1) :
    Integrable (fun x => ∫ y, ‖bivariateGaussianPDF ρ x y‖) := by
  have h_nonneg : ∀ p : ℝ × ℝ, 0 ≤ bivariateGaussianPDF ρ p.1 p.2 :=
    fun p => bivariateGaussianPDF_nonneg ρ p.1 p.2
  have h_norm_eq : ∀ x y, ‖bivariateGaussianPDF ρ x y‖ = bivariateGaussianPDF ρ x y :=
    fun x y => Real.norm_of_nonneg (h_nonneg (x, y))
  simp_rw [h_norm_eq]
  have h_half_pos : (0 : ℝ) < 1/2 := by norm_num
  have h_gauss_int : Integrable (fun x : ℝ => Real.exp (-(1/2) * x^2)) :=
    integrable_exp_neg_mul_sq h_half_pos
  have h_marginal_fun_eq : (fun x => ∫ y, bivariateGaussianPDF ρ x y) =
      fun x => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x^2/2) := by
    funext x
    exact marginal_integral_bivariateGaussianPDF_y ρ x hρ
  rw [h_marginal_fun_eq]
  have h_exp_eq : ∀ x : ℝ, Real.exp (-(1/2) * x^2) = Real.exp (-x^2/2) := by
    intro x; congr 1; ring
  have h_gauss_int' : Integrable (fun x : ℝ => Real.exp (-x^2/2)) := by
    exact h_gauss_int.congr (Filter.Eventually.of_forall h_exp_eq)
  exact h_gauss_int'.const_mul (1 / Real.sqrt (2 * Real.pi))

/-! ### Product Integrability -/

/-- For `|ρ| < 1`, the bivariate Gaussian density is integrable on `ℝ²`. -/
lemma integrable_bivariateGaussianPDF_prod (ρ : ℝ) (hρ : |ρ| < 1) :
    Integrable (fun p : ℝ × ℝ => bivariateGaussianPDF ρ p.1 p.2)
    (volume.prod volume) := by
  have h_meas := measurable_bivariateGaussianPDF ρ
  have h_marginal : ∀ x, Integrable (fun y => bivariateGaussianPDF ρ x y) :=
    fun x => integrable_bivariateGaussianPDF_y ρ x hρ
  have h_norm_int := integrable_norm_marginal_bivariateGaussianPDF ρ hρ
  rw [MeasureTheory.integrable_prod_iff (h_meas.aestronglyMeasurable)]
  exact ⟨Filter.Eventually.of_forall h_marginal, h_norm_int⟩

/-- For `|ρ| < 1`, the bivariate Gaussian density is integrable on `Iic a ×ˢ Iic b`. -/
lemma integrableOn_bivariateGaussianPDF_Iic_prod (ρ a b : ℝ) (hρ : |ρ| < 1) :
    IntegrableOn (fun p : ℝ × ℝ => bivariateGaussianPDF ρ p.1 p.2)
    (Set.Iic a ×ˢ Set.Iic b) (volume.prod volume) :=
  (integrable_bivariateGaussianPDF_prod ρ hρ).integrableOn

/-! ### Main Result -/

/-- For `|ρ| < 1`, the bivariate Gaussian CDF is the double integral of the density:
`P[X ≤ a, Y ≤ b] = ∫ x in Iic a, ∫ y in Iic b, bivariateGaussianPDF ρ x y`. The proof uses
`bivariateGaussian_withDensity` and Fubini (`setIntegral_prod`). -/
lemma bivariateGaussian_cdf_eq_integral (ρ a b : ℝ) (hρ : |ρ| < 1) :
    (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) =
    ∫ x in Set.Iic a, ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y := by
  have h_withDensity := bivariateGaussian_withDensity ρ hρ
  have h_nonneg : ∀ p : ℝ × ℝ, 0 ≤ bivariateGaussianPDF ρ p.1 p.2 :=
    fun p => bivariateGaussianPDF_nonneg ρ p.1 p.2
  have h_int_prod := integrableOn_bivariateGaussianPDF_Iic_prod ρ a b hρ
  simp only [MeasureTheory.Measure.real]
  rw [h_withDensity, MeasureTheory.withDensity_apply']
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_prod
      (Filter.Eventually.of_forall fun p => h_nonneg p)]
  simp only [ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg (fun p => h_nonneg p))]
  rw [MeasureTheory.setIntegral_prod _ h_int_prod]

end Gaussian
