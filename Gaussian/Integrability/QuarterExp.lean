import Mathlib.Probability.Distributions.Gaussian.Real
import Gaussian.Calculus.GrowthConstants

namespace Gaussian
open _root_.MeasureTheory ProbabilityTheory

/-!
# Integrability against `exp(-z²/4)`

Integrability on `ℝ` of `exp(-z²/4)` times the weights `z²`, `1 + z²`, `|z|`, `|z|³` and
`|z| (1 + z²)`, which dominate the integrands in one-dimensional Gaussian integration by
parts, and measurability of products with the standard Gaussian density.
-/

/-- `exp(-z²/4)` is integrable. -/
lemma integrable_exp_neg_quarter_sq :
    Integrable (fun z : ℝ => Real.exp (-(1/4) * z^2)) :=
  integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)

/-- `z² * exp(-z²/4)` is integrable. -/
lemma integrable_sq_mul_exp_neg_quarter_sq :
    Integrable (fun z : ℝ => z^2 * Real.exp (-(1/4) * z^2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4) (by norm_num : (-1:ℝ) < 2)
  simp_all only [neg_mul, one_div, Real.rpow_ofNat]

/-- `(1 + z²) * exp(-z²/4)` is integrable. This dominates the integrands in one-dimensional
Gaussian integration by parts. -/
lemma integrable_one_add_sq_mul_exp_neg_quarter_sq :
    Integrable (fun z : ℝ => (1 + z^2) * Real.exp (-(1/4) * z^2)) := by
  have h1 := integrable_exp_neg_quarter_sq
  have h2 := integrable_sq_mul_exp_neg_quarter_sq
  have heq : (fun z => (1 + z^2) * Real.exp (-(1/4) * z^2)) =
             (fun z => Real.exp (-(1/4) * z^2) + z^2 * Real.exp (-(1/4) * z^2)) := by
    funext z; ring
  rw [heq]
  exact h1.add h2

/-- `C * (1 + z²) * exp(-z²/4)` is integrable for any constant `C`. -/
lemma integrable_const_mul_one_add_sq_mul_exp_neg_quarter_sq (C : ℝ) :
    Integrable (fun z : ℝ => C * (1 + z^2) * Real.exp (-(1/4) * z^2)) := by
  have h := integrable_one_add_sq_mul_exp_neg_quarter_sq.const_mul C
  convert h using 1
  funext z; ring

/-! ## Integrability with absolute value weights -/

/-- `|z| * exp(-z²/4)` is integrable. -/
lemma integrable_abs_mul_exp_neg_quarter_sq :
    Integrable (fun z : ℝ => |z| * Real.exp (-(1/4) * z^2)) := by
  have h_base := integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)
  have h_eq : (fun z : ℝ => ‖z * Real.exp (-(1/4) * z^2)‖) =
              (fun z : ℝ => |z| * Real.exp (-(1/4) * z^2)) := by
    funext z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [← h_eq]
  exact h_base.norm

/-- `|z|³ * exp(-z²/4)` is integrable. -/
lemma integrable_abs_cubed_mul_exp_neg_quarter_sq :
    Integrable (fun z : ℝ => |z|^3 * Real.exp (-(1/4) * z^2)) := by
  have h_base := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4) (by norm_num : (-1:ℝ) < 3)
  have h_eq : (fun z : ℝ => ‖z ^ (3:ℝ) * Real.exp (-(1/4) * z^2)‖) =
              (fun z : ℝ => |z|^3 * Real.exp (-(1/4) * z^2)) := by
    funext z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp [abs_pow]
  rw [← h_eq]
  exact h_base.norm

/-- `|z| * (1 + z²) * exp(-z²/4)` is integrable. It dominates the `z * f(z)` terms in Gaussian
integration by parts. -/
lemma integrable_abs_z_mul_one_add_sq_mul_exp_neg_quarter_sq :
    Integrable (fun z : ℝ => |z| * (1 + z^2) * Real.exp (-(1/4) * z^2)) := by
  have h1 := integrable_abs_mul_exp_neg_quarter_sq
  have h2 := integrable_abs_cubed_mul_exp_neg_quarter_sq
  have heq : (fun z => |z| * (1 + z^2) * Real.exp (-(1/4) * z^2)) =
             (fun z => |z| * Real.exp (-(1/4) * z^2) + |z|^3 * Real.exp (-(1/4) * z^2)) := by
    funext z
    have h1 : |z| * (1 + z^2) = |z| + |z| * z^2 := by ring
    have h2 : |z| * z^2 = |z|^3 := by rw [← sq_abs]; ring
    rw [h1, h2, add_mul]
  rw [heq]
  exact h1.add h2

/-- `C * |z| * (1 + z²) * exp(-z²/4)` is integrable for any constant `C`. -/
lemma integrable_const_mul_abs_z_mul_one_add_sq_mul_exp_neg_quarter_sq (C : ℝ) :
    Integrable (fun z : ℝ => C * |z| * (1 + z^2) * Real.exp (-(1/4) * z^2)) := by
  have h := integrable_abs_z_mul_one_add_sq_mul_exp_neg_quarter_sq.const_mul C
  convert h using 1
  funext z; ring

/-! ## Measurability of products with the Gaussian density -/

/-- `z ↦ f z * φ z` is a.e. strongly measurable when `f` is continuous, where `φ` is the
standard Gaussian density. -/
lemma aestronglyMeasurable_mul_gaussianPDF (f : ℝ → ℝ) (hf : Continuous f) :
    AEStronglyMeasurable (fun z => f z * gaussianPDFReal 0 1 z) volume := by
  apply AEStronglyMeasurable.mul
  · exact hf.aestronglyMeasurable
  · exact (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable

/-- `z ↦ deriv f z * φ z` is a.e. strongly measurable, where `φ` is the standard Gaussian
density. -/
lemma aestronglyMeasurable_deriv_mul_gaussianPDF (f : ℝ → ℝ) :
    AEStronglyMeasurable (fun z => deriv f z * gaussianPDFReal 0 1 z) volume := by
  apply AEStronglyMeasurable.mul
  · exact aestronglyMeasurable_deriv f volume
  · exact (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable

/-- `z ↦ z * f z * φ z` is a.e. strongly measurable when `f` is continuous, where `φ` is the
standard Gaussian density. -/
lemma aestronglyMeasurable_z_mul_f_mul_gaussianPDF (f : ℝ → ℝ) (hf : Continuous f) :
    AEStronglyMeasurable (fun z => z * f z * gaussianPDFReal 0 1 z) volume := by
  apply AEStronglyMeasurable.mul
  apply AEStronglyMeasurable.mul
  · exact aestronglyMeasurable_id
  · exact hf.aestronglyMeasurable
  · exact (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable
end Gaussian
