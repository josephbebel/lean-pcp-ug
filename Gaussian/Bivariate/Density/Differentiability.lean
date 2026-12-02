import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Gaussian.Bivariate.Density.PDF
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Differentiability of the components of the bivariate Gaussian PDF

Differentiability, and the derivatives, of the components of the bivariate Gaussian PDF:
- σ² = 1 - ρ² (variance factor)
- σ = √(1 - ρ²) (standard deviation)
- Q(x,y,ρ) = x² - 2ρxy + y² (quadratic form), in each of `ρ`, `x`, `y`
- C(ρ) = (2πσ)⁻¹ (normalization constant)
- E(x,y,ρ) = exp(-Q/(2σ²)) (exponential factor)

and of the PDF itself in `ρ`, `x` and `y` for `|ρ| < 1`. These lemmas are used in the proof of
Plackett's identity. -/

/-- The variance factor σ² = 1 - t² is differentiable in t. -/
lemma differentiable_one_sub_sq : Differentiable ℝ (fun t : ℝ => 1 - t^2) :=
  (differentiable_const (1 : ℝ)).sub (differentiable_pow 2)

/-- Derivative of σ² = 1 - t² is -2t. -/
lemma deriv_one_sub_sq (t : ℝ) : deriv (fun t : ℝ => 1 - t^2) t = -2 * t := by
  have heq : (fun t : ℝ => 1 - t^2) = (fun _ => 1) - (fun t => t^2) := by
    ext t; simp only [Pi.sub_apply]
  rw [heq, deriv_sub (differentiableAt_const _) (differentiable_pow 2).differentiableAt]
  simp only [deriv_const', zero_sub]
  rw [(hasDerivAt_pow 2 t).deriv]
  ring

/-- The standard deviation σ = √(1 - t²) is differentiable at t when |t| < 1. -/
lemma differentiableAt_sqrt_one_sub_sq {t : ℝ} (ht : |t| < 1) :
    DifferentiableAt ℝ (fun t => Real.sqrt (1 - t^2)) t := by
  apply DifferentiableAt.sqrt
  · exact differentiable_one_sub_sq.differentiableAt
  · exact ne_of_gt (one_sub_sq_pos_of_abs_lt t ht)

/-- Derivative of σ = √(1 - t²) is -t/√(1 - t²). -/
lemma deriv_sqrt_one_sub_sq {t : ℝ} (ht : |t| < 1) :
    deriv (fun t => Real.sqrt (1 - t^2)) t = -t / Real.sqrt (1 - t^2) := by
  have hσsq_pos : 0 < 1 - t^2 := one_sub_sq_pos_of_abs_lt t ht
  have hσsq_ne : 1 - t^2 ≠ 0 := ne_of_gt hσsq_pos
  have hσ_ne : Real.sqrt (1 - t^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hσsq_pos)
  rw [deriv_sqrt differentiable_one_sub_sq.differentiableAt hσsq_ne]
  rw [deriv_one_sub_sq]
  field_simp [hσ_ne]

/-- The quadratic form Q(t) = x² - 2txy + y² is differentiable in t. -/
lemma differentiable_quadraticForm_t (x y : ℝ) :
    Differentiable ℝ (fun t => x^2 - 2*t*x*y + y^2) := by
  have h1 : Differentiable ℝ (fun _ : ℝ => x^2) := differentiable_const _
  have h2 : Differentiable ℝ (fun t : ℝ => 2*t*x*y) := by
    have : Differentiable ℝ (fun t : ℝ => (2*x*y) * t) := differentiable_id.const_mul _
    convert this using 1; ext t; ring
  have h3 : Differentiable ℝ (fun _ : ℝ => y^2) := differentiable_const _
  exact (h1.sub h2).add h3

/-- Derivative of Q(t) = x² - 2txy + y² with respect to t is -2xy. -/
lemma deriv_quadraticForm_t (x y t : ℝ) :
    deriv (fun t => x^2 - 2*t*x*y + y^2) t = -2*x*y := by
  have heq : (fun t : ℝ => x^2 - 2*t*x*y + y^2) = (fun _ => x^2 + y^2) + (fun t => (-2*x*y) * t) := by
    ext t; simp only [Pi.add_apply]; ring
  rw [heq]
  have hdiff1 : Differentiable ℝ (fun _ : ℝ => x^2 + y^2) := differentiable_const _
  have hdiff2 : Differentiable ℝ (fun t : ℝ => (-2*x*y) * t) := (differentiable_const _).mul differentiable_id
  rw [deriv_add hdiff1.differentiableAt hdiff2.differentiableAt]
  simp only [deriv_const', zero_add]
  rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

/-- The quadratic form Q(v) = x² - 2ρxv + v² is differentiable in v. -/
lemma differentiable_quadraticForm_v (ρ x : ℝ) :
    Differentiable ℝ (fun v => x^2 - 2*ρ*x*v + v^2) := by
  have h1 : Differentiable ℝ (fun _ : ℝ => x^2) := differentiable_const _
  have h2 : Differentiable ℝ (fun v : ℝ => 2*ρ*x*v) := (differentiable_const _).mul differentiable_id
  have h3 : Differentiable ℝ (fun v : ℝ => v^2) := differentiable_pow 2
  exact (h1.sub h2).add h3

/-- Derivative of Q(v) = x² - 2ρxv + v² with respect to v is -2ρx + 2v. -/
lemma deriv_quadraticForm_v (ρ x v : ℝ) :
    deriv (fun v => x^2 - 2*ρ*x*v + v^2) v = -2*ρ*x + 2*v := by
  have hdiff1 : Differentiable ℝ (fun _ : ℝ => x^2) := differentiable_const _
  have hdiff2 : Differentiable ℝ (fun v : ℝ => 2*ρ*x*v) := (differentiable_const _).mul differentiable_id
  have hdiff3 : Differentiable ℝ (fun v : ℝ => v^2) := differentiable_pow 2
  have heq : (fun v => x^2 - 2*ρ*x*v + v^2) = (fun v => x^2) - (fun v => 2*ρ*x*v) + (fun v => v^2) := by
    ext v; simp only [Pi.sub_apply, Pi.add_apply]
  rw [heq]
  rw [deriv_add ((hdiff1.sub hdiff2).differentiableAt) hdiff3.differentiableAt]
  rw [deriv_sub hdiff1.differentiableAt hdiff2.differentiableAt]
  simp only [deriv_const']
  have hmul : (fun v => 2*ρ*x*v) = (fun v => (2*ρ*x) * v) := by ext v; ring
  rw [hmul, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [(hasDerivAt_pow 2 v).deriv]
  ring

/-- The quadratic form Q(u) = u² - 2ρuy + y² is differentiable in u. -/
lemma differentiable_quadraticForm_u (ρ y : ℝ) :
    Differentiable ℝ (fun u => u^2 - 2*ρ*u*y + y^2) := by
  have h1 : Differentiable ℝ (fun u : ℝ => u^2) := differentiable_pow 2
  have h2 : Differentiable ℝ (fun u : ℝ => 2*ρ*u*y) := by
    have hmul : (fun u : ℝ => 2*ρ*u*y) = (fun u => (2*ρ*y) * u) := by ext u; ring
    rw [hmul]; exact differentiable_id.const_mul _
  have h3 : Differentiable ℝ (fun _ : ℝ => y^2) := differentiable_const _
  exact (h1.sub h2).add h3

/-- Derivative of Q(u) = u² - 2ρuy + y² with respect to u is 2u - 2ρy. -/
lemma deriv_quadraticForm_u (ρ y u : ℝ) :
    deriv (fun u => u^2 - 2*ρ*u*y + y^2) u = 2*u - 2*ρ*y := by
  have hdiff1 : Differentiable ℝ (fun u : ℝ => u^2) := differentiable_pow 2
  have hdiff2 : Differentiable ℝ (fun u : ℝ => 2*ρ*u*y) := by
    have hmul : (fun u : ℝ => 2*ρ*u*y) = (fun u => (2*ρ*y) * u) := by ext u; ring
    rw [hmul]; exact differentiable_id.const_mul _
  have hdiff3 : Differentiable ℝ (fun _ : ℝ => y^2) := differentiable_const _
  have heq : (fun u => u^2 - 2*ρ*u*y + y^2) =
      ((fun u => u^2) - (fun u => 2*ρ*u*y)) + (fun _ => y^2) := by
    ext u; simp only [Pi.sub_apply, Pi.add_apply]
  rw [heq, deriv_add ((hdiff1.sub hdiff2).differentiableAt) hdiff3.differentiableAt]
  rw [deriv_sub hdiff1.differentiableAt hdiff2.differentiableAt]
  simp only [deriv_const']
  have hmul : (fun u => 2*ρ*u*y) = (fun u => (2*ρ*y) * u) := by ext u; ring
  rw [hmul, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [(hasDerivAt_pow 2 u).deriv]
  ring

/-- The exponent argument -Q/(2σ²) is differentiable in t when |t| < 1. -/
lemma differentiableAt_exp_arg_t (x y : ℝ) {t : ℝ} (ht : |t| < 1) :
    DifferentiableAt ℝ (fun t => -((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2)))) t := by
  have hσsq_pos : 0 < 1 - t^2 := one_sub_sq_pos_of_abs_lt t ht
  have hσsq_ne : 1 - t^2 ≠ 0 := ne_of_gt hσsq_pos
  apply DifferentiableAt.neg
  apply DifferentiableAt.div
  · exact (differentiable_quadraticForm_t x y).differentiableAt
  · exact ((differentiable_const _).mul differentiable_one_sub_sq).differentiableAt
  · have : (2 : ℝ) * (1 - t^2) ≠ 0 := mul_ne_zero (by norm_num) hσsq_ne
    exact this

/-- The exponential factor E is differentiable in t when |t| < 1. -/
lemma differentiableAt_exp_factor_t (x y : ℝ) {t : ℝ} (ht : |t| < 1) :
    DifferentiableAt ℝ (fun t => Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) t :=
  DifferentiableAt.exp (differentiableAt_exp_arg_t x y ht)

/-- The normalization constant C = (2πσ)⁻¹ is differentiable in t when |t| < 1. -/
lemma differentiableAt_normalization_t {t : ℝ} (ht : |t| < 1) :
    DifferentiableAt ℝ (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹) t := by
  have hσ_pos : 0 < Real.sqrt (1 - t^2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt t ht)
  have hσ_ne : Real.sqrt (1 - t^2) ≠ 0 := ne_of_gt hσ_pos
  apply DifferentiableAt.inv
  · apply DifferentiableAt.mul
    · exact differentiableAt_const _
    · exact differentiableAt_sqrt_one_sub_sq ht
  · exact mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) Real.pi_ne_zero) hσ_ne

/-- The bivariate Gaussian PDF is differentiable in ρ when |ρ| < 1. -/
lemma differentiableAt_bivariateGaussianPDF_rho (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    DifferentiableAt ℝ (fun t => bivariateGaussianPDF t x y) ρ := by
  unfold bivariateGaussianPDF
  have heq : (fun t => (let σ := Real.sqrt (1 - t ^ 2);
      (2 * Real.pi * σ)⁻¹ * Real.exp (-(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2))))) =
      (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ *
        Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) := by
    ext t; simp only [neg_div]
  rw [heq]
  exact DifferentiableAt.mul (differentiableAt_normalization_t hρ) (differentiableAt_exp_factor_t x y hρ)

/-- For `|ρ| < 1`, the bivariate Gaussian PDF is differentiable in `y`. -/
lemma differentiableAt_bivariateGaussianPDF_y (ρ x : ℝ) (hρ : |ρ| < 1) (y : ℝ) :
    DifferentiableAt ℝ (fun v => bivariateGaussianPDF ρ x v) y := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have hσsq_ne : 1 - ρ^2 ≠ 0 := ne_of_gt hσsq_pos
  unfold bivariateGaussianPDF
  have heq : (fun v => (let σ := Real.sqrt (1 - ρ ^ 2);
      (2 * Real.pi * σ)⁻¹ * Real.exp (-(x ^ 2 - 2 * ρ * x * v + v ^ 2) / (2 * (1 - ρ ^ 2))))) =
      (fun v => (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
        Real.exp (-((x^2 - 2*ρ*x*v + v^2) / (2 * (1 - ρ^2))))) := by
    ext v; simp only [neg_div]
  rw [heq]
  apply DifferentiableAt.mul
  · exact differentiableAt_const _
  · apply DifferentiableAt.exp
    apply DifferentiableAt.neg
    apply DifferentiableAt.div_const
    exact (differentiable_quadraticForm_v ρ x).differentiableAt

/-- For `|ρ| < 1`, the bivariate Gaussian PDF is differentiable in `x`. -/
lemma differentiableAt_bivariateGaussianPDF_x (ρ y : ℝ) (hρ : |ρ| < 1) (x : ℝ) :
    DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y) x := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have hσsq_ne : 1 - ρ^2 ≠ 0 := ne_of_gt hσsq_pos
  unfold bivariateGaussianPDF
  have heq : (fun u => (let σ := Real.sqrt (1 - ρ ^ 2);
      (2 * Real.pi * σ)⁻¹ * Real.exp (-(u ^ 2 - 2 * ρ * u * y + y ^ 2) / (2 * (1 - ρ ^ 2))))) =
      (fun u => (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
        Real.exp (-((u^2 - 2*ρ*u*y + y^2) / (2 * (1 - ρ^2))))) := by
    ext u; simp only [neg_div]
  rw [heq]
  apply DifferentiableAt.mul
  · exact differentiableAt_const _
  · apply DifferentiableAt.exp
    apply DifferentiableAt.neg
    apply DifferentiableAt.div_const
    exact (differentiable_quadraticForm_u ρ y).differentiableAt

end Gaussian
