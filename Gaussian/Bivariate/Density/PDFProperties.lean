import Gaussian.Bivariate.Basic
import Gaussian.Bivariate.Density.PDF
import Gaussian.Bivariate.Density.QuadraticForm

/-!
# Regularity of the bivariate Gaussian density

Continuity and differentiability of `bivariateGaussianPDF` in each spatial variable, and the
formulas `∂f/∂y = f · (ρx - y)/(1 - ρ²)` and `∂f/∂x = f · (ρy - x)/(1 - ρ²)`.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- The bivariate Gaussian PDF is continuous in y (for fixed ρ and x).
The PDF is (2πσ)⁻¹ exp(-Q/(2σ²)) where Q and the exponential are continuous. -/
lemma bivariateGaussianPDF_continuous_y (ρ x : ℝ) :
    Continuous (fun y => bivariateGaussianPDF ρ x y) := by
  unfold bivariateGaussianPDF
  apply continuous_const_mul_exp_neg_div_const
  continuity

/-- The bivariate Gaussian PDF is differentiable in y (for fixed ρ and x).
The derivative exists everywhere because the PDF is a smooth function. -/
lemma bivariateGaussianPDF_differentiable_y (ρ x : ℝ) :
    Differentiable ℝ (fun y => bivariateGaussianPDF ρ x y) := by
  unfold bivariateGaussianPDF
  -- The PDF is C * exp(-Q/(2σ²)) where Q is a polynomial in y
  apply Differentiable.mul
  · exact differentiable_const _
  · apply Differentiable.exp
    apply Differentiable.div_const
    apply Differentiable.neg
    -- x^2 - 2ρxy + y² is polynomial in y, hence differentiable
    have h1 : Differentiable ℝ (fun y : ℝ => x^2) := differentiable_const _
    have h2 : Differentiable ℝ (fun y : ℝ => (2*ρ*x)*y) := Differentiable.const_mul differentiable_id _
    have h3 : Differentiable ℝ (fun y : ℝ => y^2) := differentiable_pow 2
    exact (h1.sub h2).add h3

/-- The bivariate Gaussian PDF has a derivative at each y (for fixed ρ and x). -/
lemma bivariateGaussianPDF_hasDerivAt_y (ρ x y : ℝ) :
    HasDerivAt (fun v => bivariateGaussianPDF ρ x v)
      (deriv (fun v => bivariateGaussianPDF ρ x v) y) y :=
  (bivariateGaussianPDF_differentiable_y ρ x y).hasDerivAt

/-- The bivariate Gaussian PDF is continuous in x (for fixed ρ and y).
Proof by symmetry: `f(ρ, x, y) = f(ρ, y, x)`, so continuity in x follows from continuity in y. -/
lemma bivariateGaussianPDF_continuous_x (ρ y : ℝ) :
    Continuous (fun x => bivariateGaussianPDF ρ x y) := by
  simp only [bivariateGaussianPDF_symmetric]
  exact bivariateGaussianPDF_continuous_y ρ y

/-- The bivariate Gaussian PDF is differentiable in x (for fixed ρ and y).
Proof by symmetry: `f(ρ, x, y) = f(ρ, y, x)`, so differentiability in x follows from
differentiability in y. -/
lemma bivariateGaussianPDF_differentiable_x (ρ y : ℝ) :
    Differentiable ℝ (fun x => bivariateGaussianPDF ρ x y) := by
  simp only [bivariateGaussianPDF_symmetric]
  exact bivariateGaussianPDF_differentiable_y ρ y

/-- The bivariate Gaussian PDF has a derivative at each x (for fixed ρ and y). -/
lemma bivariateGaussianPDF_hasDerivAt_x (ρ x y : ℝ) :
    HasDerivAt (fun u => bivariateGaussianPDF ρ u y)
      (deriv (fun u => bivariateGaussianPDF ρ u y) x) x :=
  (bivariateGaussianPDF_differentiable_x ρ y x).hasDerivAt

/-- For `|ρ| < 1`, the `y`-derivative of the density is the density times a linear factor:
`∂f/∂y = f(x,y) · (ρx - y) / (1 - ρ²)`. -/
lemma bivariateGaussianPDF_deriv_y_eq (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun v => bivariateGaussianPDF ρ x v) y =
    bivariateGaussianPDF ρ x y * (ρ * x - y) / (1 - ρ^2) := by
  -- The PDF is f(y) = C · exp(-Q/(2σ²)) where Q = x² - 2ρxy + y², σ² = 1-ρ²
  -- d/dy[f(y)] = C · exp(-Q/(2σ²)) · d/dy[-Q/(2σ²)]
  --            = C · exp(-Q/(2σ²)) · (-(−2ρx + 2y)/(2σ²))
  --            = C · exp(-Q/(2σ²)) · (ρx - y)/σ²
  --            = f(y) · (ρx - y)/σ²
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  unfold bivariateGaussianPDF
  simp only
  set C := (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ with hC_def
  set σsq := 1 - ρ^2 with hσsq_def
  -- The inner function and its derivative
  have h_inner_deriv : HasDerivAt (fun v => -(x^2 - 2*ρ*x*v + v^2) / (2 * σsq))
      ((ρ*x - y) / σsq) y := by
    -- d/dy[-(x² - 2ρxy + y²) / (2σ²)] = -(-2ρx + 2y) / (2σ²) = (ρx - y) / σ²
    have h1 := hasDerivAt_quadratic_form_y ρ x y
    have h2 : HasDerivAt (fun v => -(x^2 - 2*ρ*x*v + v^2)) (-(-2*ρ*x + 2*y)) y := by
      exact h1.neg
    have h3 : HasDerivAt (fun v => -(x^2 - 2*ρ*x*v + v^2) / (2 * σsq))
        ((-(-2*ρ*x + 2*y)) / (2 * σsq)) y := h2.div_const (2 * σsq)
    convert h3 using 1
    field_simp [hσsq_pos.ne']
    ring
  -- Chain rule for `exp ∘ g`
  have h_exp_deriv : HasDerivAt (fun v => Real.exp (-(x^2 - 2*ρ*x*v + v^2) / (2 * σsq)))
      (Real.exp (-(x^2 - 2*ρ*x*y + y^2) / (2 * σsq)) * ((ρ*x - y) / σsq)) y := by
    exact h_inner_deriv.exp
  have h_full : HasDerivAt (fun v => C * Real.exp (-(x^2 - 2*ρ*x*v + v^2) / (2 * σsq)))
      (C * (Real.exp (-(x^2 - 2*ρ*x*y + y^2) / (2 * σsq)) * ((ρ*x - y) / σsq))) y :=
    h_exp_deriv.const_mul C
  rw [h_full.deriv]
  ring

/-- For `|ρ| < 1`, `∂f/∂x = f(x,y) · (ρy - x) / (1 - ρ²)`; by symmetry from
`bivariateGaussianPDF_deriv_y_eq`. -/
lemma bivariateGaussianPDF_deriv_x_eq (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun u => bivariateGaussianPDF ρ u y) x =
    bivariateGaussianPDF ρ x y * (ρ * y - x) / (1 - ρ^2) := by
  -- Use symmetry: f(ρ, x, y) = f(ρ, y, x), so ∂f/∂x at (x,y) = ∂f/∂y at (y,x)
  have h := bivariateGaussianPDF_deriv_y_eq ρ y x hρ
  simp only [bivariateGaussianPDF_symmetric] at h ⊢
  exact h
end Gaussian
