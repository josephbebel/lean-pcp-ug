import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.PDFProperties
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Bounds on the ρ-derivative of the bivariate Gaussian PDF

The bivariate Gaussian PDF is bounded by its normalization constant, and its derivative in the
correlation parameter is bounded by an integrable function of `(x, y)`, uniformly over
correlations `t` with `1 - t² ≥ c` (`bivariateGaussianPDF_deriv_rho_bound`). These bounds are
used in dominated convergence arguments for differentiating under the integral sign. -/

/-! ### Arithmetic helper lemmas -/

/-- `(x - ty)² + (1 - t²)y² ≥ 0` when `1 - t² > 0`. -/
private lemma quadratic_split_nonneg (t x y σsq : ℝ) (hσsq_pos : 0 < σsq) (hσsq_def : σsq = 1 - t^2) :
    0 ≤ (x - t*y)^2 + (1 - t^2)*y^2 := by
  have h1 : 0 ≤ (x - t*y)^2 := sq_nonneg _
  have hσsq_pos' : 0 < 1 - t^2 := hσsq_def ▸ hσsq_pos
  have h2 : 0 ≤ (1 - t^2)*y^2 := mul_nonneg (le_of_lt hσsq_pos') (sq_nonneg y)
  linarith

/-- `((x - ty)² + (1 - t²)y²) / (2σ²) ≥ 0` when `σ² = 1 - t² > 0`. -/
private lemma quadratic_div_nonneg (t x y σsq : ℝ) (hσsq_pos : 0 < σsq) (hσsq_def : σsq = 1 - t^2) :
    0 ≤ ((x - t*y)^2 + (1 - t^2)*y^2) / (2 * σsq) := by
  apply div_nonneg (quadratic_split_nonneg t x y σsq hσsq_pos hσsq_def)
  linarith

/-- `|t|u²/σ² + |u||y| + |t| ≤ u²/σ² + |u||y| + 1` when `|t| ≤ 1` and `σ² > 0`. -/
private lemma factor_bound_final (t u σsq : ℝ) (y : ℝ) (ht : |t| ≤ 1) (hσsq_pos : 0 < σsq) :
    |t| * u^2 / σsq + |u| * |y| + |t| ≤ u^2 / σsq + |u| * |y| + 1 := by
  have h2 : |t| * u^2 / σsq ≤ 1 * u^2 / σsq := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos)
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg u)
  have h3 : |t| ≤ 1 := ht
  calc |t| * u^2 / σsq + |u| * |y| + |t|
      ≤ 1 * u^2 / σsq + |u| * |y| + |t| := by linarith
    _ ≤ 1 * u^2 / σsq + |u| * |y| + 1 := by linarith
    _ = u^2 / σsq + |u| * |y| + 1 := by ring

/-- `σ² ≤ 1` when `σ² = 1 - t²`. -/
private lemma sigma_sq_le_one (t σsq : ℝ) (hσsq_def : σsq = 1 - t^2) : σsq ≤ 1 := by
  simp only [hσsq_def]
  linarith [sq_nonneg t]

/-- `exp(-y²/2) ≤ exp(-(c/2) y²)` when `c ≤ 1`. -/
private lemma exp_y_mono (c y : ℝ) (hc_le_one : c ≤ 1) :
    Real.exp (-y^2 / 2) ≤ Real.exp (-(c / 2) * y^2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg y]

/-- `c ≤ 1` when `c ≤ 1 - t²`. -/
private lemma c_le_one_of_c_le_sigma (t c : ℝ) (hc_le : c ≤ 1 - t^2) : c ≤ 1 := by
  have := sq_nonneg t
  linarith

/-- `(1/c)(2 + 2y²) ≤ (1/c)(2 + 2x² + 2y²)` when `c > 0`. -/
private lemma add_x_sq_bound (c x y : ℝ) (hc_pos : 0 < c) :
    (1 / c) * (2 + 2 * y^2) ≤ (1 / c) * (2 + 2 * x^2 + 2 * y^2) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [sq_nonneg x]

/-! ### Bound on the PDF -/

/-- For `|t| < 1` and `0 < c ≤ 1 - t²`, the PDF is at most `(2π√c)⁻¹`. -/
lemma bivariateGaussianPDF_le_normalization (t x y c : ℝ) (ht : |t| < 1)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 - t^2) :
    bivariateGaussianPDF t x y ≤ (2 * Real.pi * Real.sqrt c)⁻¹ := by
  have hσsq_pos : 1 - t^2 > 0 := one_sub_sq_pos_of_abs_lt t ht
  set σsq := 1 - t^2 with hσsq_def
  have h_sqrt_le : Real.sqrt c ≤ Real.sqrt σsq := Real.sqrt_le_sqrt hc_le
  have h_sqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have h_sqrt_σsq_pos : 0 < Real.sqrt σsq := Real.sqrt_pos.mpr hσsq_pos
  have h2π_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  unfold bivariateGaussianPDF
  calc (2 * Real.pi * Real.sqrt σsq)⁻¹ * Real.exp (-(x^2 - 2*t*x*y + y^2) / (2 * σsq))
      ≤ (2 * Real.pi * Real.sqrt σsq)⁻¹ := by
        apply mul_le_of_le_one_right (by positivity)
        rw [Real.exp_le_one_iff]
        have h_expand : x^2 - 2*t*x*y + y^2 = (x - t*y)^2 + (1 - t^2)*y^2 := by ring
        rw [h_expand, neg_div]
        apply neg_nonpos_of_nonneg
        exact quadratic_div_nonneg t x y σsq hσsq_pos hσsq_def
    _ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ := by
        have h_prod_le : 2 * Real.pi * Real.sqrt c ≤ 2 * Real.pi * Real.sqrt σsq :=
          mul_le_mul_of_nonneg_left h_sqrt_le (le_of_lt h2π_pos)
        exact inv_anti₀ (mul_pos h2π_pos h_sqrt_c_pos) h_prod_le

/-! ### Bound on the ρ-derivative -/

set_option maxHeartbeats 800000 in
/-- Bound on the derivative of the bivariate Gaussian PDF with respect to the correlation: for
`|t| < 1` and `0 < c ≤ 1 - t²`,
  `‖∂f/∂t(t,x,y)‖ ≤ (2π√c)⁻¹ · (1/c) · (2 + 2x² + 2y²) · exp(-cy²/2)`.

By Plackett's identity the derivative equals the mixed partial `∂²f/∂x∂y`, which is the PDF
times a polynomial factor; the factor is bounded with `exp_mul_poly_div_sigma_le`. -/
lemma bivariateGaussianPDF_deriv_rho_bound (t x y c : ℝ) (ht : |t| < 1)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 - t^2) :
    ‖deriv (fun s => bivariateGaussianPDF s x y) t‖ ≤
    (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2 + 2 * y^2) *
      Real.exp (-(c / 2) * y^2) := by
  have hσsq_pos : 1 - t^2 > 0 := one_sub_sq_pos_of_abs_lt t ht
  set σsq := 1 - t^2 with hσsq_def
  have hσsq_ne : σsq ≠ 0 := ne_of_gt hσsq_pos
  have h_sqrt_le : Real.sqrt c ≤ Real.sqrt σsq := Real.sqrt_le_sqrt hc_le
  have h_sqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have h_sqrt_σsq_pos : 0 < Real.sqrt σsq := Real.sqrt_pos.mpr hσsq_pos
  have h2π_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  -- The derivative equals the mixed partial (Plackett's identity)
  have h_pde := bivariateGaussianPDF_pde t x y ht
  -- Bound the PDF
  have h_pdf_bound : bivariateGaussianPDF t x y ≤ (2 * Real.pi * Real.sqrt c)⁻¹ :=
    bivariateGaussianPDF_le_normalization t x y c ht hc_pos hc_le
  rw [h_pde]
  -- Bound ‖cross_partial‖ using the explicit formula
  have h_inner_formula : ∀ u, deriv (fun v => bivariateGaussianPDF t u v) y =
      bivariateGaussianPDF t u y * (t * u - y) / σsq :=
    fun u => bivariateGaussianPDF_deriv_y_eq t u y ht
  have h_func_eq : (fun u => deriv (fun v => bivariateGaussianPDF t u v) y) =
      (fun u => bivariateGaussianPDF t u y * (t * u - y) / σsq) := by
    ext u; exact h_inner_formula u
  have hf_diff : DifferentiableAt ℝ (fun u => bivariateGaussianPDF t u y) x :=
    (bivariateGaussianPDF_differentiable_x t y).differentiableAt
  have hlin_diff : DifferentiableAt ℝ (fun u => t * u - y) x :=
    (differentiable_const t).mul differentiable_id |>.sub (differentiable_const y) |>.differentiableAt
  have hderiv_lin : deriv (fun u => t * u - y) x = t := by
    have h1 : deriv (fun u : ℝ => t * u) x = t := by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    have h2 : deriv (fun _ : ℝ => y) x = 0 := deriv_const x y
    have hdiff1 : DifferentiableAt ℝ (fun u : ℝ => t * u) x :=
      (differentiable_const t).mul differentiable_id |>.differentiableAt
    have hdiff2 : DifferentiableAt ℝ (fun _ : ℝ => y) x := differentiableAt_const y
    have h_func_eq' : (fun u => t * u - y) = (fun u => t * u) - (fun _ => y) := by
      ext u; simp only [Pi.sub_apply]
    rw [h_func_eq', deriv_sub hdiff1 hdiff2, h1, h2, sub_zero]
  have h_cross : deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y) x =
      (deriv (fun u => bivariateGaussianPDF t u y) x * (t * x - y) +
       bivariateGaussianPDF t x y * t) / σsq := by
    rw [h_func_eq, deriv_div_const]
    congr 1
    have key := deriv_mul hf_diff hlin_diff
    convert key using 2
    · rw [hderiv_lin]
  rw [h_cross]
  have h_deriv_x := bivariateGaussianPDF_deriv_x_eq t x y ht
  set u := x - t * y with hu_def
  -- The factor simplifies
  have h_factor : (t * y - x) * (t * x - y) / σsq + t = -t * u^2 / σsq + u * y + t := by
    have h1 : t * y - x = -u := by rw [hu_def]; ring
    have h2 : t * x - y = t * u - σsq * y := by rw [hu_def, hσsq_def]; ring
    rw [h1, h2]
    field_simp [hσsq_ne]
    ring
  -- Bound |factor| using triangle inequality
  have h_factor_abs : |(t * y - x) * (t * x - y) / σsq + t| ≤ u^2 / σsq + |u| * |y| + 1 := by
    rw [h_factor]
    have ht_abs_le : |t| < 1 := ht
    have h1 : |-t * u^2 / σsq + u * y + t| = |(-t * u^2 / σsq) + (u * y + t)| := by ring_nf
    rw [h1]
    calc |(-t * u^2 / σsq) + (u * y + t)|
        ≤ |-t * u^2 / σsq| + |u * y + t| := abs_add_le _ _
      _ ≤ |-t * u^2 / σsq| + (|u * y| + |t|) := by gcongr; exact abs_add_le _ _
      _ = |t| * u^2 / σsq + |u| * |y| + |t| := by
          rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u), abs_of_pos hσsq_pos, abs_mul]
          ring
      _ ≤ u^2 / σsq + |u| * |y| + 1 := factor_bound_final t u σsq y (le_of_lt ht_abs_le) hσsq_pos
  -- The PDF factors
  have h_pdf_factor : bivariateGaussianPDF t x y =
      (2 * Real.pi * Real.sqrt σsq)⁻¹ * Real.exp (-u^2 / (2 * σsq)) * Real.exp (-y^2 / 2) := by
    unfold bivariateGaussianPDF
    have h_expand : x^2 - 2*t*x*y + y^2 = u^2 + σsq * y^2 := by rw [hu_def, hσsq_def]; ring
    have h_σ_eq : Real.sqrt (1 - t^2) = Real.sqrt σsq := by rw [hσsq_def]
    have h_denom_eq : 2 * (1 - t^2) = 2 * σsq := by rw [hσsq_def]
    rw [h_σ_eq, h_expand, h_denom_eq]
    have h_exp_split : Real.exp (-(u^2 + σsq * y^2) / (2 * σsq)) =
        Real.exp (-u^2 / (2 * σsq)) * Real.exp (-y^2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hσsq_ne]
      ring
    rw [h_exp_split]
    ring
  -- Key bound: exp(-y²/2) ≤ exp(-cy²/2) since c ≤ 1
  have hc_le_one : c ≤ 1 := c_le_one_of_c_le_sigma t c hc_le
  have h_exp_y_mono : Real.exp (-y^2 / 2) ≤ Real.exp (-(c / 2) * y^2) :=
    exp_y_mono c y hc_le_one
  have ha : 0 < 1 / (2 * σsq) := by positivity
  have h_sq_bound := sq_mul_exp_neg_sq_le (1 / (2 * σsq)) ha u
  have h_lin_bound := abs_mul_exp_neg_sq_le (1 / (2 * σsq)) ha u
  have h_sq_simp : 1 / (1 / (2 * σsq) * Real.exp 1) = 2 * σsq / Real.exp 1 := by
    field_simp [ne_of_gt (Real.exp_pos 1), hσsq_ne]
  have h_lin_simp : 1 / Real.sqrt (2 * (1 / (2 * σsq)) * Real.exp 1) =
      Real.sqrt σsq / Real.sqrt (Real.exp 1) := by
    have h2 : 2 * (1 / (2 * σsq)) * Real.exp 1 = Real.exp 1 / σsq := by field_simp [hσsq_ne]
    rw [h2, Real.sqrt_div (le_of_lt (Real.exp_pos 1)), one_div, inv_div]
  rw [h_sq_simp] at h_sq_bound
  rw [h_lin_simp] at h_lin_bound
  have h_exp_nonneg : 0 ≤ Real.exp (-u^2 / (2 * σsq)) := Real.exp_nonneg _
  have h_exp_u_eq : Real.exp (-(1 / (2 * σsq)) * u^2) = Real.exp (-u^2 / (2 * σsq)) := by
    congr 1; field_simp [hσsq_ne]
  rw [h_exp_u_eq] at h_sq_bound h_lin_bound
  have hσsq_le_one : σsq ≤ 1 := sigma_sq_le_one t σsq hσsq_def
  have h_product_bound : Real.exp (-u^2 / (2 * σsq)) * (u^2 / σsq + |u| * |y| + 1) / σsq ≤
      (1 / c) * (2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1) :=
    exp_mul_poly_div_sigma_le σsq c u y hσsq_pos hσsq_le_one hc_pos hc_le
  have h_poly_bound : 2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1 ≤ 2 + 2 * y^2 :=
    poly_bound_le_quadratic y
  have h_f_nonneg : 0 ≤ bivariateGaussianPDF t x y := bivariateGaussianPDF_nonneg t x y
  have h_cross_abs : ‖(deriv (fun u => bivariateGaussianPDF t u y) x * (t * x - y) +
      bivariateGaussianPDF t x y * t) / σsq‖ =
      bivariateGaussianPDF t x y * |(t * y - x) * (t * x - y) / σsq + t| / σsq := by
    rw [norm_div]
    simp only [Real.norm_eq_abs, abs_of_pos hσsq_pos]
    congr 1
    rw [h_deriv_x]
    have h_eq : bivariateGaussianPDF t x y * (t * y - x) / σsq * (t * x - y) +
        bivariateGaussianPDF t x y * t =
        bivariateGaussianPDF t x y * ((t * y - x) * (t * x - y) / σsq + t) := by
      field_simp [hσsq_ne]
    rw [h_eq, abs_mul]
    rw [abs_of_nonneg h_f_nonneg]
  rw [h_cross_abs]
  calc bivariateGaussianPDF t x y * |(t * y - x) * (t * x - y) / σsq + t| / σsq
      ≤ bivariateGaussianPDF t x y * (u^2 / σsq + |u| * |y| + 1) / σsq := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos)
        apply mul_le_mul_of_nonneg_left h_factor_abs h_f_nonneg
    _ = (2 * Real.pi * Real.sqrt σsq)⁻¹ * Real.exp (-u^2 / (2 * σsq)) * Real.exp (-y^2 / 2) *
        (u^2 / σsq + |u| * |y| + 1) / σsq := by rw [h_pdf_factor]
    _ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * Real.exp (-u^2 / (2 * σsq)) * Real.exp (-(c/2) * y^2) *
        (u^2 / σsq + |u| * |y| + 1) / σsq := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ h_exp_y_mono (Real.exp_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ h_exp_nonneg
        have h_inv_mono : (2 * Real.pi * Real.sqrt σsq)⁻¹ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ :=
          inv_anti₀ (mul_pos h2π_pos h_sqrt_c_pos)
            (mul_le_mul_of_nonneg_left h_sqrt_le (le_of_lt h2π_pos))
        exact h_inv_mono
    _ = (2 * Real.pi * Real.sqrt c)⁻¹ * Real.exp (-(c/2) * y^2) *
        (Real.exp (-u^2 / (2 * σsq)) * (u^2 / σsq + |u| * |y| + 1) / σsq) := by ring
    _ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * Real.exp (-(c/2) * y^2) *
        ((1 / c) * (2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1)) := by
        apply mul_le_mul_of_nonneg_left h_product_bound (by positivity)
    _ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * Real.exp (-(c/2) * y^2) *
        ((1 / c) * (2 + 2 * y^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left h_poly_bound (by positivity)
    _ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * Real.exp (-(c/2) * y^2) *
        ((1 / c) * (2 + 2 * x^2 + 2 * y^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_x_sq_bound c x y hc_pos
    _ = (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2 + 2 * y^2) *
        Real.exp (-(c / 2) * y^2) := by ring

end Gaussian
