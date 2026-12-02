import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Density.PDFProperties
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Elementary inequalities for the x-derivative bounds

Arithmetic, exponential and coefficient inequalities used in
`Gaussian.Bivariate.Density.XDerivativeBounds`, mostly about a correlation `t` within `ε` of
`ρ ∈ (0, 1)` and the constant `boundCoeff = (1-ρ²)⁻¹ (10 + 10(|b|+1)²)` of the domination
bound `deriv_x_bivariateGaussianPDF_norm_bound`.
-/

/-! ### Basic arithmetic helpers -/

/-- Sum bound from absolute values: `|t + ρ| < 2` when `|t| < 1` and `|ρ| < 1`. -/
lemma abs_add_lt_two {t ρ : ℝ} (ht : |t| < 1) (hρ : |ρ| < 1) : |t + ρ| < 2 :=
  calc |t + ρ| ≤ |t| + |ρ| := abs_add_le t ρ
    _ < 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- Square difference bound: `|t² - ρ²| < 2ε` when `|t - ρ| < ε` and `|t + ρ| < 2`. -/
lemma sq_diff_lt_two_eps {t ρ ε : ℝ} (ht_diff : |t - ρ| < ε) (h_sum : |t + ρ| < 2) :
    |t^2 - ρ^2| < 2 * ε := by
  have h_factor : t^2 - ρ^2 = (t - ρ) * (t + ρ) := by ring
  calc |t^2 - ρ^2| = |(t - ρ) * (t + ρ)| := by rw [h_factor]
    _ = |t - ρ| * |t + ρ| := abs_mul _ _
    _ < ε * 2 := by nlinarith [abs_nonneg (t - ρ), abs_nonneg (t + ρ)]
    _ = 2 * ε := by ring

/-- If `|t² - ρ²| < 2ε` and `2ε ≤ (1-ρ²)/2`, then `t² < ρ² + (1-ρ²)/2`. -/
lemma t_sq_upper_bound {t ρ ε : ℝ} (h_sq_diff : |t^2 - ρ^2| < 2 * ε) (h_eps : 2 * ε ≤ (1 - ρ^2) / 2) :
    t^2 < ρ^2 + (1 - ρ^2) / 2 := by
  have h1 : t^2 - ρ^2 < 2 * ε := (abs_lt.mp h_sq_diff).2
  linarith

/-- If `t² < ρ² + (1-ρ²)/2`, then `1 - t² > (1-ρ²)/2`. -/
lemma variance_lower_bound_algebra {ρ t : ℝ} (h : t^2 < ρ^2 + (1 - ρ^2) / 2) :
    1 - t^2 > (1 - ρ^2) / 2 := by
  have h_eq : 1 - (ρ^2 + (1 - ρ^2) / 2) = (1 - ρ^2) / 2 := by ring
  linarith

/-! ### Inverse variance bounds -/

/-- Inverse variance bound: (1-t²)⁻¹ ≤ 2/(1-ρ²) when 1-t² ≥ (1-ρ²)/2. -/
lemma inv_variance_bound {ρ t : ℝ} (hσsq_pos : 0 < 1 - ρ^2) (h_var : 1 - t^2 ≥ (1 - ρ^2) / 2) :
    (1 - t^2)⁻¹ ≤ 2 / (1 - ρ^2) := by
  have h_half_pos : 0 < (1 - ρ^2) / 2 := by linarith
  have h1 : (1 - t^2)⁻¹ ≤ ((1 - ρ^2) / 2)⁻¹ := inv_anti₀ h_half_pos h_var
  calc (1 - t^2)⁻¹ ≤ ((1 - ρ^2) / 2)⁻¹ := h1
    _ = 2 / (1 - ρ^2) := by rw [inv_div]

/-! ### Square bounds for large |x| -/

/-- tb bound: |t * b| ≤ |b| when |t| < 1. -/
lemma abs_t_mul_b_le_abs_b {t b : ℝ} (ht : |t| < 1) : |t * b| ≤ |b| :=
  calc |t * b| = |t| * |b| := abs_mul _ _
    _ ≤ 1 * |b| := by nlinarith [abs_nonneg t, abs_nonneg b]
    _ = |b| := by ring

/-- Lower bound on |x - t*b|: |x - t*b| ≥ |x| - |b| when |t| < 1. -/
lemma abs_x_sub_tb_lower {t b x : ℝ} (ht : |t| < 1) : |x - t * b| ≥ |x| - |b| := by
  have h_rev : |x| - |t * b| ≤ |x - t * b| := abs_sub_abs_le_abs_sub _ _
  have h_tb_le_b : |t * b| ≤ |b| := abs_t_mul_b_le_abs_b ht
  linarith

/-- Arithmetic: |b| < |x|/2 - 1 when |x| > 2|b| + 2. -/
lemma abs_b_lt_half_x_minus_one {b x : ℝ} (h : |x| > 2 * |b| + 2) : |b| < |x| / 2 - 1 := by
  linarith

/-- Arithmetic: |x| - |b| > |x|/2 when |b| < |x|/2 - 1. -/
lemma abs_x_sub_b_gt_half {b x : ℝ} (h : |b| < |x| / 2 - 1) : |x| - |b| > |x| / 2 := by
  linarith

/-- Transitivity `a ≥ b → b > c → a > c`, used for `|x - tb| > |x|/2`. -/
lemma abs_x_sub_tb_gt_half {a b c : ℝ} (h1 : a ≥ b) (h2 : b > c) : a > c := by
  linarith

/-- `a > b → a ≥ b`, used for `|x - tb| ≥ |x|/2`. -/
lemma abs_ge_of_gt {a b : ℝ} (h : a > b) : a ≥ b := by
  linarith

/-- If `0 ≤ y ≤ x`, then `-x ≤ y`. -/
lemma neg_abs_le_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (hge : x ≥ y) : -x ≤ y := by
  linarith

/-- Square bound: (x - t*b)² ≥ x²/4 when |x| > 2|b| + 2 and |t| < 1. -/
lemma x_sub_tb_sq_ge_quarter_x_sq {t b x : ℝ} (ht : |t| < 1) (h_x_big : |x| > 2 * |b| + 2) :
    (x - t * b)^2 ≥ x^2 / 4 := by
  have h1 : |b| < |x| / 2 - 1 := abs_b_lt_half_x_minus_one h_x_big
  have h_tb_lower : |x - t * b| ≥ |x| - |b| := abs_x_sub_tb_lower ht
  have h2 : |x| - |b| > |x| / 2 := abs_x_sub_b_gt_half h1
  have h3 : |x - t * b| > |x| / 2 := abs_x_sub_tb_gt_half h_tb_lower h2
  have h_sq_eq : (|x| / 2)^2 = x^2 / 4 := by
    calc (|x| / 2)^2 = |x|^2 / 4 := by ring
      _ = x^2 / 4 := by rw [sq_abs]
  have h_abs_ge : |x - t * b| ≥ |x| / 2 := abs_ge_of_gt h3
  have h_nonneg2 : 0 ≤ |x| / 2 := by positivity
  have h_sq_ge : |x - t * b|^2 ≥ (|x| / 2)^2 := sq_le_sq' (neg_abs_le_of_nonneg h_nonneg2 h_abs_ge) h_abs_ge
  calc (x - t * b)^2 = |x - t * b|^2 := (sq_abs _).symm
    _ ≥ (|x| / 2)^2 := h_sq_ge
    _ = x^2 / 4 := h_sq_eq

/-- z² bound: (x-tb)²/(1-t²) ≥ x²/4 when (x-tb)² ≥ x²/4 and 0 < 1-t² ≤ 1. -/
lemma z_sq_ge_quarter_x_sq {t b x : ℝ} (hσsq_t : 0 < 1 - t^2)
    (h_x_sq : (x - t * b)^2 ≥ x^2 / 4) : (x - t * b)^2 / (1 - t^2) ≥ x^2 / 4 := by
  have h1 : 1 - t^2 ≤ 1 := one_sub_sq_le_one t
  have h2 : x^2 / 4 ≤ x^2 / 4 / (1 - t^2) := by
    rw [le_div_iff₀ hσsq_t]
    nlinarith [sq_nonneg x]
  calc (x - t * b)^2 / (1 - t^2)
      ≥ (x^2 / 4) / (1 - t^2) := div_le_div_of_nonneg_right h_x_sq (le_of_lt hσsq_t)
    _ ≥ x^2 / 4 := h2

/-! ### Coefficient bounds -/

/-- `10 + 10(|b|+1)² ≥ 10`. -/
lemma poly_coeff_ge_ten' (b : ℝ) : 10 + 10 * (|b| + 1)^2 ≥ (10 : ℝ) := by
  have : 0 ≤ (|b| + 1)^2 := sq_nonneg (|b| + 1)
  nlinarith

/-- Arithmetic: ρ + ε ≤ (1 + ρ)/2 when ε ≤ (1 - ρ)/2. -/
lemma rho_eps_le_half_sum {ρ ε : ℝ} (hε_le : ε ≤ (1 - ρ) / 2) : ρ + ε ≤ (1 + ρ) / 2 := by
  linarith

/-- `-((1+ρ)/2) ≤ ρ + ε` for `ρ, ε > 0`. -/
lemma sq_le_sq'_lower {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - ρ) / 2) :
    -((1 + ρ) / 2) ≤ ρ + ε := by
  nlinarith

/-- `ρ + ε ≤ (1+ρ)/2` when `ε ≤ (1-ρ)/2`. -/
lemma sq_le_sq'_upper {ρ ε : ℝ} (hε_le : ε ≤ (1 - ρ) / 2) :
    ρ + ε ≤ (1 + ρ) / 2 := by
  nlinarith

/-- If `(ρ+ε)² ≤ ((1+ρ)/2)²`, then `1 - (ρ+ε)² ≥ 1 - ((1+ρ)/2)²`. -/
lemma one_sub_sq_ge_from_sq_bound {ρ ε : ℝ} (h : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2) :
    1 - (ρ + ε)^2 ≥ 1 - ((1 + ρ) / 2)^2 := by
  linarith

/-- Arithmetic: (1-ρ)(3+ρ) ≥ (1-ρ)(1+ρ) when ρ ≤ 1. -/
lemma factor_ge_product {ρ : ℝ} (hρ : ρ ≤ 1) : (1 - ρ) * (3 + ρ) ≥ (1 - ρ) * (1 + ρ) := by
  have h1 : (1 - ρ) * (3 + ρ) - (1 - ρ) * (1 + ρ) = 2 * (1 - ρ) := by ring
  have h2 : 2 * (1 - ρ) ≥ 0 := by linarith
  linarith

/-- If `(1-ρ)(3+ρ) ≥ (1-ρ)(1+ρ)`, then `(1-ρ)(3+ρ)/4 ≥ (1-ρ²)/4`. -/
lemma div_bound_coeff {ρ : ℝ} (h_factor_ge : (1 - ρ) * (3 + ρ) ≥ (1 - ρ) * (1 + ρ)) :
    (1 - ρ) * (3 + ρ) / 4 ≥ (1 - ρ^2) / 4 := by
  have h_eq : (1 - ρ) * (1 + ρ) = 1 - ρ^2 := by ring
  apply div_le_div_of_nonneg_right _ (by linarith : (0:ℝ) ≤ 4)
  linarith

/-- If `0 ≤ 1 - ρ²`, `1 - (ρ+ε)² ≥ 1 - ((1+ρ)/2)²` and `(1-ρ)(3+ρ)/4 ≥ (1-ρ²)/4`, then
`10(1 - (ρ+ε)²) ≥ 1 - ρ²`. -/
lemma key_ineq_nlinarith {ρ ε : ℝ}
    (hσsq_nonneg : 0 ≤ 1 - ρ^2)
    (h_one_minus : 1 - (ρ + ε)^2 ≥ 1 - ((1 + ρ) / 2)^2)
    (h_lower : (1 - ρ) * (3 + ρ) / 4 ≥ (1 - ρ^2) / 4) :
    10 * (1 - (ρ + ε)^2) ≥ 1 - ρ^2 := by
  have h1 : 1 - (ρ + ε)^2 ≥ (1 - ρ^2) / 4 := by linarith
  nlinarith [hσsq_nonneg, h1]

/-- Transitivity `a ≥ b → b ≥ 1 → a ≥ 1`. -/
lemma boundCoeff_final_linarith {a b : ℝ} (h_ratio : a ≥ b) (h_final : b ≥ 1) : a ≥ 1 := by
  linarith

/-- For `0 < ρ`, `0 < ε ≤ (1-ρ)/2`: `boundCoeff · u ≥ 1`, where
`boundCoeff = (1-ρ²)⁻¹ (10 + 10(|b|+1)²)` and `u = 1-(ρ+ε)²`. -/
lemma boundCoeff_times_u_ge_one {ρ ε b : ℝ}
    (hρ : 0 < ρ) (hσsq_pos : 0 < 1 - ρ^2)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - ρ) / 2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) ≥ 1 := by
  have h_poly_ge : 10 + 10 * (|b| + 1)^2 ≥ (10 : ℝ) := poly_coeff_ge_ten' b
  have h_ratio : (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) ≥
      (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hσsq_min)
    apply mul_le_mul_of_nonneg_left h_poly_ge (by positivity)
  have hρ1 : ρ < 1 := by nlinarith [sq_nonneg ρ, hσsq_pos]
  have h_key_ineq : 10 * (1 - (ρ + ε)^2) ≥ 1 - ρ^2 := by
    have h_ρε_bound : ρ + ε ≤ (1 + ρ) / 2 := rho_eps_le_half_sum hε_le
    have h_sq_bound : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 :=
      sq_le_sq' (sq_le_sq'_lower hρ hε_pos hε_le) (sq_le_sq'_upper hε_le)
    have h_one_minus : 1 - (ρ + ε)^2 ≥ 1 - ((1 + ρ) / 2)^2 := one_sub_sq_ge_from_sq_bound h_sq_bound
    have h_factor_ge : (1 - ρ) * (3 + ρ) ≥ (1 - ρ) * (1 + ρ) := factor_ge_product (le_of_lt hρ1)
    have h_lower : (1 - ρ) * (3 + ρ) / 4 ≥ (1 - ρ^2) / 4 := div_bound_coeff h_factor_ge
    exact key_ineq_nlinarith (le_of_lt hσsq_pos) h_one_minus h_lower
  have h_final : (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) ≥ 1 := by
    calc (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) = 10 * (1 - (ρ + ε)^2) / (1 - ρ^2) := by ring
      _ ≥ (1 - ρ^2) / (1 - ρ^2) := div_le_div_of_nonneg_right h_key_ineq (le_of_lt hσsq_pos)
      _ = 1 := by field_simp
  exact boundCoeff_final_linarith h_ratio h_final

/-- Arithmetic: 2 * (1 + ρ) ≤ 3 + ρ when ρ ≤ 1. -/
lemma two_one_plus_rho_le {ρ : ℝ} (hρ : ρ ≤ 1) : 2 * (1 + ρ) ≤ 3 + ρ := by
  linarith

/-- Arithmetic: 1 - (ρ+ε)² ≥ (1-ρ)(3+ρ)/4 from square bound. -/
lemma u_ge_factor_from_sq_bound {ρ ε : ℝ} (h_sq_bound : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2) :
    1 - (ρ + ε)^2 ≥ (1 - ρ) * (3 + ρ) / 4 := by
  have h_expand : 1 - ((1 + ρ) / 2)^2 = (1 - ρ) * (3 + ρ) / 4 := by field_simp; ring
  linarith

/-- `0 < 1 - ρ` when `0 < 1 - ρ²` and `ρ > 0`. -/
lemma one_minus_rho_pos_of_sigma {ρ : ℝ} (hσsq_pos : 0 < 1 - ρ^2) (hρ : 0 < ρ) : 0 < 1 - ρ := by
  nlinarith [sq_nonneg ρ]

/-- Arithmetic: 0 < 1 + ρ from ρ > 0. -/
lemma one_plus_rho_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < 1 + ρ := by
  linarith

/-- Arithmetic: 0 < 4 * (1 + ρ) from ρ > 0. -/
lemma four_one_plus_rho_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < 4 * (1 + ρ) := by
  linarith

/-- Arithmetic: (3 + ρ) ≥ 2 * (1 + ρ) when ρ ≤ 1. -/
lemma three_plus_rho_ge_two_one_plus {ρ : ℝ} (hρ : ρ ≤ 1) : (3 + ρ) ≥ 2 * (1 + ρ) := by
  linarith

/-- Arithmetic: 20 * (1 + ρ) ≤ 10 * (3 + ρ). -/
lemma twenty_one_plus_le_ten_three_plus {ρ : ℝ} (h2 : (3 + ρ) ≥ 2 * (1 + ρ)) :
    20 * (1 + ρ) ≤ 10 * (3 + ρ) := by
  linarith

/-- For `0 < ρ`, `0 < ε ≤ (1-ρ)/2`: `boundCoeff · u ≥ 5`, where
`boundCoeff = (1-ρ²)⁻¹ (10 + 10(|b|+1)²)` and `u = 1-(ρ+ε)²`. -/
lemma boundCoeff_times_u_ge_five {ρ ε b : ℝ}
    (hρ : 0 < ρ) (hσsq_pos : 0 < 1 - ρ^2)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - ρ) / 2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) ≥ 5 := by
  have hρ1 : ρ < 1 := by nlinarith [sq_nonneg ρ, hσsq_pos]
  have h_poly_ge : 10 + 10 * (|b| + 1)^2 ≥ (10 : ℝ) := poly_coeff_ge_ten' b
  have h_ratio_ge_2 : (3 + ρ) / (1 + ρ) ≥ 2 := by
    rw [ge_iff_le, le_div_iff₀ (one_plus_rho_pos hρ)]
    exact two_one_plus_rho_le (le_of_lt hρ1)
  have h_ρε_bound : ρ + ε ≤ (1 + ρ) / 2 := rho_eps_le_half_sum hε_le
  have h_sq_bound : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 :=
    sq_le_sq' (sq_le_sq'_lower hρ hε_pos hε_le) (sq_le_sq'_upper hε_le)
  have h_u_ge : 1 - (ρ + ε)^2 ≥ (1 - ρ) * (3 + ρ) / 4 := u_ge_factor_from_sq_bound h_sq_bound
  have h_one_minus_rho_pos : 0 < 1 - ρ := one_minus_rho_pos_of_sigma hσsq_pos hρ
  have h_one_plus_rho_pos : 0 < 1 + ρ := one_plus_rho_pos hρ
  have h_factor : 1 - ρ^2 = (1 - ρ) * (1 + ρ) := by ring
  calc (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2)
      ≥ (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hσsq_min)
        apply mul_le_mul_of_nonneg_left h_poly_ge (by positivity)
    _ ≥ (1 - ρ^2)⁻¹ * 10 * ((1 - ρ) * (3 + ρ) / 4) := by
        apply mul_le_mul_of_nonneg_left h_u_ge (by positivity)
    _ = 10 * (3 + ρ) / (4 * (1 + ρ)) := by rw [h_factor]; field_simp
    _ ≥ 5 := by
        have h_denom_pos : 0 < 4 * (1 + ρ) := four_one_plus_rho_pos hρ
        rw [ge_iff_le, le_div_iff₀ h_denom_pos]
        have h2 : (3 + ρ) ≥ 2 * (1 + ρ) := three_plus_rho_ge_two_one_plus (le_of_lt hρ1)
        calc 5 * (4 * (1 + ρ)) = 20 * (1 + ρ) := by ring
          _ ≤ 10 * (3 + ρ) := twenty_one_plus_le_ten_three_plus h2

/-! ### Exp manipulation helpers -/

/-- `exp(-z/2) = exp(-z/4) · exp(-z/4)` (applied with `z` a square). -/
lemma exp_neg_half_sq_split (z : ℝ) :
    Real.exp (-z / 2) = Real.exp (-z / 4) * Real.exp (-z / 4) := by
  rw [← Real.exp_add]; congr 1; ring

/-- If `z ≥ x²/4`, then `exp(-z/4) ≤ exp(-x²/16)`. -/
lemma exp_neg_quarter_z_le {z x : ℝ} (hz : z ≥ x^2 / 4) :
    Real.exp (-(1/4) * z) ≤ Real.exp (-x^2 / 16) := by
  apply Real.exp_le_exp.mpr
  nlinarith

/-- `exp(-x²/16) ≤ exp(-x²/32)`. -/
lemma exp_neg_16_le_32 (x : ℝ) : Real.exp (-x^2 / 16) ≤ Real.exp (-x^2 / 32) := by
  apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg x]

/-! ### Quadratic completion helpers -/

/-- Quadratic completion: x² - 2txb + b² = (x-tb)² + (1-t²)b². -/
lemma quadratic_completion_xtb (x t b : ℝ) :
    x^2 - 2 * t * x * b + b^2 = (x - t*b)^2 + (1 - t^2) * b^2 := by ring

/-- For `0 < 1 - t²`,
`exp(-((x-tb)² + (1-t²)b²)/(2(1-t²))) = exp(-(x-tb)²/(2(1-t²))) · exp(-b²/2)`. -/
lemma exp_quadratic_split (x t b : ℝ) (hσsq_t : 0 < 1 - t^2) :
    Real.exp (-((x - t*b)^2 + (1 - t^2) * b^2) / (2 * (1 - t^2))) =
    Real.exp (-(x - t*b)^2 / (2 * (1 - t^2))) * Real.exp (-b^2/2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-! ### boundCoeff is positive -/

/-- `boundCoeff = (1-ρ²)⁻¹ (10 + 10(|b|+1)²) > 0` when `0 < 1 - ρ²`. -/
lemma boundCoeff_pos {ρ b : ℝ} (hσsq_pos : 0 < 1 - ρ^2) :
    0 < (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) := by
  apply mul_pos (by positivity) (poly_coeff_pos b)

/-- boundCoeff ≥ 2/(1-ρ²) since 10 + 10*(|b|+1)² ≥ 10 ≥ 2. -/
lemma boundCoeff_ge_two_div {ρ b : ℝ} (hσsq_pos : 0 < 1 - ρ^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) ≥ 2 / (1 - ρ^2) := by
  have h1 : 10 + 10 * (|b| + 1)^2 ≥ 10 := poly_coeff_ge_ten' b
  calc (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2)
      ≥ (1 - ρ^2)⁻¹ * 10 := by apply mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≥ (1 - ρ^2)⁻¹ * 2 := by apply mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ) ≤ 10) (by positivity)
    _ = 2 / (1 - ρ^2) := by rw [mul_comm, div_eq_mul_inv]

/-! ### Ball membership helpers -/

/-- t is positive when t ∈ ball(ρ, ε) with ε ≤ ρ/2 and ρ > 0. -/
lemma t_pos_of_ball {ρ t ε : ℝ} (_hρ : 0 < ρ) (hε_le : ε ≤ ρ / 2) (ht : t ∈ Metric.ball ρ ε) :
    0 < t := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  linarith [ht.1, hε_le]

/-- `ρ < 1` when `0 < ε ≤ (1-ρ)/2`. -/
lemma rho_lt_one_of_eps_bound {ρ ε : ℝ} (hε_le : ε ≤ (1 - ρ) / 2) (hε_pos : 0 < ε) : ρ < 1 := by
  linarith

/-- `ρ + ε < 1` when `0 < ε ≤ (1-ρ)/2`. -/
lemma rho_eps_lt_one {ρ ε : ℝ} (hε_le : ε ≤ (1 - ρ) / 2) (hε_pos : 0 < ε) : ρ + ε < 1 := by
  linarith

/-- `-1 < ρ + ε` for `ρ, ε > 0`. -/
lemma neg_one_lt_rho_eps {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε) : -1 < ρ + ε := by
  linarith

/-- `1 - (ρ+ε)² > 0` when `0 < ρ` and `0 < ε ≤ (1-ρ)/2`. -/
lemma one_sub_sq_rho_eps_pos {ρ ε : ℝ} (hρ : 0 < ρ) (hε_le : ε ≤ (1 - ρ) / 2) (hε_pos : 0 < ε) :
    0 < 1 - (ρ + ε)^2 := by
  have hρ1 : ρ < 1 := rho_lt_one_of_eps_bound hε_le hε_pos
  have hρε_lt : ρ + ε < 1 := rho_eps_lt_one hε_le hε_pos
  have hρε_gt_neg1 : -1 < ρ + ε := neg_one_lt_rho_eps hρ hε_pos
  exact one_sub_sq_pos_of_abs_lt_one (ρ + ε) (abs_lt.mpr ⟨hρε_gt_neg1, hρε_lt⟩)

/-- `t² < (ρ+ε)²` when `0 < t < ρ + ε`. -/
lemma t_sq_lt_rho_eps_sq {t ρ ε : ℝ} (ht_pos : 0 < t) (ht_upper : t < ρ + ε) :
    t^2 < (ρ + ε)^2 := by
  nlinarith

/-- `1 - (ρ+ε)² ≤ 1 - t²` when `t² < (ρ+ε)²`. -/
lemma variance_comparison_from_sq {ρ ε t : ℝ} (ht_sq : t^2 < (ρ + ε)^2) :
    1 - (ρ + ε)^2 ≤ 1 - t^2 := by
  linarith

/-- Variance comparison: 1 - (ρ+ε)² ≤ 1 - t² when t < ρ + ε and t > 0. -/
lemma variance_comparison {ρ t ε : ℝ} (ht_pos : 0 < t) (ht_upper : t < ρ + ε) :
    1 - (ρ + ε)^2 ≤ 1 - t^2 := by
  have ht_sq : t^2 < (ρ + ε)^2 := t_sq_lt_rho_eps_sq ht_pos ht_upper
  exact variance_comparison_from_sq ht_sq

/-! ### Bounds on `1 - (ρ+ε)²` for `large_x_coefficient_bound` -/

/-- When ε ≤ (1 - ρ)/2, we have ρ + ε ≤ (1 + ρ)/2. -/
lemma rho_eps_sum_le_half_one_plus_rho {ρ ε : ℝ} (hε_le : ε ≤ (1 - ρ) / 2) :
    ρ + ε ≤ (1 + ρ) / 2 := by linarith

/-- `-((1+ρ)/2) ≤ ρ + ε` for `ρ, ε > 0`; the lower half of `sq_rho_eps_le_sq_half`. -/
lemma sq_rho_eps_lower {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε) (h_bound : ρ + ε ≤ (1 + ρ) / 2) :
    -((1 + ρ) / 2) ≤ ρ + ε := by
  nlinarith

/-- `ρ + ε ≤ (1+ρ)/2` (restating the hypothesis); the upper half of `sq_rho_eps_le_sq_half`. -/
lemma sq_rho_eps_upper {ρ ε : ℝ} (h_bound : ρ + ε ≤ (1 + ρ) / 2) :
    ρ + ε ≤ (1 + ρ) / 2 := h_bound

lemma sq_rho_eps_le_sq_half {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 := by
  have h_bound : ρ + ε ≤ (1 + ρ) / 2 := rho_eps_sum_le_half_one_plus_rho hε_le
  exact sq_le_sq' (sq_rho_eps_lower hρ hε_pos h_bound) (sq_rho_eps_upper h_bound)

/-- Lower bound: 1 - (ρ + ε)² ≥ (1 - ρ)(3 + ρ)/4 when ε ≤ (1 - ρ)/2. -/
lemma one_sub_sq_rho_eps_ge_factor {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) : 1 - (ρ + ε)^2 ≥ (1 - ρ) * (3 + ρ) / 4 := by
  have h_sq_bound := sq_rho_eps_le_sq_half hρ hε_pos hε_le
  have h_expand : 1 - ((1 + ρ) / 2)^2 = (1 - ρ) * (3 + ρ) / 4 := by field_simp; ring
  linarith

/-- `1 - (ρ + ε)² ≥ 3(1 - ρ)/4` when `0 < ρ` and `0 < ε ≤ (1 - ρ)/2`. -/
lemma one_sub_sq_rho_eps_ge_simplified {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) : 1 - (ρ + ε)^2 ≥ 3 * (1 - ρ) / 4 := by
  have h_factor := one_sub_sq_rho_eps_ge_factor hρ hε_pos hε_le
  have h3 : (3 + ρ) ≥ 3 := by linarith
  calc 1 - (ρ + ε)^2 ≥ (1 - ρ) * (3 + ρ) / 4 := h_factor
    _ ≥ (1 - ρ) * 3 / 4 := by nlinarith
    _ = 3 * (1 - ρ) / 4 := by ring

/-- Ratio bound: (3 + ρ)/(1 + ρ) ≥ 2 for ρ < 1. -/
lemma ratio_three_plus_rho_ge_two {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : (3 + ρ) / (1 + ρ) ≥ 2 := by
  rw [ge_iff_le, le_div_iff₀ (by linarith : 0 < 1 + ρ)]
  nlinarith

/-- 10(1 - (ρ + ε)²) ≥ 1 - ρ² when ε ≤ (1 - ρ)/2. -/
lemma ten_times_u_ge_one_sub_sq {ρ ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) : 10 * (1 - (ρ + ε)^2) ≥ 1 - ρ^2 := by
  have h_u_ge := one_sub_sq_rho_eps_ge_factor hρ hε_pos hε_le
  have h8 : 1 - ρ^2 = (1 - ρ) * (1 + ρ) := by ring
  have h9 : 10 * ((1 - ρ) * (3 + ρ) / 4) = 5 * (1 - ρ) * (3 + ρ) / 2 := by ring
  have h10 : 5 * (1 - ρ) * (3 + ρ) / 2 ≥ (1 - ρ) * (1 + ρ) := by nlinarith
  linarith

/-- When `1 - ρ ≥ 1/300` and `0 < ε ≤ (1 - ρ)/2`, `1 - (ρ + ε)² ≥ 1/400`. -/
lemma u_ge_one_over_four_hundred {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) (hρ_bound : 1 - ρ ≥ 1 / 300) : 1 - (ρ + ε)^2 ≥ 1 / 400 := by
  have h_ge_simplified := one_sub_sq_rho_eps_ge_simplified hρ hε_pos hε_le
  calc 1 - (ρ + ε)^2 ≥ 3 * (1 - ρ) / 4 := h_ge_simplified
    _ ≥ 3 * (1 / 300) / 4 := by nlinarith
    _ = 1 / 400 := by norm_num

/-- `√(1 - (ρ + ε)²) ≥ 1/20` when `1 - ρ ≥ 1/300` and `0 < ε ≤ (1 - ρ)/2`. -/
lemma sqrt_u_ge_one_over_twenty {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) (hρ_bound : 1 - ρ ≥ 1 / 300) :
    Real.sqrt (1 - (ρ + ε)^2) ≥ 1 / 20 := by
  have h_u_ge := u_ge_one_over_four_hundred hρ hε_pos hε_le hρ_bound
  have h1 : Real.sqrt (1 / 400) = 1 / 20 := by
    have : (1 / 20 : ℝ)^2 = 1 / 400 := by norm_num
    rw [← this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
  calc Real.sqrt (1 - (ρ + ε)^2) ≥ Real.sqrt (1 / 400) := Real.sqrt_le_sqrt h_u_ge
    _ = 1 / 20 := h1

/-- `(2π)⁻¹ · (3/2) ≤ 5√u` when `√u ≥ 1/20`. -/
lemma two_pi_inv_three_halves_le_five_sqrt {u : ℝ}
    (h_sqrt_ge : Real.sqrt u ≥ 1 / 20) :
    (2 * Real.pi)⁻¹ * (3 / 2) ≤ 5 * Real.sqrt u := by
  have h_pi_bound : (2 * Real.pi)⁻¹ * (3 / 2) < 1 / 4 := by
    have hp : Real.pi > 3 := Real.pi_gt_three
    have h_4pi_gt_12 : 4 * Real.pi > 12 := four_pi_gt_twelve
    calc (2 * Real.pi)⁻¹ * (3 / 2) = 3 / (4 * Real.pi) := by ring
      _ < 3 / 12 := by
          apply div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) (by norm_num) h_4pi_gt_12
      _ = 1 / 4 := by norm_num
  calc (2 * Real.pi)⁻¹ * (3 / 2)
      ≤ 1 / 4 := le_of_lt h_pi_bound
    _ = 5 * (1 / 20) := by norm_num
    _ ≤ 5 * Real.sqrt u := by apply mul_le_mul_of_nonneg_left h_sqrt_ge (by norm_num)

/-! ### Bounds on `boundCoeff` for `large_x_coefficient_bound` -/

/-- `ρ < 1` when `0 < 1 - ρ²` and `ρ > 0`. -/
lemma rho_lt_one_of_sigma_pos {ρ : ℝ} (hσsq_pos : 0 < 1 - ρ^2) (hρ : 0 < ρ) : ρ < 1 := by
  nlinarith [sq_nonneg ρ]

/-- For `0 < ρ`, `0 < ε ≤ (1-ρ)/2`: `(1-ρ²)⁻¹ (10 + 10(|b|+1)²) · (1 - (ρ+ε)²) ≥ 1`. -/
lemma boundCoeff_times_u_ge_one' {ρ ε b : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) ≥ 1 := by
  have h_poly_ge : 10 + 10 * (|b| + 1)^2 ≥ (10 : ℝ) := poly_coeff_ge_ten b
  have hρ1 : ρ < 1 := rho_lt_one_of_sigma_pos hσsq_pos hρ
  have h_key_ineq : 10 * (1 - (ρ + ε)^2) ≥ 1 - ρ^2 := ten_times_u_ge_one_sub_sq hρ hρ1 hε_pos hε_le
  have h_ratio : (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) ≥
      (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hσsq_min)
    apply mul_le_mul_of_nonneg_left h_poly_ge (by positivity)
  have h_final : (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) ≥ 1 := by
    calc (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) = 10 * (1 - (ρ + ε)^2) / (1 - ρ^2) := by ring
      _ ≥ (1 - ρ^2) / (1 - ρ^2) := by
          apply div_le_div_of_nonneg_right h_key_ineq (le_of_lt hσsq_pos)
      _ = 1 := by field_simp
  exact boundCoeff_final_linarith h_ratio h_final

/-- For `0 < ρ`, `0 < ε ≤ (1-ρ)/2`: `(1-ρ²)⁻¹ (10 + 10(|b|+1)²) · (1 - (ρ+ε)²) ≥ 5`. -/
lemma boundCoeff_times_u_ge_five' {ρ ε b : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) ≥ 5 := by
  have hρ1 : ρ < 1 := rho_lt_one_of_sigma_pos hσsq_pos hρ
  have h_poly_ge : 10 + 10 * (|b| + 1)^2 ≥ (10 : ℝ) := poly_coeff_ge_ten b
  have h_ratio_ge_2 : (3 + ρ) / (1 + ρ) ≥ 2 := ratio_three_plus_rho_ge_two hρ hρ1
  have h_u_ge : 1 - (ρ + ε)^2 ≥ (1 - ρ) * (3 + ρ) / 4 := one_sub_sq_rho_eps_ge_factor hρ hε_pos hε_le
  have h_one_minus_rho_pos : 0 < 1 - ρ := one_minus_rho_pos_of_sigma hσsq_pos hρ
  have h_one_plus_rho_pos : 0 < 1 + ρ := one_plus_rho_pos hρ
  have h_factor : 1 - ρ^2 = (1 - ρ) * (1 + ρ) := by ring
  calc (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2)
      ≥ (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hσsq_min)
        apply mul_le_mul_of_nonneg_left h_poly_ge (by positivity)
    _ ≥ (1 - ρ^2)⁻¹ * 10 * ((1 - ρ) * (3 + ρ) / 4) := by
        apply mul_le_mul_of_nonneg_left h_u_ge (by positivity)
    _ = 10 * (3 + ρ) / (4 * (1 + ρ)) := by rw [h_factor]; field_simp
    _ ≥ 5 := by
        have h_denom_pos : 0 < 4 * (1 + ρ) := four_one_plus_rho_pos hρ
        rw [ge_iff_le, le_div_iff₀ h_denom_pos]
        have h2 : (3 + ρ) ≥ 2 * (1 + ρ) := three_plus_rho_ge_two_one_plus (le_of_lt hρ1)
        calc 5 * (4 * (1 + ρ)) = 20 * (1 + ρ) := by ring
          _ ≤ 10 * (3 + ρ) := twenty_one_plus_le_ten_three_plus h2

/-! ### Elementary steps for `deriv_x_bivariateGaussianPDF_norm_bound` -/

/-- `t > 0` when `ρ - ε < t`, `ε ≤ ρ/2` and `ρ > 0`. -/
lemma t_pos_of_ball_linarith {ρ t ε : ℝ} (hρ : 0 < ρ) (ht_lower : -ε + ρ < t) (hε_le : ε ≤ ρ / 2) : 0 < t := by
  linarith

/-- Denominator positivity: 2 * (1 - t²) > 0 when 0 < 1 - t². -/
lemma two_times_one_sub_sq_pos {t : ℝ} (hσsq_t : 0 < 1 - t^2) : 0 < 2 * (1 - t^2) := by
  linarith

/-- `-a - b²/2 ≤ 0 - b²/2` when `a ≥ 0`. -/
lemma exp_bound_step {a b : ℝ} (ha : a ≥ 0) : -a + (-b^2/2) ≤ 0 - b^2/2 := by
  linarith

/-- `ρ + ε < 1` when `0 < ε ≤ (1 - ρ)/2`. -/
lemma rho_plus_eps_lt_one' {ρ ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - ρ) / 2) : ρ + ε < 1 := by
  linarith

/-- `1 - (ρ + ε)² > 0` when `ρ, ε > 0` and `ρ + ε < 1`. -/
lemma one_sub_sq_rho_eps_pos_nlinarith {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε) (hρε_lt : ρ + ε < 1) :
    0 < 1 - (ρ + ε)^2 := by
  have h_neg : -1 < ρ + ε := by linarith
  nlinarith [sq_nonneg (ρ + ε)]

/-- `t < ρ + ε` from `t - ρ < ε`. -/
lemma t_lt_rho_plus_eps {t ρ ε : ℝ} (ht_abs_bound : t - ρ < ε) : t < ρ + ε := by
  linarith

/-- t² < (ρ + ε)² when 0 < t and t < ρ + ε. -/
lemma t_sq_lt_rho_eps_sq_nlinarith {t ρ ε : ℝ} (ht_pos : 0 < t) (ht_upper : t < ρ + ε) :
    t^2 < (ρ + ε)^2 := by
  nlinarith [ht_pos]

/-- 1 - (ρ + ε)² ≤ 1 - t² from t² < (ρ + ε)². -/
lemma variance_bound_from_sq {t ρ ε : ℝ} (ht_sq : t^2 < (ρ + ε)^2) :
    1 - (ρ + ε)^2 ≤ 1 - t^2 := by
  linarith

/-- `ρ - ε < t` from `-(t - ρ) < ε`. -/
lemma t_gt_rho_minus_eps {t ρ ε : ℝ} (ht_lower_abs : -(t - ρ) < ε) : -ε + ρ < t := by
  linarith

/-- `t ≥ 0` when `ρ - ε < t`, `ε ≤ ρ/2` and `ρ > 0`. -/
lemma t_nonneg_from_ball {t ρ ε : ℝ} (hρ : 0 < ρ) (ht_lower : -ε + ρ < t) (hε_le : ε ≤ ρ / 2) : 0 ≤ t := by
  linarith

/-- 0 < ρ + ε from 0 < ρ and 0 < ε. -/
lemma rho_eps_pos {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : 0 < ρ + ε := by
  linarith

/-- `1 - (ρ + ε)² ≤ 1 - t²` when `0 ≤ t < ρ + ε`. -/
lemma variance_comparison_nlinarith {t ρ ε : ℝ} (h_t_nonneg : 0 ≤ t)
    (ht_upper : t < ρ + ε) :
    1 - (ρ + ε)^2 ≤ 1 - t^2 := by
  nlinarith [sq_nonneg t, sq_nonneg (ρ + ε)]

/-- `√e ≥ 1`. -/
lemma sqrt_exp_one_ge_one : Real.sqrt (Real.exp 1) ≥ 1 := by
  rw [ge_iff_le, Real.one_le_sqrt]
  exact Real.one_le_exp (by linarith : (0:ℝ) ≤ 1)

/-- `2π√e ≥ 1`, from `π ≥ 3` and `√e ≥ 1`. -/
lemma two_pi_sqrt_e_ge_one : 2 * Real.pi * Real.sqrt (Real.exp 1) ≥ 1 := by
  have h_pi_ge : Real.pi ≥ 3 := pi_ge_three
  have h_sqrt_e_ge : Real.sqrt (Real.exp 1) ≥ 1 := sqrt_exp_one_ge_one
  nlinarith

/-- ρ + ε ≤ (1 + ρ)/2 from ε ≤ (1 - ρ)/2. -/
lemma rho_eps_le_half_one_plus {ρ ε : ℝ} (hε_le : ε ≤ (1 - ρ) / 2) : ρ + ε ≤ (1 + ρ) / 2 := by
  linarith

/-- `0 ≤ ρ + ε` for `ρ, ε > 0`. -/
lemma rho_eps_nonneg' {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : 0 ≤ ρ + ε := by
  linarith

/-- `0 ≤ (1 + ρ)/2` for `ρ > 0`. -/
lemma half_one_plus_rho_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ (1 + ρ) / 2 := by
  linarith

/-- `(ρ + ε)² ≤ ((1 + ρ)/2)²` when `0 ≤ ρ + ε ≤ (1 + ρ)/2`. -/
lemma sq_rho_eps_le_sq_half_nlinarith {ρ ε : ℝ} (h_nonneg1 : 0 ≤ ρ + ε) (h_nonneg2 : 0 ≤ (1 + ρ) / 2)
    (h_bound : ρ + ε ≤ (1 + ρ) / 2) :
    (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 := by
  nlinarith [sq_nonneg (ρ + ε), sq_nonneg ((1 + ρ) / 2)]

/-- If `(ρ + ε)² ≤ ((1 + ρ)/2)²`, then `1 - (ρ + ε)² ≥ 1 - ((1 + ρ)/2)²`. -/
lemma one_sub_sq_ge_from_sq_bound' {ρ ε : ℝ} (h3 : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2) :
    1 - (ρ + ε)^2 ≥ 1 - ((1 + ρ) / 2)^2 := by
  linarith

/-- Multiplying `1 - (ρ + ε)² ≥ (1 - ρ)(ρ + 3)/4` by `10`. -/
lemma ten_times_factor_nlinarith {ρ ε : ℝ} (h4 : 1 - (ρ + ε)^2 ≥ (1 - ρ) * (ρ + 3) / 4) :
    10 * (1 - (ρ + ε)^2) ≥ 10 * ((1 - ρ) * (ρ + 3) / 4) := by
  nlinarith

/-- `5(1 - ρ)(ρ + 3)/2 ≥ (1 - ρ)(1 + ρ)` for `0 < ρ < 1`. -/
lemma five_factor_ge_product_nlinarith {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    5 * (1 - ρ) * (ρ + 3) / 2 ≥ (1 - ρ) * (1 + ρ) := by
  -- The difference is (1-ρ)(3ρ+13)/2 ≥ 0
  have h_pos : 0 < 1 - ρ := by linarith
  have h_eq : 5 * (1 - ρ) * (ρ + 3) / 2 - (1 - ρ) * (1 + ρ) =
      (1 - ρ) * (3 * ρ + 13) / 2 := by ring
  have h_nonneg : 0 ≤ (1 - ρ) * (3 * ρ + 13) / 2 := by
    apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 2)
    apply mul_nonneg (le_of_lt h_pos)
    linarith
  linarith

/-- `1 - ρ² ≤ 10(1 - (ρ + ε)²)`, combining `10(1 - (ρ+ε)²) ≥ 10(1 - ρ)(ρ + 3)/4` and
`5(1 - ρ)(ρ + 3)/2 ≥ (1 - ρ)(1 + ρ)`. -/
lemma key_ineq_linarith' {ρ ε : ℝ} (h6 : 10 * (1 - (ρ + ε)^2) ≥ 10 * ((1 - ρ) * (ρ + 3) / 4))
    (h9 : 5 * (1 - ρ) * (ρ + 3) / 2 ≥ (1 - ρ) * (1 + ρ)) :
    1 - ρ^2 ≤ 10 * (1 - (ρ + ε)^2) := by
  have h7 : 10 * ((1 - ρ) * (ρ + 3) / 4) = 5 * (1 - ρ) * (ρ + 3) / 2 := by ring
  have h8 : 1 - ρ^2 = (1 - ρ) * (1 + ρ) := by ring
  linarith

/-- `10 ≤ 10 + 10(|b| + 1)²`. -/
lemma ten_le_poly_coeff_nlinarith {b : ℝ} : (10 : ℝ) ≤ 10 + 10 * (|b| + 1)^2 := by
  have : 0 ≤ (|b| + 1)^2 := sq_nonneg (|b| + 1)
  nlinarith

/-- `x² ≤ (2|b| + 2)²` when `|x| ≤ 2|b| + 2`. -/
lemma x_sq_le_bound_nlinarith {x b : ℝ} (hx_small : |x| ≤ 2 * |b| + 2) :
    x^2 ≤ (2*|b|+2)^2 := by
  calc x^2 = |x|^2 := by rw [sq_abs]
    _ ≤ (2*|b|+2)^2 := by nlinarith [abs_nonneg x]

/-! ### Main estimates for `deriv_x_bivariateGaussianPDF_norm_bound` -/

/-- `1 - (ρ+ε)² > 0` when `ρ, ε > 0` and `ε ≤ (1-ρ)/2`. -/
lemma variance_rho_eps_pos {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) : 0 < 1 - (ρ + ε)^2 := by
  have hρε_lt : ρ + ε < 1 := rho_plus_eps_lt_one' hε_pos hε_le
  exact one_sub_sq_rho_eps_pos_nlinarith hρ hε_pos hρε_lt

/-- `1 - ρ² ≤ 10(1 - (ρ+ε)²)` when `0 < ρ < 1` and `0 < ε ≤ (1-ρ)/2`. -/
lemma one_sub_sq_rho_le_ten_times {ρ ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) : 1 - ρ^2 ≤ 10 * (1 - (ρ + ε)^2) := by
  have h2 : ρ + ε ≤ (1 + ρ) / 2 := rho_eps_le_half_one_plus hε_le
  have h3 : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 :=
    sq_rho_eps_le_sq_half_nlinarith (rho_eps_nonneg' hρ hε_pos) (half_one_plus_rho_nonneg hρ) h2
  have h4 : 1 - (ρ + ε)^2 ≥ 1 - ((1 + ρ) / 2)^2 := one_sub_sq_ge_from_sq_bound' h3
  have h5 : 1 - ((1 + ρ) / 2)^2 = (1 - ρ) * (ρ + 3) / 4 := by ring
  have h4' : 1 - (ρ + ε)^2 ≥ (1 - ρ) * (ρ + 3) / 4 := by linarith
  have h6 : 10 * (1 - (ρ + ε)^2) ≥ 10 * ((1 - ρ) * (ρ + 3) / 4) := ten_times_factor_nlinarith h4'
  have h9 : 5 * (1 - ρ) * (ρ + 3) / 2 ≥ (1 - ρ) * (1 + ρ) := five_factor_ge_product_nlinarith hρ hρ1
  exact key_ineq_linarith' h6 h9

/-- `(2π√e)⁻¹ ≤ 1`. -/
lemma two_pi_sqrt_e_inv_le_one : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ ≤ 1 := by
  rw [inv_le_one₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (Real.exp 1))]
  exact two_pi_sqrt_e_ge_one

/-- `(2π√e)⁻¹ · exp(-b²/2) ≤ 1`. -/
lemma two_pi_sqrt_e_inv_exp_le_one (b : ℝ) :
    (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) ≤ 1 := by
  have h1 : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ ≤ 1 := two_pi_sqrt_e_inv_le_one
  have h2 : Real.exp (-b^2/2) ≤ 1 := exp_neg_sq_div_two_le_one b
  calc (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2)
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) (by linarith)
    _ = 1 := by ring

/-- For `0 < ρ < 1` and `0 < ε ≤ (1-ρ)/2`: `(1-ρ²)⁻¹ (10 + 10(|b|+1)²) ≥ 1/(1-(ρ+ε)²)`. -/
lemma boundCoeff_ge_one_div_variance {ρ ε b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) ≥ 1 / (1 - (ρ + ε)^2) := by
  rw [ge_iff_le, div_le_iff₀ hσsq_min]
  have h_key : 1 - ρ^2 ≤ 10 * (1 - (ρ + ε)^2) := one_sub_sq_rho_le_ten_times hρ hρ1 hε_pos hε_le
  have hcoeff : (10 : ℝ) ≤ 10 + 10 * (|b| + 1)^2 := ten_le_poly_coeff_nlinarith
  have hnonneg : 0 ≤ 1 - (ρ + ε)^2 := le_of_lt hσsq_min
  have hmul : 10 * (1 - (ρ + ε)^2) ≤ (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) :=
    mul_le_mul_of_nonneg_right hcoeff hnonneg
  have hnum : 1 - ρ^2 ≤ (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) := le_trans h_key hmul
  have h_inv_pos : (0 : ℝ) < (1 - ρ^2)⁻¹ := by positivity
  have h1 : (1 - ρ^2) * (1 - ρ^2)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : 1 - ρ^2 ≠ 0)
  calc (1 : ℝ) = (1 - ρ^2) * (1 - ρ^2)⁻¹ := h1.symm
    _ ≤ ((10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2)) * (1 - ρ^2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hnum (le_of_lt h_inv_pos)
    _ = (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 - (ρ + ε)^2) := by ring

/-- For `0 < ρ < 1` and `0 < ε ≤ (1-ρ)/2`:
`(1-ρ²)⁻¹ (10 + 10(|b|+1)²) ≥ (2π√e)⁻¹ · exp(-b²/2) / (1-(ρ+ε)²)`. -/
lemma boundCoeff_ge_const_bound {ρ ε b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 - ρ) / 2) (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) ≥
    (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) := by
  have h_lhs_le : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) ≤ 1 :=
    two_pi_sqrt_e_inv_exp_le_one b
  have h_lhs_bound : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) ≤
      1 / (1 - (ρ + ε)^2) := div_le_div_of_nonneg_right h_lhs_le (le_of_lt hσsq_min)
  calc (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2)
      ≤ 1 / (1 - (ρ + ε)^2) := h_lhs_bound
    _ ≤ (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) :=
        boundCoeff_ge_one_div_variance hρ hρ1 hε_pos hε_le hσsq_pos hσsq_min

/-- For `boundCoeff > 0` and `|x| ≤ 2|b| + 2`:
`boundCoeff · (1+x²) · exp(-x²/32) ≥ boundCoeff · exp(-(2|b|+2)²/32)`. -/
lemma rhs_lower_bound_small_x {x b boundCoeff : ℝ} (h_bound_pos : 0 < boundCoeff)
    (hx_small : |x| ≤ 2 * |b| + 2) :
    boundCoeff * (1 + x^2) * Real.exp (-x^2/32) ≥ boundCoeff * Real.exp (-(2*|b|+2)^2/32) := by
  have h_exp_lower : Real.exp (-x^2/32) ≥ Real.exp (-(2*|b|+2)^2/32) := by
    apply Real.exp_le_exp.mpr
    have h1 : x^2 ≤ (2*|b|+2)^2 := x_sq_le_bound_nlinarith hx_small
    linarith
  have h_one_plus_ge : 1 + x^2 ≥ 1 := one_add_sq_ge_one x
  calc boundCoeff * (1 + x^2) * Real.exp (-x^2/32)
      ≥ boundCoeff * 1 * Real.exp (-x^2/32) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        nlinarith [h_bound_pos]
    _ = boundCoeff * Real.exp (-x^2/32) := by ring
    _ ≥ boundCoeff * Real.exp (-(2*|b|+2)^2/32) :=
        mul_le_mul_of_nonneg_left h_exp_lower (le_of_lt h_bound_pos)

/-- `1 - (ρ+ε)² ≤ 1 - t²` when `|t - ρ| < ε`, `ε ≤ ρ/2` and `ρ > 0`. -/
lemma variance_comparison_ball {t ρ ε : ℝ} (hρ : 0 < ρ) (hε_le_half : ε ≤ ρ / 2)
    (ht : t ∈ Metric.ball ρ ε) : 1 - (ρ + ε)^2 ≤ 1 - t^2 := by
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht_upper : t < ρ + ε := t_lt_rho_plus_eps (abs_lt.mp ht).2
  have ht_lower_abs : -(t - ρ) < ε := by linarith [(abs_lt.mp ht).1]
  have ht_lower : -ε + ρ < t := t_gt_rho_minus_eps ht_lower_abs
  have h_t_nonneg : 0 ≤ t := t_nonneg_from_ball hρ ht_lower hε_le_half
  exact variance_comparison_nlinarith h_t_nonneg ht_upper

/-- If `zsq ≥ x²/4`, then `-(1/4) · zsq ≤ -x²/16`. -/
lemma exp_quarter_bound_nlinarith {x zsq : ℝ} (h : zsq ≥ x^2 / 4) :
    -(1/4) * zsq ≤ -x^2 / 16 := by
  nlinarith

/-- 1 + x² ≥ 0 for any x. -/
lemma one_plus_sq_nonneg (x : ℝ) : 0 ≤ 1 + x^2 := by
  nlinarith [sq_nonneg x]

/-- `0 < ρ` when `0 < ε ≤ ρ/2`. -/
lemma rho_pos_of_eps_le_half {ρ ε : ℝ} (hε_pos : 0 < ε) (hε_le_half : ε ≤ ρ / 2) : 0 < ρ := by
  linarith

/-- If 0 < 1 - t², then 0 < 2 * (1 - t²). -/
lemma two_times_var_pos {t : ℝ} (hσsq_t : 0 < 1 - t^2) : 0 < 2 * (1 - t^2) := by
  linarith

/-- If `-(tb - t·t·b)²/(2(1-t²)) ≤ 0`, then `-(tb - t·t·b)²/(2(1-t²)) - b²/2 ≤ 0 - b²/2`. -/
lemma exp_quad_chain_linarith {t b : ℝ} (h_div_nonpos : -(t * b - t * t * b)^2 / (2 * (1 - t^2)) ≤ 0) :
    -(t * b - t * t * b)^2 / (2 * (1 - t^2)) - b^2/2 ≤ 0 - b^2/2 := by
  linarith

/-- Transitivity: `lhs ≤ const_bound ≤ rhs_lower ≤ small_case` gives `lhs ≤ small_case`. -/
lemma final_small_case_linarith {lhs rhs_lower small_case const_bound : ℝ}
    (h1 : rhs_lower ≤ small_case) (h2 : const_bound ≤ rhs_lower) (h3 : lhs ≤ const_bound) :
    lhs ≤ small_case := by
  linarith

/-- If `c ≤ 1` and `σsq > 0`, then `c / σsq ≤ 1 / σsq`. -/
lemma coeff_div_linarith {c σsq : ℝ} (hσsq_pos : 0 < σsq) (h_le : c ≤ 1) :
    c / σsq ≤ 1 / σsq := by
  apply div_le_div_of_nonneg_right h_le (le_of_lt hσsq_pos)

end Gaussian
