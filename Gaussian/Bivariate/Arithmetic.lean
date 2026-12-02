import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Gaussian.Calculus.Arithmetic

/-!
# Real-variable inequalities for bivariate Gaussian estimates

Elementary inequalities used in the bivariate Gaussian density estimates and in the
dominated-convergence arguments behind Plackett's formula: polynomial majorants, numerical
bounds on `π` and `e`, bounds on `1 - (ρ + ε)²` for `ε` small relative to `ρ`,
completions of the square for `x² - 2ρxy + y²`, and suprema of polynomial × Gaussian products
such as `u² * exp(-a u²) ≤ 1 / (a e)`.
-/

namespace Gaussian
/-- `exp(-b²/2) ≤ 1`, since `-b²/2 ≤ 0`. -/
lemma exp_neg_sq_div_two_le_one (b : ℝ) :
    Real.exp (-b^2/2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg b])

/-- `|x| ≤ 1 + x²`. Used to majorize linear terms by polynomials. -/
lemma abs_le_one_plus_sq (x : ℝ) :
    |x| ≤ 1 + x^2 := by
  nlinarith [sq_nonneg x, abs_nonneg x, sq_abs x]

/-- `x² ≤ 1 + x⁴`. Used to pass from fourth-moment to second-moment integrability. -/
lemma sq_le_one_add_pow_four (x : ℝ) :
    x^2 ≤ 1 + x^4 := by
  nlinarith [sq_nonneg x, sq_nonneg (x^2)]

/-- `|x|³ ≤ 1 + x⁴`. Used to bound third moments by fourth moments. -/
lemma abs_pow_three_le_one_add_pow_four (x : ℝ) :
    |x|^3 ≤ 1 + x^4 := by
  have h1 : |x|^4 = x^4 := by
    have h2 : |x|^2 = x^2 := sq_abs x
    calc |x|^4 = (|x|^2)^2 := by ring
      _ = (x^2)^2 := by rw [h2]
      _ = x^4 := by ring
  nlinarith [sq_nonneg (|x|), sq_nonneg (|x|^2), abs_nonneg x, sq_nonneg (|x| - 1),
    sq_nonneg (|x|^2 - 1)]

/-- `π ≥ 3`. -/
lemma pi_ge_three : Real.pi ≥ 3 :=
  Real.pi_gt_three.le

/-- `exp(1) > 2`, from `1 + 1 < exp 1` (`Real.add_one_lt_exp`). -/
lemma exp_one_gt_two : Real.exp 1 > 2 := by
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

/-- `exp(1) > 17/8`. Used in the completing-the-square bound
`three_term_bound_le_two_plus_two_sq`. -/
lemma exp_one_gt_17_div_8 : Real.exp 1 > 17 / 8 := by
  have h_exp_half : Real.exp (1/2 : ℝ) > 1 + 1/2 := by
    have := Real.add_one_lt_exp (by norm_num : (1/2 : ℝ) ≠ 0)
    linarith
  have h_exp_one : Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by
    calc
      Real.exp 1 = Real.exp ((1/2 : ℝ) + 1/2) := by congr; ring
      _ = Real.exp (1/2) * Real.exp (1/2) := by rw [Real.exp_add]
  calc Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := h_exp_one
    _ > (1 + 1/2) * (1 + 1/2) := by nlinarith [Real.exp_pos (1/2 : ℝ), h_exp_half]
    _ = 9/4 := by norm_num
    _ > 17/8 := by norm_num

/-- `√(exp 1) > 1`, since `exp(1) > 2 > 1`. -/
lemma sqrt_exp_one_gt_one : Real.sqrt (Real.exp 1) > 1 := by
  have h1 : (1 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_two]
  calc Real.sqrt (Real.exp 1) > Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) h1
    _ = 1 := Real.sqrt_one

/-- `√(2 / exp 1) ≤ 1`, since `exp(1) > 2`. -/
lemma sqrt_two_div_exp_one_le_one : Real.sqrt (2 / Real.exp 1) ≤ 1 := by
  have h_div_le : 2 / Real.exp 1 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 1)]
    linarith [exp_one_gt_two]
  calc Real.sqrt (2 / Real.exp 1) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_div_le
    _ = 1 := Real.sqrt_one

/-- The ratio `(1-(ρ+ε)²)/(1-ρ²)` is positive when numerator and denominator are positive. -/
lemma frac_one_sub_sq_pos (ρ ε : ℝ) (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2) :
    0 < (1 - (ρ + ε)^2) / (1 - ρ^2) := by
  apply div_pos hσsq_min hσsq_pos

/-- Upper bound on (ρ+ε)² when ε ≤ ρ/2.
   When ε ≤ ρ/2, we have ρ+ε ≤ 3ρ/2, so (ρ+ε)² ≤ 9ρ²/4. -/
lemma rho_plus_eps_sq_bound (ρ ε : ℝ) (hε_le_half : ε ≤ ρ / 2) (hρ_nonneg : 0 ≤ ρ) (hε_nonneg : 0 ≤ ε) :
    (ρ + ε)^2 ≤ (3 * ρ / 2)^2 := by
  have h : ρ + ε ≤ ρ + ρ / 2 := by linarith
  have h' : ρ + ρ / 2 = 3 * ρ / 2 := by ring
  rw [← h']
  have h_rhs_nonneg : 0 ≤ ρ + ρ / 2 := by linarith
  have h_lhs_nonneg : 0 ≤ ρ + ε := by linarith
  have h_lower : -(ρ + ρ / 2) ≤ ρ + ε := by linarith [h_rhs_nonneg, h_lhs_nonneg]
  exact sq_le_sq' h_lower h

/-- Expanded form: 9ρ²/4 = (3ρ/2)². -/
lemma nine_rho_sq_div_four_eq (ρ : ℝ) : 9 * ρ^2 / 4 = (3 * ρ / 2)^2 := by ring

/-- Lower bound on 1-(ρ+ε)² when ε ≤ ρ/2.
   We have (ρ+ε)² ≤ 9ρ²/4, so 1-(ρ+ε)² ≥ 1 - 9ρ²/4. -/
lemma one_sub_rho_plus_eps_sq_lower (ρ ε : ℝ)
    (hε_le_half : ε ≤ ρ / 2) (hρ_nonneg : 0 ≤ ρ) (hε_nonneg : 0 ≤ ε) :
    1 - (ρ + ε)^2 ≥ 1 - 9 * ρ^2 / 4 := by
  have h1 : (ρ + ε)^2 ≤ (3 * ρ / 2)^2 := rho_plus_eps_sq_bound ρ ε hε_le_half hρ_nonneg hε_nonneg
  have h2 : (3 * ρ / 2)^2 = 9 * ρ^2 / 4 := by ring
  rw [h2] at h1
  linarith

/-- `10(1 - 9ρ²/4) ≥ 1 - ρ²` when `ρ² ≤ 18/43`.

Expanding, the inequality reads `10 - 22.5ρ² ≥ 1 - ρ²`, i.e. `21.5ρ² ≤ 9`, i.e.
`ρ² ≤ 18/43 ≈ 0.4186` (`|ρ| ≤ 0.647` approximately). -/
lemma ten_times_one_minus_nine_rho_sq (ρ : ℝ)
    (hρ_sq_bound : ρ^2 ≤ 18/43) :
    10 * (1 - 9 * ρ^2 / 4) ≥ 1 - ρ^2 := by
  have h : 10 * (1 - 9 * ρ^2 / 4) = 10 - 22.5 * ρ^2 := by ring
  rw [h]
  nlinarith [sq_nonneg ρ, hρ_sq_bound]

/-- `10 · (1-(ρ+ε)²)/(1-ρ²) ≥ 1` for `0 < ρ < 1`, `0 < ε ≤ ρ/2` and `ρ² ≤ 18/43`.

Proof:
1. `(ρ+ε)² ≤ 9ρ²/4`, using `ε ≤ ρ/2`;
2. hence `1-(ρ+ε)² ≥ 1 - 9ρ²/4`;
3. hence `10(1-(ρ+ε)²) ≥ 10(1 - 9ρ²/4) ≥ 1 - ρ²`;
4. divide by `1-ρ²`. -/
lemma ten_times_param_frac_ge_one (ρ ε : ℝ)
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hε_pos : ε > 0) (hε_le_half : ε ≤ ρ / 2)
    (hσsq_pos : 0 < 1 - ρ^2)
    (hρ_sq_bound : ρ^2 ≤ 18/43) :
    10 * ((1 - (ρ + ε)^2) / (1 - ρ^2)) ≥ 1 := by
  rw [ge_iff_le]
  have h_lower : 1 - (ρ + ε)^2 ≥ 1 - 9 * ρ^2 / 4 :=
    one_sub_rho_plus_eps_sq_lower ρ ε hε_le_half (le_of_lt hρ_pos) (le_of_lt hε_pos)
  have h_core : 10 * (1 - 9 * ρ^2 / 4) ≥ 1 - ρ^2 :=
    ten_times_one_minus_nine_rho_sq ρ hρ_sq_bound
  have h1 : 1 - ρ^2 ≤ 10 * (1 - (ρ + ε)^2) := by
    calc 1 - ρ^2
        ≤ 10 * (1 - 9 * ρ^2 / 4) := h_core
      _ ≤ 10 * (1 - (ρ + ε)^2) := by linarith [h_lower]
  calc (1 : ℝ) = (1 - ρ^2) / (1 - ρ^2) := by field_simp
             _ ≤ (10 * (1 - (ρ + ε)^2)) / (1 - ρ^2) := by {
                   apply div_le_div_of_nonneg_right h1
                   linarith
                 }
             _ = 10 * ((1 - (ρ + ε)^2) / (1 - ρ^2)) := by ring

/-- The bound `ten_times_param_frac_ge_one` written as `(1-ρ²)⁻¹ * 10 * (1-(ρ+ε)²) ≥ 1`. -/
lemma inv_times_ten_times_param_ge_one (ρ ε : ℝ)
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hε_pos : ε > 0) (hε_le_half : ε ≤ ρ / 2)
    (hσsq_pos : 0 < 1 - ρ^2)
    (hρ_sq_bound : ρ^2 ≤ 18/43) :
    (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) ≥ 1 := by
  rw [mul_comm (1 - ρ^2)⁻¹ _, mul_assoc]
  have h_div_inv : (1 - (ρ + ε)^2) / (1 - ρ^2) = (1 - ρ^2)⁻¹ * (1 - (ρ + ε)^2) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [← h_div_inv]
  exact ten_times_param_frac_ge_one ρ ε hρ_pos hρ_lt1 hε_pos hε_le_half hσsq_pos hρ_sq_bound

/-- `10 + 10(|b|+1)² ≥ 10`. -/
lemma poly_coeff_ge_ten (b : ℝ) : 10 + 10 * (|b| + 1)^2 ≥ (10 : ℝ) := by
  nlinarith [sq_nonneg (|b| + 1)]

/-- `10(1-(ρ+ε)²) ≥ 1-ρ²` for `0 < ρ < 1`, `0 < ε ≤ ρ/2` and `ρ² ≤ 18/43`.

Since `ρ+ε ≤ 3ρ/2`, `1-(ρ+ε)² ≥ 1 - 9ρ²/4`, and `10(1 - 9ρ²/4) ≥ 1 - ρ²` is equivalent to
`21.5ρ² ≤ 9`. The proof multiplies `inv_times_ten_times_param_ge_one` by `1-ρ²`. -/
lemma ten_times_one_sub_rho_eps_sq_ge (ρ ε : ℝ)
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hε_pos : ε > 0) (hε_le_half : ε ≤ ρ / 2)
    (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2)
    (hρ_sq_bound : ρ^2 ≤ 18/43) :
    10 * (1 - (ρ + ε)^2) ≥ 1 - ρ^2 := by
  have h_inv : (1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2) ≥ 1 :=
    inv_times_ten_times_param_ge_one ρ ε hρ_pos hρ_lt1 hε_pos hε_le_half hσsq_pos hρ_sq_bound
  have h_pos : 0 < 1 - ρ^2 := hσsq_pos
  have h_mul : 10 * (1 - (ρ + ε)^2) ≥ 1 - ρ^2 := by
    have h1 : (1 - ρ^2) * ((1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2)) ≥ (1 - ρ^2) * 1 := by
      apply mul_le_mul_of_nonneg_left h_inv
      linarith
    have h2 : (1 - ρ^2) * ((1 - ρ^2)⁻¹ * 10 * (1 - (ρ + ε)^2)) = 10 * (1 - (ρ + ε)^2) := by
      field_simp [ne_of_gt h_pos]
    linarith [h1, h2]
  exact h_mul

/-- If `|x| > 2|b| + 2`, then `1 + x² > 4 + 4|b|²`. Used for tail bounds in dominated
convergence. -/
lemma one_plus_sq_gt_four_plus_four_b_sq (x b : ℝ) (h_x_big : |x| > 2 * |b| + 2) :
    1 + x^2 > 4 + 4 * |b|^2 := by
  have h1 : x^2 = |x|^2 := (sq_abs x).symm
  nlinarith [h_x_big, abs_nonneg b, sq_nonneg x]

/-- `3|x|/2 ≤ (3/2)(1 + x²)`, from `|x| ≤ 1 + x²`. -/
lemma three_abs_div_two_le (x : ℝ) : 3 * |x| / 2 ≤ 3 / 2 * (1 + x^2) := by
  have h : |x| ≤ 1 + x^2 := abs_le_one_plus_sq x
  nlinarith [abs_nonneg x, sq_nonneg x]

/-- `(2π)⁻¹ · (3/2) ≤ 1`: this is `3 ≤ 4π`, which follows from `π ≥ 3`. -/
lemma two_pi_inv_times_three_halves_le_one : (2 * Real.pi)⁻¹ * (3 / 2) ≤ 1 := by
  have h1 : (2 * Real.pi)⁻¹ * (3 / 2) = 3 / (4 * Real.pi) := by field_simp; ring
  rw [h1]
  have h2 : (3 : ℝ) ≤ Real.pi := pi_ge_three
  have h3 : (0 : ℝ) < 4 * Real.pi := by positivity
  calc (3 : ℝ) / (4 * Real.pi) ≤ Real.pi / (4 * Real.pi) := by {
                                      apply div_le_div_of_nonneg_right h2
                                      positivity
                                    }
                              _ = 1 / 4 := by field_simp
                              _ ≤ 1 := by norm_num

/-- Bound for the small-`x` case (`|x| ≤ 2|b|+2`) of a dominated-convergence argument for the
derivative of the bivariate Gaussian density. For `0 < ρ < 1`, `0 ≤ ε ≤ (1-ρ)/2`, and
`boundCoeff · exp(-(2|b|+2)²/32) ≥ 10/(1-ρ²) · exp(-(2|b|+2)²/32)`,

  (2π√e)⁻¹ · exp(-b²/2) / (1-(ρ+ε)²) ≤ boundCoeff · exp(-(2|b|+2)²/32).

Proof:
1. `exp(-b²/2) ≤ exp(1/6) · exp(-(2|b|+2)²/32)`, using `(3|b|-1)² ≥ 0`;
2. `(2π√e)⁻¹ · exp(1/6) = (2π)⁻¹ · exp(-1/3) ≤ (2π)⁻¹ ≤ 1`;
3. `1-(ρ+ε)² ≥ (1-ρ²)/4`, from `ε ≤ (1-ρ)/2`, so the left side is at most `4/(1-ρ²)` times
   the exponential. -/
lemma small_x_dominated_bound (ρ ε b : ℝ) (boundCoeff : ℝ)
    (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1)
    (hε_bound : ε ≤ (1 - ρ) / 2)
    (hε_nonneg : 0 ≤ ε)
    (hσsq_pos : 0 < 1 - ρ^2) (hσsq_min : 0 < 1 - (ρ + ε)^2)
    (h_rhs : boundCoeff * Real.exp (-(2*|b|+2)^2/32) ≥ 10 / (1 - ρ^2) * Real.exp (-(2*|b|+2)^2/32)) :
    (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) ≤
        boundCoeff * Real.exp (-(2*|b|+2)^2/32) := by
  -- exp(-b²/2) ≤ exp(1/6) * exp(-(2|b|+2)²/32) because (3|b|-1)² ≥ 0
  have h_exp_ineq : Real.exp (-b^2/2) ≤ Real.exp (1/6) * Real.exp (-(2*|b|+2)^2/32) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : b^2 = |b|^2 := (sq_abs b).symm
    -- `-b²/2 + (|b| + 1)²/8 - 1/6 = -(3|b| - 1)²/24 ≤ 0`
    have h_ineq : -b^2/2 - (1/6 - (|b| + 1)^2 / 8) = -(3*|b|-1)^2 / 24 := by
      rw [hsq]; ring
    have h_neg : -(3*|b|-1)^2 / 24 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg (3*|b|-1)]
      · norm_num
    have h_expand : (2*|b|+2)^2/32 = (|b|+1)^2/8 := by ring
    calc -b^2/2 = -b^2/2 - (1/6 - (|b| + 1)^2 / 8) + (1/6 - (|b| + 1)^2 / 8) := by ring
      _ = -(3*|b|-1)^2 / 24 + (1/6 - (|b| + 1)^2 / 8) := by rw [h_ineq]
      _ ≤ 0 + (1/6 - (|b| + 1)^2 / 8) := by linarith [h_neg]
      _ = 1/6 - (|b| + 1)^2 / 8 := by ring
      _ = 1/6 - (2*|b|+2)^2/32 := by rw [h_expand]
      _ = 1/6 + (-(2*|b|+2)^2/32) := by ring
  have h_exp_pos : 0 < Real.exp (-(2*|b|+2)^2/32) := Real.exp_pos _
  calc (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2)
      ≤ (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * (Real.exp (1/6) * Real.exp (-(2*|b|+2)^2/32)) / (1 - (ρ + ε)^2) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_min)
        apply mul_le_mul_of_nonneg_left h_exp_ineq (by positivity)
    _ = ((2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (1/6) / (1 - (ρ + ε)^2)) * Real.exp (-(2*|b|+2)^2/32) := by
        ring
    _ ≤ boundCoeff * Real.exp (-(2*|b|+2)^2/32) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        -- It remains to show `(2π√e)⁻¹ · exp(1/6) / (1-(ρ+ε)²) ≤ boundCoeff`
        have h_bc_lb : boundCoeff ≥ 10 / (1 - ρ^2) := by
          have h_exp_pos' : Real.exp (-(2*|b|+2)^2/32) > 0 := Real.exp_pos _
          nlinarith
        -- `(2π√e)⁻¹ · exp(1/6) = (2π)⁻¹ · exp(1/6 - 1/2) = (2π)⁻¹ · exp(-1/3) ≤ (2π)⁻¹ ≤ 1`
        have h_coeff_bound : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (1/6) ≤ 1 := by
          have h_sqrt_e_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
          have h_pi_pos : 0 < Real.pi := Real.pi_pos
          have h_2pi_pos : 0 < 2 * Real.pi := by linarith
          have h_sqrt_eq : Real.sqrt (Real.exp 1) = Real.exp (1/2) := (Real.exp_half 1).symm
          have h_exp_ratio : Real.exp (1/6) / Real.sqrt (Real.exp 1) = Real.exp (-1/3) := by
            rw [h_sqrt_eq, ← Real.exp_sub]
            congr 1; ring
          have h_exp_neg_le_one : Real.exp (-1/3) ≤ 1 := by
            rw [Real.exp_le_one_iff]; norm_num
          have h_2pi_ge_one : 2 * Real.pi ≥ 1 := by
            have := Real.pi_gt_three
            linarith
          have h_inv_le_one : (2 * Real.pi)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ h_2pi_pos]
            exact h_2pi_ge_one
          calc (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (1/6)
              = (2 * Real.pi)⁻¹ * (Real.sqrt (Real.exp 1))⁻¹ * Real.exp (1/6) := by
                rw [mul_inv]
            _ = (2 * Real.pi)⁻¹ * (Real.exp (1/6) * (Real.sqrt (Real.exp 1))⁻¹) := by ring
            _ = (2 * Real.pi)⁻¹ * (Real.exp (1/6) / Real.sqrt (Real.exp 1)) := by
                rw [div_eq_mul_inv]
                grind
            _ = (2 * Real.pi)⁻¹ * Real.exp (-1/3) := by rw [h_exp_ratio]
            _ ≤ (2 * Real.pi)⁻¹ * 1 := by
                apply mul_le_mul_of_nonneg_left h_exp_neg_le_one; positivity
            _ = (2 * Real.pi)⁻¹ := by ring
            _ ≤ 1 := h_inv_le_one
        -- Denominator bound: 1-(ρ+ε)² ≥ (1-ρ²)/4
        have hρeps_nonneg : 0 ≤ ρ + ε := by linarith [hρ_pos, hε_nonneg]
        have h_denom_compare : 1 - (ρ + ε)^2 ≥ (1 - ρ^2) / 4 := by
          have h1 : ρ + ε ≤ (1 + ρ) / 2 := by linarith [hε_bound]
          have h1pos : 0 ≤ (1 + ρ) / 2 := by linarith
          have h2 : (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 := by
            apply sq_le_sq' (by linarith : -((1 + ρ) / 2) ≤ ρ + ε)
            calc ρ + ε ≤ (1 + ρ) / 2 := h1
              _ ≤ |(1 + ρ) / 2| := le_abs_self _
            grind
          have hρ_le_one : ρ ≤ 1 := le_of_lt hρ_lt_one
          -- 1 - ((1+ρ)/2)² = (3-2ρ-ρ²)/4 = (1-ρ)(3+ρ)/4 ≥ (1-ρ)(1+ρ)/4 = (1-ρ²)/4
          have h3 : 1 - ((1 + ρ) / 2)^2 = (3 - 2*ρ - ρ^2) / 4 := by ring
          have h4 : (3 - 2*ρ - ρ^2) / 4 = (1 - ρ) * (3 + ρ) / 4 := by ring
          have h5 : (1 - ρ) * (3 + ρ) / 4 ≥ (1 - ρ) * (1 + ρ) / 4 := by
            have h5a : (0 : ℝ) ≤ 4 := by norm_num
            apply div_le_div_of_nonneg_right _ h5a
            have h_diff : (1 - ρ) * (3 + ρ) - (1 - ρ) * (1 + ρ) = 2 * (1 - ρ) := by ring
            nlinarith [hρ_lt_one]
          have h6 : (1 - ρ) * (1 + ρ) / 4 = (1 - ρ^2) / 4 := by ring
          calc 1 - (ρ + ε)^2 ≥ 1 - ((1 + ρ) / 2)^2 := by linarith [h2]
            _ = (3 - 2*ρ - ρ^2) / 4 := h3
            _ = (1 - ρ) * (3 + ρ) / 4 := h4
            _ ≥ (1 - ρ) * (1 + ρ) / 4 := h5
            _ = (1 - ρ^2) / 4 := h6
        have h_denom_pos : 0 < (1 - ρ^2) / 4 := by positivity
        have h_inv_compare : 1 / (1 - (ρ + ε)^2) ≤ 4 / (1 - ρ^2) := by
          have h_ge : 1 - (ρ + ε)^2 ≥ (1 - ρ^2) / 4 := h_denom_compare
          have h1 : 1 / (1 - (ρ + ε)^2) ≤ 1 / ((1 - ρ^2) / 4) :=
            one_div_le_one_div_of_le h_denom_pos h_ge
          calc 1 / (1 - (ρ + ε)^2) ≤ 1 / ((1 - ρ^2) / 4) := h1
            _ = 4 / (1 - ρ^2) := by rw [one_div_div]
        calc (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (1/6) / (1 - (ρ + ε)^2)
            ≤ 1 / (1 - (ρ + ε)^2) := by
              apply div_le_div_of_nonneg_right h_coeff_bound (le_of_lt hσsq_min)
          _ ≤ 4 / (1 - ρ^2) := h_inv_compare
          _ ≤ 10 / (1 - ρ^2) := by
              have h4le10 : (4 : ℝ) ≤ 10 := by norm_num
              apply div_le_div_of_nonneg_right h4le10 (le_of_lt hσsq_pos)
          _ ≤ boundCoeff := h_bc_lb

/-- Positivity of the bivariate Gaussian normalization constant `(2π√(1-ρ²))⁻¹`. -/
lemma bivariateGaussian_normalization_pos (ρ : ℝ) (hρ : |ρ| < 1) :
    0 < (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ :=
  inv_two_pi_sqrt_pos (1 - ρ^2) (one_sub_sq_pos_of_abs_lt_one ρ hρ)

/-- For `|ρ| < 1`, `1 - ρ² ≤ √(1 - ρ²)`.

This holds because `1 - ρ² ∈ (0, 1]`, and `x ≤ √x` for `x ∈ (0, 1]`. It allows replacing
`√(1-ρ²)` by `1-ρ²` in a denominator when bounding from above. -/
lemma sigma_sq_le_sigma (ρ : ℝ) (hρ : |ρ| < 1) : 1 - ρ^2 ≤ Real.sqrt (1 - ρ^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_le_1 : Real.sqrt (1 - ρ^2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg ρ])
  have hσ_nonneg : 0 ≤ Real.sqrt (1 - ρ^2) := Real.sqrt_nonneg _
  calc 1 - ρ^2
      = Real.sqrt (1 - ρ^2) * Real.sqrt (1 - ρ^2) := (Real.mul_self_sqrt hσsq_pos.le).symm
    _ ≤ Real.sqrt (1 - ρ^2) * 1 := mul_le_mul_of_nonneg_left hσ_le_1 hσ_nonneg
    _ = Real.sqrt (1 - ρ^2) := mul_one _

/-- Completing the square in `y`: `x² - 2ρxy + y² = (y - ρx)² + (1-ρ²)x²`. -/
lemma quadratic_completion_y (ρ x y : ℝ) :
    x^2 - 2 * ρ * x * y + y^2 = (y - ρ * x)^2 + (1 - ρ^2) * x^2 := by ring

/-- Completing the square in `x`: `x² - 2ρxy + y² = (x - ρy)² + (1-ρ²)y²`. -/
lemma quadratic_completion_x (ρ x y : ℝ) :
    x^2 - 2 * ρ * x * y + y^2 = (x - ρ * y)^2 + (1 - ρ^2) * y^2 := by ring

/-- If `1 - ρ² > 0`, then `x² - 2ρxy + y² ≥ (y - ρx)²`. -/
lemma quadratic_ge_shift_sq_y (ρ x : ℝ) (hσsq : 0 < 1 - ρ^2) (y : ℝ) :
    (y - ρ * x)^2 ≤ x^2 - 2 * ρ * x * y + y^2 := by
  rw [quadratic_completion_y]
  linarith [mul_nonneg (le_of_lt hσsq) (sq_nonneg x)]

/-- If `1 - ρ² > 0`, then `x² - 2ρxy + y² ≥ (x - ρy)²`. -/
lemma quadratic_ge_shift_sq_x (ρ y : ℝ) (hσsq : 0 < 1 - ρ^2) (x : ℝ) :
    (x - ρ * y)^2 ≤ x^2 - 2 * ρ * x * y + y^2 := by
  rw [quadratic_completion_x]
  linarith [mul_nonneg (le_of_lt hσsq) (sq_nonneg y)]

/-!
## Small `nlinarith` facts

Inequalities that recur inside the Plackett-formula proofs, stated as separate lemmas so that
`nlinarith` is not re-run on them in large contexts.
-/

/-- `0 < 1 - t²` when `0 < t < 1`. -/
lemma one_sub_sq_pos_of_pos_lt_one (t : ℝ) (ht_pos : 0 < t) (ht_lt1 : t < 1) : 0 < 1 - t^2 := by
  nlinarith [sq_nonneg t]

/-- `1 + x² ≥ 1`. -/
lemma one_add_sq_ge_one (x : ℝ) : 1 + x^2 ≥ 1 := by nlinarith [sq_nonneg x]

/-- `1 - t² ≤ 1`. -/
lemma one_sub_sq_le_one (t : ℝ) : 1 - t^2 ≤ 1 := by nlinarith [sq_nonneg t]

/-- `(a + b)² ≤ 2(a² + b²)`. -/
lemma sq_add_le_two_mul_sum_sq (a b : ℝ) : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

/-!
## Linear factor bounds

The bound `|ρa - b| ≤ |a| + |b|` for `|ρ| ≤ 1`, which recurs in the bivariate Gaussian derivative
estimates, and the product bound derived from it.
-/

/-- `|ρa - b| ≤ |a| + |b|` when `|ρ| ≤ 1`. -/
lemma abs_rho_mul_sub_le (ρ a b : ℝ) (hρ : |ρ| ≤ 1) : |ρ * a - b| ≤ |a| + |b| := by
  calc |ρ * a - b| ≤ |ρ * a| + |b| := abs_sub (ρ * a) b
    _ = |ρ| * |a| + |b| := by rw [abs_mul]
    _ ≤ 1 * |a| + |b| := by nlinarith [hρ, abs_nonneg a]
    _ = |a| + |b| := by ring

/-- `|ρa - b| · |ρb - a| ≤ (|a| + |b|)²` when `|ρ| ≤ 1`, by two applications of
`abs_rho_mul_sub_le`. -/
lemma abs_rho_factor_product_le (ρ a b : ℝ) (hρ : |ρ| ≤ 1) :
    |ρ * a - b| * |ρ * b - a| ≤ (|a| + |b|)^2 := by
  have h1 : |ρ * a - b| ≤ |a| + |b| := abs_rho_mul_sub_le ρ a b hρ
  have h2 : |ρ * b - a| ≤ |b| + |a| := abs_rho_mul_sub_le ρ b a hρ
  calc |ρ * a - b| * |ρ * b - a|
      ≤ (|a| + |b|) * (|b| + |a|) := by
        apply mul_le_mul h1 h2 (abs_nonneg _) (by linarith [abs_nonneg a, abs_nonneg b])
    _ = (|a| + |b|)^2 := by ring

/-- `(|a| + |b|)² ≤ 2(a² + b²)`. -/
lemma sq_abs_add_le_two_mul_sum_sq (a b : ℝ) : (|a| + |b|)^2 ≤ 2 * (a^2 + b^2) := by
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- `2(x² + y²) + 1 ≤ 3(1 + x²)(1 + y²)`. -/
lemma two_sum_sq_add_one_le (x y : ℝ) : 2 * (x^2 + y^2) + 1 ≤ 3 * (1 + x^2) * (1 + y^2) := by
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]

/-- `2 + 2x² + 2y² ≤ 2(1 + x²)(1 + y²)`. -/
lemma two_add_two_sq_le (x y : ℝ) : 2 + 2 * x^2 + 2 * y^2 ≤ 2 * (1 + x^2) * (1 + y^2) := by
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- `ρ² < 1` when `|ρ| < 1`. -/
lemma sq_lt_one_of_abs_lt_one (ρ : ℝ) (hρ : |ρ| < 1) : ρ^2 < 1 := by
  nlinarith [sq_abs ρ, (abs_lt.mp hρ).1, (abs_lt.mp hρ).2]

/-- `(ρ + ε)² ≤ ((1 + ρ)/2)²` when `0 < ρ < 1` and `0 < ε ≤ (1 - ρ)/2`. -/
lemma _root_.sq_rho_eps_le_sq_half (ρ ε : ℝ) (hρ : 0 < ρ) (_hρ1 : ρ < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - ρ) / 2) :
    (ρ + ε)^2 ≤ ((1 + ρ) / 2)^2 := by
  apply sq_le_sq' <;> nlinarith

/-- `1 - (ρ + ε)² ≤ 1 - ρ²` when `ρ ≥ 0` and `ε ≥ 0`. -/
lemma one_sub_sq_sum_le (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) :
    1 - (ρ + ε)^2 ≤ 1 - ρ^2 := by
  nlinarith [sq_nonneg ρ, sq_nonneg ε, sq_nonneg (ρ + ε)]

/-- `|ρ| · |a| ≤ |a|` when `|ρ| ≤ 1`. -/
lemma abs_mul_le_of_abs_le_one (ρ a : ℝ) (hρ : |ρ| ≤ 1) : |ρ| * |a| ≤ |a| := by
  nlinarith [abs_nonneg a]

/-- `|ρ| · |a| + |b| ≤ |a| + |b|` when `|ρ| < 1`. -/
lemma abs_mul_add_le_of_abs_le_one (ρ a b : ℝ) (hρ : |ρ| < 1) :
    |ρ| * |a| + |b| ≤ |a| + |b| := by
  have hρ' : |ρ| ≤ 1 := le_of_lt hρ
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- `-c/2/2 * y² ≤ -c/4 * y²`. -/
lemma neg_half_le_neg_quarter (c y : ℝ) (_hc : 0 < c) : -(c / 2 / 2) * y^2 ≤ -(c / 4) * y^2 := by
  nlinarith [sq_nonneg y]

/-- `-x²/16 ≤ -x²/32`. -/
lemma neg_sq_div_16_le_32 (x : ℝ) : -x^2 / 16 ≤ -x^2 / 32 := by nlinarith [sq_nonneg x]

/-- `-x²/4 ≤ -x²/8`. -/
lemma neg_sq_div_4_le_8 (x : ℝ) : -x^2 / 4 ≤ -x^2 / 8 := by nlinarith [sq_nonneg x]

/-- `(ρ + ε)² < 1` when `0 < ρ < 1` and `0 ≤ ε ≤ (1 - ρ)/2`. -/
lemma sq_sum_lt_one (ρ ε : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε) (hε_le : ε ≤ (1 - ρ) / 2) :
    (ρ + ε)^2 < 1 := by
  nlinarith [sq_nonneg (ρ + ε), sq_nonneg (1 - (ρ + ε))]

/-- `0 < 1 - (ρ + ε)²` when `0 < ρ < 1` and `0 ≤ ε ≤ (1 - ρ)/2`. -/
lemma one_sub_sq_sum_pos (ρ ε : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε) (hε_le : ε ≤ (1 - ρ) / 2) :
    0 < 1 - (ρ + ε)^2 := by
  nlinarith [sq_nonneg (ρ + ε)]

/-- `t² < (ρ + ε)²` when `0 < t < ρ + ε`. -/
lemma sq_lt_sq_of_pos_lt (t ρ ε : ℝ) (ht_pos : 0 < t) (ht_upper : t < ρ + ε) :
    t^2 < (ρ + ε)^2 := by
  nlinarith

/-- `0 < 1 - t²` when `|t| < 1`. -/
lemma one_sub_sq_pos_of_abs_lt (t : ℝ) (ht : |t| < 1) : 0 < 1 - t^2 := by
  have h1 : t^2 = |t|^2 := (sq_abs t).symm
  have h2 : |t|^2 < 1 := by nlinarith [abs_nonneg t]
  linarith

/-- `4π > 12`, from `π > 3`. -/
lemma four_pi_gt_twelve : 4 * Real.pi > 12 := by nlinarith [Real.pi_gt_three]

/-- `10 + 10(|b|+1)² > 0`. -/
lemma poly_coeff_pos (b : ℝ) : 0 < 10 + 10 * (|b| + 1)^2 := by nlinarith [sq_nonneg (|b| + 1)]

/-- `x² = |x|²`. -/
lemma sq_eq_sq_abs (x : ℝ) : x^2 = |x|^2 := (sq_abs x).symm

/-!
## Suprema of polynomial × Gaussian products

Bounds on `u² · exp(-a u²)` and `|u| · exp(-a u²)`, used in the dominated-convergence arguments
for derivatives of the bivariate Gaussian density.
-/

/-- For `a > 0`, `u² · exp(-a u²) ≤ 1 / (a e)`.
The maximum is attained at `u² = 1/a`, with value `(1/a) · exp(-1)`. -/
lemma sq_mul_exp_neg_sq_le (a : ℝ) (ha : 0 < a) (u : ℝ) :
    u^2 * Real.exp (-a * u^2) ≤ 1 / (a * Real.exp 1) := by
  -- `v e^{-v} ≤ 1/e` for `v ≥ 0` (maximum at `v = 1`); take `v = a u²`.
  have h_key : ∀ v : ℝ, 0 ≤ v → v * Real.exp (-v) ≤ 1 / Real.exp 1 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]; positivity
    · have hv_pos : 0 < v := lt_of_le_of_ne hv (ne_comm.mpr hv0)
      -- v * exp(-v) ≤ 1/e ⟺ v ≤ exp(v)/e = exp(v-1)
      -- This follows from exp(x) ≥ 1 + x for all x
      have h_exp_ge : Real.exp (v - 1) ≥ v := by
        have h1 := Real.add_one_le_exp (v - 1)
        linarith
      have h_exp_v_pos : 0 < Real.exp v := Real.exp_pos v
      calc v * Real.exp (-v) = v / Real.exp v := by rw [Real.exp_neg]; field_simp
        _ ≤ Real.exp (v - 1) / Real.exp v := by
            apply div_le_div_of_nonneg_right h_exp_ge (le_of_lt h_exp_v_pos)
        _ = Real.exp (-1) := by rw [← Real.exp_sub]; ring_nf
        _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have hu2_nonneg : 0 ≤ u^2 := sq_nonneg u
  have hau2_nonneg : 0 ≤ a * u^2 := by positivity
  have hv_eq : a * u^2 / a = u^2 := by field_simp [ne_of_gt ha]
  have h_exp_eq : Real.exp (-a * u^2) = Real.exp (-(a * u^2)) := by ring_nf
  calc u^2 * Real.exp (-a * u^2)
      = (a * u^2 / a) * Real.exp (-(a * u^2)) := by rw [hv_eq, h_exp_eq]
    _ = (a * u^2 * Real.exp (-(a * u^2))) / a := by ring
    _ ≤ (1 / Real.exp 1) / a := by
        apply div_le_div_of_nonneg_right (h_key (a * u^2) hau2_nonneg) (le_of_lt ha)
    _ = 1 / (a * Real.exp 1) := by field_simp [ne_of_gt ha, ne_of_gt (Real.exp_pos 1)]

/-- For `a > 0`, `|u| · exp(-a u²) ≤ 1 / √(2 a e)`.
The maximum is attained at `|u| = 1/√(2a)`, with value `√(1/(2a)) · exp(-1/2)`. -/
lemma abs_mul_exp_neg_sq_le (a : ℝ) (ha : 0 < a) (u : ℝ) :
    |u| * Real.exp (-a * u^2) ≤ 1 / Real.sqrt (2 * a * Real.exp 1) := by
  -- `(|u| · exp(-au²))² = u² · exp(-2au²) ≤ 1/(2ae)` by `sq_mul_exp_neg_sq_le`,
  -- so `|u| · exp(-au²) ≤ 1/√(2ae)`.
  have h_sq_bound : u^2 * Real.exp (-2 * a * u^2) ≤ 1 / (2 * a * Real.exp 1) := by
    have h2a_pos : 0 < 2 * a := by linarith
    have := sq_mul_exp_neg_sq_le (2 * a) h2a_pos u
    convert this using 2
    ring_nf
  have h_lhs_nonneg : 0 ≤ |u| * Real.exp (-a * u^2) := by positivity
  have h_lhs_sq : (|u| * Real.exp (-a * u^2))^2 = u^2 * Real.exp (-2 * a * u^2) := by
    rw [mul_pow, sq_abs]
    congr 1
    rw [sq, ← Real.exp_add]
    ring_nf
  have h_rhs_pos : 0 < 2 * a * Real.exp 1 := by positivity
  have h_rhs_sq : (1 / Real.sqrt (2 * a * Real.exp 1))^2 = 1 / (2 * a * Real.exp 1) := by
    rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt h_rhs_pos), one_div]
  have h_rhs_nonneg : 0 ≤ 1 / Real.sqrt (2 * a * Real.exp 1) := by positivity
  rw [← Real.sqrt_sq h_lhs_nonneg, ← Real.sqrt_sq h_rhs_nonneg, h_lhs_sq, h_rhs_sq]
  exact Real.sqrt_le_sqrt h_sq_bound

/-!
## Polynomial × Gaussian bounds for `a = 1/(2σ²)`

The bounds above, specialized to `a = 1/(2σ²)` and to `a = 1/4`, with simplified right-hand
sides:
- `u² * exp(-u²/(2σ²)) ≤ 2σ²/e`
- `|u| * exp(-u²/(2σ²)) ≤ σ/√e`
-/

/-- For `σ² > 0`, `u² · exp(-u²/(2σ²)) ≤ 2σ²/e`: `sq_mul_exp_neg_sq_le` with `a = 1/(2σ²)`. -/
lemma sq_mul_exp_neg_div_two_sigma_le (σsq u : ℝ) (hσsq : 0 < σsq) :
    u^2 * Real.exp (-u^2 / (2 * σsq)) ≤ 2 * σsq / Real.exp 1 := by
  have ha : 0 < 1 / (2 * σsq) := by positivity
  have h := sq_mul_exp_neg_sq_le (1 / (2 * σsq)) ha u
  have h_rhs : 1 / (1 / (2 * σsq) * Real.exp 1) = 2 * σsq / Real.exp 1 := by
    field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hσsq]
  have h_lhs : -(1 / (2 * σsq)) * u^2 = -u^2 / (2 * σsq) := by field_simp
  rw [h_lhs, h_rhs] at h
  exact h

/-- For `σ² > 0`, `|u| · exp(-u²/(2σ²)) ≤ √σ²/√e = σ/√e`: `abs_mul_exp_neg_sq_le` with
`a = 1/(2σ²)`. -/
lemma abs_mul_exp_neg_div_two_sigma_le (σsq u : ℝ) (hσsq : 0 < σsq) :
    |u| * Real.exp (-u^2 / (2 * σsq)) ≤ Real.sqrt σsq / Real.sqrt (Real.exp 1) := by
  have ha : 0 < 1 / (2 * σsq) := by positivity
  have h := abs_mul_exp_neg_sq_le (1 / (2 * σsq)) ha u
  have h_rhs : 1 / Real.sqrt (2 * (1 / (2 * σsq)) * Real.exp 1) =
      Real.sqrt σsq / Real.sqrt (Real.exp 1) := by
    have h1 : 2 * (1 / (2 * σsq)) * Real.exp 1 = Real.exp 1 / σsq := by field_simp
    rw [h1, Real.sqrt_div (Real.exp_nonneg 1), one_div, inv_div]
  have h_lhs : -(1 / (2 * σsq)) * u^2 = -u^2 / (2 * σsq) := by field_simp
  rw [h_lhs, h_rhs] at h
  exact h

/-- For `0 < σ² ≤ 1`, `|u| · exp(-u²/(2σ²)) ≤ 1/√e`. -/
lemma abs_mul_exp_neg_div_two_sigma_le_inv_sqrt_e (σsq u : ℝ) (hσsq : 0 < σsq) (hσsq_le : σsq ≤ 1) :
    |u| * Real.exp (-u^2 / (2 * σsq)) ≤ 1 / Real.sqrt (Real.exp 1) := by
  have h := abs_mul_exp_neg_div_two_sigma_le σsq u hσsq
  have h_sqrt_le : Real.sqrt σsq ≤ 1 := Real.sqrt_le_one.mpr hσsq_le
  calc |u| * Real.exp (-u^2 / (2 * σsq))
      ≤ Real.sqrt σsq / Real.sqrt (Real.exp 1) := h
    _ ≤ 1 / Real.sqrt (Real.exp 1) := by
        apply div_le_div_of_nonneg_right h_sqrt_le
        exact le_of_lt (Real.sqrt_pos.mpr (Real.exp_pos 1))

/-- `|u| · exp(-u²/4) ≤ √(2/e)`: `abs_mul_exp_neg_sq_le` with `a = 1/4`. -/
lemma abs_mul_exp_neg_quarter_sq_le (u : ℝ) :
    |u| * Real.exp (-(1/4) * u^2) ≤ Real.sqrt (2 / Real.exp 1) := by
  have h := abs_mul_exp_neg_sq_le (1/4) (by norm_num : (0:ℝ) < 1/4) u
  have h_rhs : 1 / Real.sqrt (2 * (1/4) * Real.exp 1) = Real.sqrt (2 / Real.exp 1) := by
    have h1 : 2 * (1/4 : ℝ) * Real.exp 1 = Real.exp 1 / 2 := by ring
    rw [h1, Real.sqrt_div (Real.exp_nonneg 1), one_div, inv_div,
        Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  rw [h_rhs] at h
  exact h

/-!
## A three-term polynomial × Gaussian bound

To bound `|-ρu²/σ² + uy + ρ| · exp(-u²/(2σ²))`, split the factor into three terms and bound each:
1. `exp · |ρ| · u² / σ² ≤ |ρ| · (2/e)` (by `sq_mul_exp_neg_div_two_sigma_le`);
2. `exp · |u| · |y| ≤ |y| / √e` when `σ² ≤ 1` (by
   `abs_mul_exp_neg_div_two_sigma_le_inv_sqrt_e`);
3. `exp · |ρ| ≤ 1` when `|ρ| ≤ 1`.

The sum is at most `2/e + |y|/√e + 1 ≤ 2 + 2y²`.
-/

/-- For `σ² > 0`, `exp(-u²/(2σ²)) · |ρ| u² / σ² ≤ |ρ| · (2/e)`. First term of the three-term
bound. -/
lemma exp_mul_rho_sq_div_sigma_le (σsq ρ u : ℝ) (hσsq : 0 < σsq) :
    Real.exp (-u^2 / (2 * σsq)) * (|ρ| * u^2 / σsq) ≤ |ρ| * (2 / Real.exp 1) := by
  have h := sq_mul_exp_neg_div_two_sigma_le σsq u hσsq
  calc Real.exp (-u^2 / (2 * σsq)) * (|ρ| * u^2 / σsq)
      = |ρ| / σsq * (u^2 * Real.exp (-u^2 / (2 * σsq))) := by ring
    _ ≤ |ρ| / σsq * (2 * σsq / Real.exp 1) := by
        apply mul_le_mul_of_nonneg_left h (by positivity)
    _ = |ρ| * (2 / Real.exp 1) := by field_simp [ne_of_gt hσsq, ne_of_gt (Real.exp_pos 1)]

/-- For `0 < σ² ≤ 1`, `exp(-u²/(2σ²)) · |u| · |y| ≤ |y| / √e`. Second term of the three-term
bound. -/
lemma exp_mul_abs_u_abs_y_le (σsq u y : ℝ) (hσsq : 0 < σsq) (hσsq_le : σsq ≤ 1) :
    Real.exp (-u^2 / (2 * σsq)) * (|u| * |y|) ≤ |y| / Real.sqrt (Real.exp 1) := by
  have h := abs_mul_exp_neg_div_two_sigma_le_inv_sqrt_e σsq u hσsq hσsq_le
  calc Real.exp (-u^2 / (2 * σsq)) * (|u| * |y|)
      = |y| * (|u| * Real.exp (-u^2 / (2 * σsq))) := by ring
    _ ≤ |y| * (1 / Real.sqrt (Real.exp 1)) := by
        apply mul_le_mul_of_nonneg_left h (abs_nonneg y)
    _ = |y| / Real.sqrt (Real.exp 1) := by ring

/-- For `σ² > 0` and `|ρ| ≤ 1`, `exp(-u²/(2σ²)) · |ρ| ≤ 1`. Third term of the three-term bound. -/
lemma exp_mul_abs_rho_le_one (σsq ρ u : ℝ) (hσsq : 0 < σsq) (hρ : |ρ| ≤ 1) :
    Real.exp (-u^2 / (2 * σsq)) * |ρ| ≤ 1 := by
  have h_exp_le : Real.exp (-u^2 / (2 * σsq)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h_nonneg : 0 ≤ u^2 / (2 * σsq) := by positivity
    have h_neg : -u^2 / (2 * σsq) = -(u^2 / (2 * σsq)) := by ring
    rw [h_neg]
    linarith
  calc Real.exp (-u^2 / (2 * σsq)) * |ρ|
      ≤ 1 * |ρ| := by apply mul_le_mul_of_nonneg_right h_exp_le (abs_nonneg ρ)
    _ = |ρ| := one_mul _
    _ ≤ 1 := hρ

/-- `2/e + |y|/√e + 1 ≤ 2 + 2y²`, the last step of the three-term bound. -/
lemma three_term_bound_le_two_plus_two_sq (y : ℝ) :
    2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1 ≤ 2 + 2 * y^2 := by
  -- It suffices that `2y² - |y|/√e + 1 - 2/e ≥ 0`:
  -- Complete the square: 2(|y| - 1/(4√e))² - 1/(8e) + 1 - 2/e
  -- Since e ≥ 17/8, we have 1 - 2/e - 1/(8e) = (8e - 17)/(8e) ≥ 0
  have h_e_pos : Real.exp 1 > 0 := Real.exp_pos 1
  have h_e_ge : Real.exp 1 ≥ 17/8 := by
    have h_exp_half : Real.exp (1/2 : ℝ) > 1 + 1/2 := by
      have := Real.add_one_lt_exp (by norm_num : (1/2 : ℝ) ≠ 0)
      linarith
    have h_exp_one : Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by
      calc
        Real.exp 1 = Real.exp ((1/2 : ℝ) + 1/2) := by congr; ring
        _ = Real.exp (1/2) * Real.exp (1/2) := by rw [Real.exp_add]
    have h_gt : Real.exp 1 > 17/8 := by
      calc Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := h_exp_one
        _ > (1 + 1/2) * (1 + 1/2) := by nlinarith [Real.exp_pos (1/2 : ℝ), h_exp_half]
        _ = 9/4 := by norm_num
        _ > 17/8 := by norm_num
    linarith
  have h_sqrt_e_pos : Real.sqrt (Real.exp 1) > 0 := Real.sqrt_pos.mpr h_e_pos
  have h_sqrt_e_ne : Real.sqrt (Real.exp 1) ≠ 0 := ne_of_gt h_sqrt_e_pos
  have h_key : 2 * y^2 - |y| / Real.sqrt (Real.exp 1) + 1 - 2 / Real.exp 1 ≥ 0 := by
    have h1 : 8 * Real.exp 1 - 17 ≥ 0 := by nlinarith [h_e_ge]
    have h2 : (8 * Real.exp 1 - 17) / (8 * Real.exp 1) ≥ 0 := by
      apply div_nonneg h1 (by linarith [h_e_pos])
    have h_sq : 2 * y^2 = 2 * (|y|)^2 := by rw [sq_abs]
    have h_complete : 2 * (|y|)^2 - |y| / Real.sqrt (Real.exp 1) =
        2 * (|y| - 1 / (4 * Real.sqrt (Real.exp 1)))^2 - 1 / (8 * Real.exp 1) := by
      have hsq_e : Real.sqrt (Real.exp 1)^2 = Real.exp 1 := Real.sq_sqrt (le_of_lt h_e_pos)
      field_simp [h_sqrt_e_ne, ne_of_gt h_e_pos]
      ring_nf; rw [hsq_e]; ring
    rw [h_sq, h_complete]
    have h_sq_nonneg : 0 ≤ 2 * (|y| - 1 / (4 * Real.sqrt (Real.exp 1)))^2 := by positivity
    calc 2 * (|y| - 1 / (4 * Real.sqrt (Real.exp 1)))^2 - 1 / (8 * Real.exp 1) + 1 - 2 / Real.exp 1
        = 2 * (|y| - 1 / (4 * Real.sqrt (Real.exp 1)))^2 + (1 - 2 / Real.exp 1 - 1 / (8 * Real.exp 1)) := by ring
      _ = 2 * (|y| - 1 / (4 * Real.sqrt (Real.exp 1)))^2 + (8 * Real.exp 1 - 17) / (8 * Real.exp 1) := by
          congr 1; field_simp [ne_of_gt h_e_pos]; ring
      _ ≥ 0 + 0 := by linarith [h_sq_nonneg, h2]
      _ = 0 := by ring
  linarith

/-- The three-term bound: for `0 < σ² ≤ 1` and `|ρ| ≤ 1`,
    `exp(-u²/(2σ²)) · |-ρu²/σ² + uy + ρ| ≤ 2 + 2y²`.
It combines the three term bounds with `three_term_bound_le_two_plus_two_sq`. -/
lemma exp_mul_factor_le_two_plus_two_sq (σsq ρ u y : ℝ)
    (hσsq : 0 < σsq) (hσsq_le : σsq ≤ 1) (hρ : |ρ| ≤ 1) :
    Real.exp (-u^2 / (2 * σsq)) * |-ρ * u^2 / σsq + u * y + ρ| ≤ 2 + 2 * y^2 := by
  have h_factor_bound : |-ρ * u^2 / σsq + u * y + ρ| ≤ |ρ| * u^2 / σsq + |u| * |y| + |ρ| := by
    have h1 : |-ρ * u^2 / σsq + u * y + ρ| ≤ |-ρ * u^2 / σsq| + |u * y + ρ| := by
      have : -ρ * u^2 / σsq + u * y + ρ = -ρ * u^2 / σsq + (u * y + ρ) := by ring
      rw [this]; exact abs_add_le (-ρ * u^2 / σsq) (u * y + ρ)
    have h2 : |u * y + ρ| ≤ |u * y| + |ρ| := abs_add_le (u * y) ρ
    have h3 : |-ρ * u^2 / σsq| = |ρ| * u^2 / σsq := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u), abs_of_pos hσsq]
    have h4 : |u * y| = |u| * |y| := abs_mul u y
    linarith [h1, h2, h3, h4]
  have h_sq := exp_mul_rho_sq_div_sigma_le σsq ρ u hσsq
  have h_lin := exp_mul_abs_u_abs_y_le σsq u y hσsq hσsq_le
  have h_const := exp_mul_abs_rho_le_one σsq ρ u hσsq hρ
  have h_three := three_term_bound_le_two_plus_two_sq y
  calc Real.exp (-u^2 / (2 * σsq)) * |-ρ * u^2 / σsq + u * y + ρ|
      ≤ Real.exp (-u^2 / (2 * σsq)) * (|ρ| * u^2 / σsq + |u| * |y| + |ρ|) := by
          apply mul_le_mul_of_nonneg_left h_factor_bound (Real.exp_nonneg _)
    _ = Real.exp (-u^2 / (2 * σsq)) * (|ρ| * u^2 / σsq) +
        Real.exp (-u^2 / (2 * σsq)) * (|u| * |y|) +
        Real.exp (-u^2 / (2 * σsq)) * |ρ| := by ring
    _ ≤ |ρ| * (2 / Real.exp 1) + |y| / Real.sqrt (Real.exp 1) + 1 := by linarith [h_sq, h_lin, h_const]
    _ ≤ 1 * (2 / Real.exp 1) + |y| / Real.sqrt (Real.exp 1) + 1 := by
        have h_e_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have h_coeff_pos : 0 < 2 / Real.exp 1 := by positivity
        have h_mul_le : |ρ| * (2 / Real.exp 1) ≤ 1 * (2 / Real.exp 1) := by
          apply mul_le_mul_of_nonneg_right hρ (le_of_lt h_coeff_pos)
        linarith
    _ = 2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1 := by ring
    _ ≤ 2 + 2 * y^2 := h_three

/-- For `0 < c ≤ σ² ≤ 1`,
    `exp(-u²/(2σ²)) · (u²/σ² + |u||y| + 1) / σ² ≤ (1/c) · (2/e + |y|/√e + 1)`.

This gives a bound on the derivative of the bivariate Gaussian density that depends on a fixed
lower bound `c` for the variance instead of on `σ²`. -/
lemma exp_mul_poly_div_sigma_le (σsq c u y : ℝ)
    (hσsq_pos : 0 < σsq) (hσsq_le_one : σsq ≤ 1) (hc_pos : 0 < c) (hc_le : c ≤ σsq) :
    Real.exp (-u^2 / (2 * σsq)) * (u^2 / σsq + |u| * |y| + 1) / σsq ≤
    (1 / c) * (2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1) := by
  have hσsq_ne : σsq ≠ 0 := ne_of_gt hσsq_pos
  have h_sqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have h_sqrt_σsq_pos : 0 < Real.sqrt σsq := Real.sqrt_pos.mpr hσsq_pos
  have h_sqrt_le : Real.sqrt c ≤ Real.sqrt σsq := Real.sqrt_le_sqrt hc_le
  -- the helper bounds with `a = 1/(2σsq)`
  have h_sq_bound := sq_mul_exp_neg_div_two_sigma_le σsq u hσsq_pos
  have h_lin_bound := abs_mul_exp_neg_div_two_sigma_le σsq u hσsq_pos
  have h_c_inv_le : 1 / σsq ≤ 1 / c := div_le_div_of_nonneg_left (by norm_num) hc_pos hc_le
  have h_sqrt_c_inv_le : 1 / Real.sqrt σsq ≤ 1 / Real.sqrt c :=
    div_le_div_of_nonneg_left (by norm_num) h_sqrt_c_pos h_sqrt_le
  have hc_le_one : c ≤ 1 := le_trans hc_le hσsq_le_one
  have h_sqrt_c_le_one : Real.sqrt c ≤ 1 := by
    calc Real.sqrt c ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hc_le_one
      _ = 1 := Real.sqrt_one
  -- Bound term 1: exp * u²/σsq / σsq
  have h_term1 : Real.exp (-u^2 / (2 * σsq)) * u^2 / σsq^2 ≤ 2 / (Real.exp 1 * c) := by
    have h1 : Real.exp (-u^2 / (2 * σsq)) * u^2 ≤ 2 * σsq / Real.exp 1 := by
      calc Real.exp (-u^2 / (2 * σsq)) * u^2 = u^2 * Real.exp (-u^2 / (2 * σsq)) := by ring
        _ ≤ 2 * σsq / Real.exp 1 := h_sq_bound
    calc Real.exp (-u^2 / (2 * σsq)) * u^2 / σsq^2
        ≤ (2 * σsq / Real.exp 1) / σsq^2 := div_le_div_of_nonneg_right h1 (sq_nonneg σsq)
      _ = 2 / (Real.exp 1 * σsq) := by
          have h_e_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
          field_simp [hσsq_ne, h_e_ne, sq]
      _ ≤ 2 / (Real.exp 1 * c) := by
          apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity)
          exact mul_le_mul_of_nonneg_left hc_le (le_of_lt (Real.exp_pos 1))
  -- Bound term 2: exp * |u||y| / σsq
  have h_term2 : Real.exp (-u^2 / (2 * σsq)) * |u| * |y| / σsq ≤
      |y| / (Real.sqrt (Real.exp 1) * Real.sqrt c) := by
    have h1 : Real.exp (-u^2 / (2 * σsq)) * |u| ≤ Real.sqrt σsq / Real.sqrt (Real.exp 1) := by
      calc Real.exp (-u^2 / (2 * σsq)) * |u| = |u| * Real.exp (-u^2 / (2 * σsq)) := by ring
        _ ≤ Real.sqrt σsq / Real.sqrt (Real.exp 1) := h_lin_bound
    calc Real.exp (-u^2 / (2 * σsq)) * |u| * |y| / σsq
        = |y| * (Real.exp (-u^2 / (2 * σsq)) * |u|) / σsq := by ring
      _ ≤ |y| * (Real.sqrt σsq / Real.sqrt (Real.exp 1)) / σsq := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos)
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
      _ = |y| / (Real.sqrt (Real.exp 1) * Real.sqrt σsq) := by
          have h_sqrt_ne : Real.sqrt σsq ≠ 0 := h_sqrt_σsq_pos.ne'
          have h_sqrt_e_ne : Real.sqrt (Real.exp 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos 1))
          have h_σsq_sqrt : σsq = Real.sqrt σsq ^ 2 := (Real.sq_sqrt (le_of_lt hσsq_pos)).symm
          rw [h_σsq_sqrt]
          simp only [Real.sqrt_sq (le_of_lt h_sqrt_σsq_pos)]
          field_simp [h_sqrt_ne, h_sqrt_e_ne]
      _ ≤ |y| / (Real.sqrt (Real.exp 1) * Real.sqrt c) := by
          apply div_le_div_of_nonneg_left (abs_nonneg y) (by positivity)
          exact mul_le_mul_of_nonneg_left h_sqrt_le (le_of_lt (Real.sqrt_pos.mpr (Real.exp_pos 1)))
  -- Bound term 3: exp / σsq ≤ 1/c
  have h_term3 : Real.exp (-u^2 / (2 * σsq)) / σsq ≤ 1 / c := by
    have h_exp_le_one : Real.exp (-u^2 / (2 * σsq)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg u]
    calc Real.exp (-u^2 / (2 * σsq)) / σsq
        ≤ 1 / σsq := div_le_div_of_nonneg_right h_exp_le_one (le_of_lt hσsq_pos)
      _ ≤ 1 / c := h_c_inv_le
  -- For term 2: `c ≤ √c` when `c ≤ 1`, so `1/(√e √c) ≤ 1/(√e c)`.
  have h_term2_le : |y| / (Real.sqrt (Real.exp 1) * Real.sqrt c) ≤ |y| / (Real.sqrt (Real.exp 1) * c) := by
    apply div_le_div_of_nonneg_left (abs_nonneg y) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.sqrt_pos.mpr (Real.exp_pos 1)))
    calc c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt (le_of_lt hc_pos)).symm
      _ ≤ 1 * Real.sqrt c := mul_le_mul_of_nonneg_right h_sqrt_c_le_one (le_of_lt h_sqrt_c_pos)
      _ = Real.sqrt c := by ring
  have h_lhs_split : Real.exp (-u^2 / (2 * σsq)) * (u^2 / σsq + |u| * |y| + 1) / σsq =
      Real.exp (-u^2 / (2 * σsq)) * u^2 / σsq^2 +
      Real.exp (-u^2 / (2 * σsq)) * |u| * |y| / σsq +
      Real.exp (-u^2 / (2 * σsq)) / σsq := by field_simp [hσsq_ne]
  have h_rhs_split : (1 / c) * (2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1) =
      2 / (Real.exp 1 * c) + |y| / (Real.sqrt (Real.exp 1) * c) + 1 / c := by
    field_simp [ne_of_gt hc_pos, ne_of_gt (Real.exp_pos 1)]
  rw [h_lhs_split, h_rhs_split]
  linarith [h_term1, h_term2, h_term2_le, h_term3]
end Gaussian
