import Gaussian.Bivariate.Density.Differentiability
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Filter

/-!
# Asymptotic decay of the bivariate Gaussian PDF

For `|ρ| < 1` and a fixed value of the other coordinate, the bivariate Gaussian PDF tends to
zero as either coordinate tends to `±∞`. This is used for integration by parts with vanishing
boundary terms in Plackett's formula. -/

/-! ### Auxiliary limits -/

/-- `z²` tends to `+∞` as `z → -∞`. -/
lemma tendsto_sq_atBot_atTop : Tendsto (fun z : ℝ => z^2) atBot atTop := by
  have h1 : Tendsto (fun z : ℝ => |z|) atBot atTop := tendsto_abs_atBot_atTop
  have h2 : Tendsto (fun w : ℝ => w * w) atTop atTop := tendsto_mul_self_atTop
  have h3 : Tendsto (fun z : ℝ => |z| * |z|) atBot atTop := h2.comp h1
  have h4 : (fun z : ℝ => z^2) = (fun z => |z| * |z|) := by
    ext z
    calc z^2 = |z|^2 := (sq_abs z).symm
         _ = |z| * |z| := sq |z|
  rw [h4]
  exact h3

/-- `z²` tends to `+∞` as `z → +∞`. -/
lemma tendsto_sq_atTop_atTop : Tendsto (fun z : ℝ => z^2) atTop atTop := by
  have h : Tendsto (fun w : ℝ => w * w) atTop atTop := tendsto_mul_self_atTop
  have heq : (fun z : ℝ => z^2) = (fun z => z * z) := by ext z; ring
  rw [heq]
  exact h

/-- For `|ρ| < 1`, the normalization constant `(2π√(1-ρ²))⁻¹` of the PDF is positive. -/
lemma bivariateGaussianPDF_normalization_pos (ρ : ℝ) (hρ : |ρ| < 1) :
    0 < (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  apply inv_pos.mpr
  apply mul_pos
  apply mul_pos
  · linarith
  · exact Real.pi_pos
  · exact Real.sqrt_pos.mpr hσsq_pos

/-! ### Decay along each coordinate -/

/-- For `|ρ| < 1` and fixed `x`, the bivariate Gaussian PDF tends to `0` as `y → -∞`.

The PDF is `C · exp(-Q/(2σ²))` with `Q = x² - 2ρxy + y²` and `σ² = 1 - ρ²`. Since
`Q ≥ (y - ρx)² → +∞`, the exponential tends to `0`. -/
lemma bivariateGaussianPDF_tendsto_zero_atBot (ρ x : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun y => bivariateGaussianPDF ρ x y) atBot (nhds 0) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have h2σsq_pos : 0 < 2 * (1 - ρ^2) := by linarith
  unfold bivariateGaussianPDF
  simp only
  set σsq := 1 - ρ^2
  set C := (2 * Real.pi * Real.sqrt σsq)⁻¹
  -- Step 1: (y - ρx)² → +∞ as y → -∞
  have h_shift_atBot : Tendsto (fun y => y - ρ * x) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have h_shift_sq_atTop : Tendsto (fun y => (y - ρ * x)^2) atBot atTop :=
    tendsto_sq_atBot_atTop.comp h_shift_atBot
  -- Step 2: Q ≥ (y - ρx)² so Q → +∞
  have h_Q_ge : ∀ y, (y - ρ * x)^2 ≤ x^2 - 2 * ρ * x * y + y^2 :=
    fun y => quadratic_ge_shift_sq_y ρ x hσsq_pos y
  have h_Q_atTop : Tendsto (fun y => x^2 - 2 * ρ * x * y + y^2) atBot atTop :=
    tendsto_atTop_mono h_Q_ge h_shift_sq_atTop
  -- Step 3: -Q/(2σsq) → -∞
  have h_neg_Q_atBot : Tendsto (fun y => -(x^2 - 2 * ρ * x * y + y^2)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp h_Q_atTop
  have h_exp_arg_atBot : Tendsto (fun y => -(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)) atBot atBot :=
    Tendsto.atBot_div_const h2σsq_pos h_neg_Q_atBot
  -- Step 4: exp(-Q/(2σsq)) → 0
  have h_exp_zero : Tendsto (fun y => Real.exp (-(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)))
      atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp h_exp_arg_atBot
  have h := Tendsto.const_mul C h_exp_zero
  simp only [mul_zero] at h
  convert h using 1

/-- For `|ρ| < 1` and fixed `y`, the bivariate Gaussian PDF tends to `0` as `x → -∞`. -/
lemma bivariateGaussianPDF_tendsto_zero_atBot' (ρ y : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun x => bivariateGaussianPDF ρ x y) atBot (nhds 0) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have h2σsq_pos : 0 < 2 * (1 - ρ^2) := by linarith
  unfold bivariateGaussianPDF
  simp only
  set σsq := 1 - ρ^2
  set C := (2 * Real.pi * Real.sqrt σsq)⁻¹
  -- Step 1: (x - ρy)² → +∞ as x → -∞
  have h_shift_atBot : Tendsto (fun x => x - ρ * y) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have h_shift_sq_atTop : Tendsto (fun x => (x - ρ * y)^2) atBot atTop :=
    tendsto_sq_atBot_atTop.comp h_shift_atBot
  -- Step 2: Q ≥ (x - ρy)² so Q → +∞
  have h_Q_ge : ∀ x, (x - ρ * y)^2 ≤ x^2 - 2 * ρ * x * y + y^2 :=
    fun x => quadratic_ge_shift_sq_x ρ y hσsq_pos x
  have h_Q_atTop : Tendsto (fun x => x^2 - 2 * ρ * x * y + y^2) atBot atTop :=
    tendsto_atTop_mono h_Q_ge h_shift_sq_atTop
  -- Step 3: -Q/(2σsq) → -∞
  have h_neg_Q_atBot : Tendsto (fun x => -(x^2 - 2 * ρ * x * y + y^2)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp h_Q_atTop
  have h_exp_arg_atBot : Tendsto (fun x => -(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)) atBot atBot :=
    Tendsto.atBot_div_const h2σsq_pos h_neg_Q_atBot
  -- Step 4: exp(-Q/(2σsq)) → 0
  have h_exp_zero : Tendsto (fun x => Real.exp (-(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)))
      atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp h_exp_arg_atBot
  have h := Tendsto.const_mul C h_exp_zero
  simp only [mul_zero] at h
  convert h using 1

/-- For `|ρ| < 1` and fixed `x`, the bivariate Gaussian PDF tends to `0` as `y → +∞`. -/
lemma bivariateGaussianPDF_tendsto_zero_atTop (ρ x : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun y => bivariateGaussianPDF ρ x y) atTop (nhds 0) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have h2σsq_pos : 0 < 2 * (1 - ρ^2) := by linarith
  unfold bivariateGaussianPDF
  simp only
  set σsq := 1 - ρ^2
  set C := (2 * Real.pi * Real.sqrt σsq)⁻¹
  -- Step 1: (y - ρx)² → +∞ as y → +∞
  have h_shift_atTop : Tendsto (fun y => y - ρ * x) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h_shift_sq_atTop : Tendsto (fun y => (y - ρ * x)^2) atTop atTop :=
    tendsto_sq_atTop_atTop.comp h_shift_atTop
  -- Step 2: Q ≥ (y - ρx)² so Q → +∞
  have h_Q_ge : ∀ y, (y - ρ * x)^2 ≤ x^2 - 2 * ρ * x * y + y^2 :=
    fun y => quadratic_ge_shift_sq_y ρ x hσsq_pos y
  have h_Q_atTop : Tendsto (fun y => x^2 - 2 * ρ * x * y + y^2) atTop atTop :=
    tendsto_atTop_mono h_Q_ge h_shift_sq_atTop
  -- Step 3: -Q/(2σsq) → -∞
  have h_neg_Q_atBot : Tendsto (fun y => -(x^2 - 2 * ρ * x * y + y^2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h_Q_atTop
  have h_exp_arg_atBot : Tendsto (fun y => -(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)) atTop atBot :=
    Tendsto.atBot_div_const h2σsq_pos h_neg_Q_atBot
  -- Step 4: exp(-Q/(2σsq)) → 0
  have h_exp_zero : Tendsto (fun y => Real.exp (-(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h_exp_arg_atBot
  have h := Tendsto.const_mul C h_exp_zero
  simp only [mul_zero] at h
  convert h using 1

/-- For `|ρ| < 1` and fixed `y`, the bivariate Gaussian PDF tends to `0` as `x → +∞`. -/
lemma bivariateGaussianPDF_tendsto_zero_atTop' (ρ y : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun x => bivariateGaussianPDF ρ x y) atTop (nhds 0) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have h2σsq_pos : 0 < 2 * (1 - ρ^2) := by linarith
  unfold bivariateGaussianPDF
  simp only
  set σsq := 1 - ρ^2
  set C := (2 * Real.pi * Real.sqrt σsq)⁻¹
  -- Step 1: (x - ρy)² → +∞ as x → +∞
  have h_shift_atTop : Tendsto (fun x => x - ρ * y) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h_shift_sq_atTop : Tendsto (fun x => (x - ρ * y)^2) atTop atTop :=
    tendsto_sq_atTop_atTop.comp h_shift_atTop
  -- Step 2: Q ≥ (x - ρy)² so Q → +∞
  have h_Q_ge : ∀ x, (x - ρ * y)^2 ≤ x^2 - 2 * ρ * x * y + y^2 :=
    fun x => quadratic_ge_shift_sq_x ρ y hσsq_pos x
  have h_Q_atTop : Tendsto (fun x => x^2 - 2 * ρ * x * y + y^2) atTop atTop :=
    tendsto_atTop_mono h_Q_ge h_shift_sq_atTop
  -- Step 3: -Q/(2σsq) → -∞
  have h_neg_Q_atBot : Tendsto (fun x => -(x^2 - 2 * ρ * x * y + y^2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h_Q_atTop
  have h_exp_arg_atBot : Tendsto (fun x => -(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)) atTop atBot :=
    Tendsto.atBot_div_const h2σsq_pos h_neg_Q_atBot
  -- Step 4: exp(-Q/(2σsq)) → 0
  have h_exp_zero : Tendsto (fun x => Real.exp (-(x^2 - 2 * ρ * x * y + y^2) / (2 * σsq)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h_exp_arg_atBot
  have h := Tendsto.const_mul C h_exp_zero
  simp only [mul_zero] at h
  convert h using 1

end Gaussian
