import Gaussian.Bivariate.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Topology.Order.Basic

/-!
# The bivariate Gaussian density

The density `bivariateGaussianPDF ρ x y = (2π√(1-ρ²))⁻¹ exp(-(x² - 2ρxy + y²)/(2(1-ρ²)))`,
its positivity and symmetry, the bound by a one-dimensional Gaussian after completing the
square, and the decay of `PDF · (linear term)` at infinity used in the integrations by parts
of Plackett's formula.
-/

namespace Gaussian
open Filter Real

/-- The standard bivariate Gaussian density with correlation `ρ`:
  `f(x,y) = (2π√(1-ρ²))⁻¹ exp(-Q(x,y)/(2(1-ρ²)))`, where `Q(x,y) = x² - 2ρxy + y²`.

The expression is defined for every real `ρ`, but is the density of a Gaussian vector only
when `|ρ| < 1`, where `Q` is positive definite. The log-density
`log f(x,y) = const - Q(x,y)/(2(1-ρ²))` is then strictly concave in `(x,y)`. -/
noncomputable def bivariateGaussianPDF (ρ x y : ℝ) : ℝ :=
  let σ := Real.sqrt (1 - ρ^2)
  (2 * Real.pi * σ)⁻¹ * Real.exp (-(x^2 - 2*ρ*x*y + y^2) / (2 * (1 - ρ^2)))

/-- The bivariate Gaussian PDF is strictly positive for |ρ| < 1. -/
lemma bivariateGaussianPDF_pos (ρ x y : ℝ) (hρ : |ρ| < 1) :
    0 < bivariateGaussianPDF ρ x y := by
  unfold bivariateGaussianPDF
  apply mul_pos
  · exact bivariateGaussian_normalization_pos ρ hρ
  · exact Real.exp_pos _

/-- The bivariate Gaussian PDF is nonnegative. -/
lemma bivariateGaussianPDF_nonneg (ρ x y : ℝ) :
    0 ≤ bivariateGaussianPDF ρ x y := by
  unfold bivariateGaussianPDF
  apply mul_nonneg
  · apply inv_nonneg_of_nonneg
    apply mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · exact Real.exp_nonneg _

/-- The density is symmetric in its spatial arguments: `f(x, y; ρ) = f(y, x; ρ)`, because the
quadratic form `x² - 2ρxy + y²` is symmetric in `x` and `y`. -/
lemma bivariateGaussianPDF_symmetric (ρ x y : ℝ) :
    bivariateGaussianPDF ρ x y = bivariateGaussianPDF ρ y x := by
  unfold bivariateGaussianPDF
  -- The quadratic form x² - 2ρxy + y² is symmetric
  have h : x^2 - 2 * ρ * x * y + y^2 = y^2 - 2 * ρ * y * x + x^2 := by ring
  rw [h]

/-! ### PDF Bound by Shifted Gaussian

The bivariate PDF can be bounded by a 1D Gaussian after completing the square.
This bound is used in the decay estimates. -/

/-- The bivariate Gaussian PDF is bounded by a 1D Gaussian in the shifted variable.

Completing the square: `x² - 2ρxy + y² = (y - ρx)² + (1-ρ²)x²`,
so the exponent satisfies `-(x² - 2ρxy + y²)/(2(1-ρ²)) ≤ -(y - ρx)²/(2(1-ρ²))`.
Hence `f(x,y) ≤ C · exp(-(y - ρx)²/(2(1-ρ²)))`. -/
lemma bivariateGaussianPDF_le_shifted_gaussian (ρ x y : ℝ) (hσsq : 0 < 1 - ρ^2) :
    bivariateGaussianPDF ρ x y ≤
    (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-(y - ρ * x)^2 / (2 * (1 - ρ^2))) := by
  unfold bivariateGaussianPDF
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp_of_le
    apply div_le_div_of_nonneg_right _ (le_of_lt (by positivity : 0 < 2 * (1 - ρ^2)))
    apply neg_le_neg
    rw [quadratic_completion_y]
    have h_pos : 0 ≤ x^2 * (1 - ρ^2) := mul_nonneg (sq_nonneg x) (le_of_lt hσsq)
    linarith
  · apply inv_nonneg_of_nonneg
    apply mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- Symmetric version: PDF bounded by Gaussian in x-shifted variable. -/
lemma bivariateGaussianPDF_le_shifted_gaussian' (ρ x y : ℝ) (hσsq : 0 < 1 - ρ^2) :
    bivariateGaussianPDF ρ x y ≤
    (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-(x - ρ * y)^2 / (2 * (1 - ρ^2))) := by
  unfold bivariateGaussianPDF
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp_of_le
    apply div_le_div_of_nonneg_right _ (le_of_lt (by positivity : 0 < 2 * (1 - ρ^2)))
    apply neg_le_neg
    rw [quadratic_completion_x]
    have h_pos : 0 ≤ y^2 * (1 - ρ^2) := mul_nonneg (sq_nonneg y) (le_of_lt hσsq)
    linarith
  · apply inv_nonneg_of_nonneg
    apply mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-! ### Linear Bounds

Algebraic bounds on linear terms that appear in derivative expressions. -/

/-- The linear term |ρy - x| is bounded by |ρ||y - ρx| + |(1-ρ²)x|.

This follows from: `ρy - x = ρ(y - ρx) - (1 - ρ²)x`. -/
lemma linear_bound_correlation (ρ x y : ℝ) :
    |ρ * y - x| ≤ |ρ| * |y - ρ * x| + |(1 - ρ^2) * x| := by
  calc |ρ * y - x| = |ρ * (y - ρ * x) + ρ^2 * x - x| := by ring_nf
    _ = |ρ * (y - ρ * x) - (1 - ρ^2) * x| := by ring_nf
    _ ≤ |ρ * (y - ρ * x) - 0| + |0 - (1 - ρ^2) * x| := abs_sub_le _ 0 _
    _ = |ρ * (y - ρ * x)| + |(1 - ρ^2) * x| := by simp only [sub_zero, zero_sub, abs_neg]
    _ = |ρ| * |y - ρ * x| + |(1 - ρ^2) * x| := by rw [abs_mul]

/-- Symmetric version: |ρx - y| bounded similarly. -/
lemma linear_bound_correlation' (ρ x y : ℝ) :
    |ρ * x - y| ≤ |ρ| * |x - ρ * y| + |(1 - ρ^2) * y| := by
  calc |ρ * x - y| = |ρ * (x - ρ * y) + ρ^2 * y - y| := by ring_nf
    _ = |ρ * (x - ρ * y) - (1 - ρ^2) * y| := by ring_nf
    _ ≤ |ρ * (x - ρ * y) - 0| + |0 - (1 - ρ^2) * y| := abs_sub_le _ 0 _
    _ = |ρ * (x - ρ * y)| + |(1 - ρ^2) * y| := by simp only [sub_zero, zero_sub, abs_neg]
    _ = |ρ| * |x - ρ * y| + |(1 - ρ^2) * y| := by rw [abs_mul]

/-! ### Decay Lemmas

Products of Gaussians with linear terms tend to 0. -/

/-- Exponential times linear-sum decays at infinity.

For `c > 0`, we have `exp(-c·z²) · (a·|z| + b) → 0` as `z → ±∞`. -/
lemma tendsto_exp_mul_linear_sum_cocompact (c a b : ℝ) (hc : 0 < c) :
    Tendsto (fun z => Real.exp (-c * z^2) * (a * |z| + b)) (cocompact ℝ) (nhds 0) := by
  have h_abs_tendsto : Tendsto (fun z => |z| * Real.exp (-c * z^2)) (cocompact ℝ) (nhds 0) := by
    have h_cocompact := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc 1
    have h_simp : ∀ z, |z| ^ (1:ℝ) * Real.exp (-c * z^2) = |z| * Real.exp (-c * z^2) :=
      fun z => by simp only [Real.rpow_one]
    convert h_cocompact using 1; ext z; exact (h_simp z).symm
  have h_const_tendsto : Tendsto (fun z => Real.exp (-c * z^2)) (cocompact ℝ) (nhds 0) := by
    have h_cocompact := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hc 0
    have h_ne_zero : ∀ᶠ z in cocompact ℝ, z ≠ 0 := isCompact_singleton.compl_mem_cocompact
    have h_simp : ∀ᶠ z in cocompact ℝ, |z| ^ (0:ℝ) * Real.exp (-c * z^2) = Real.exp (-c * z^2) := by
      filter_upwards [h_ne_zero] with z hz'
      simp only [Real.rpow_zero, one_mul]
    exact h_cocompact.congr' h_simp
  -- exp(-cz²) * (a|z| + b) = a * (|z| * exp(-cz²)) + b * exp(-cz²)
  have h_eq : ∀ z, Real.exp (-c * z^2) * (a * |z| + b) =
      a * (|z| * Real.exp (-c * z^2)) + b * Real.exp (-c * z^2) := fun z => by ring
  simp_rw [h_eq]
  rw [show (0 : ℝ) = a * 0 + b * 0 by ring]
  exact h_abs_tendsto.const_mul a |>.add (h_const_tendsto.const_mul b)

/-- `exp(-c·z²) · (a·|z| + b) → 0` as `z → -∞`, for `c > 0`. -/
lemma tendsto_exp_mul_linear_sum_atBot (c a b : ℝ) (hc : 0 < c) :
    Tendsto (fun z => Real.exp (-c * z^2) * (a * |z| + b)) atBot (nhds 0) := by
  have h_atBot_le : atBot ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_left
  exact (tendsto_exp_mul_linear_sum_cocompact c a b hc).mono_left h_atBot_le

/-- `exp(-c·z²) · (a·|z| + b) → 0` as `z → +∞`, for `c > 0`. -/
lemma tendsto_exp_mul_linear_sum_atTop (c a b : ℝ) (hc : 0 < c) :
    Tendsto (fun z => Real.exp (-c * z^2) * (a * |z| + b)) atTop (nhds 0) := by
  have h_atTop_le : atTop ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_right
  exact (tendsto_exp_mul_linear_sum_cocompact c a b hc).mono_left h_atTop_le

/-- For `|ρ| < 1` and fixed `x`, `bivariateGaussianPDF ρ x y · (ρy - x) → 0` as `y → -∞`.

This is the boundary term in the integrations by parts of Plackett's formula. The density
decays like `exp(-c(y - ρx)²)`, which beats the linear growth of `ρy - x`. -/
lemma tendsto_pdf_mul_linear_atBot (ρ x : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun y => bivariateGaussianPDF ρ x y * (ρ * y - x)) atBot (nhds 0) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  -- First prove |f · (ρy - x)| → 0
  have h_abs_tendsto : Tendsto (fun y => |bivariateGaussianPDF ρ x y * (ρ * y - x)|) atBot (nhds 0) := by
    -- |f · (ρy - x)| = f · |ρy - x| since f ≥ 0
    have h_eq : ∀ y, |bivariateGaussianPDF ρ x y * (ρ * y - x)| =
        bivariateGaussianPDF ρ x y * |ρ * y - x| := fun y => by
      rw [abs_mul, abs_of_nonneg (bivariateGaussianPDF_nonneg ρ x y)]
    simp_rw [h_eq]
    -- Apply squeeze with the shifted Gaussian bound
    have hc : 0 < 1 / (2 * (1 - ρ^2)) := by positivity
    apply squeeze_zero'
    · filter_upwards with y using mul_nonneg (bivariateGaussianPDF_nonneg ρ x y) (abs_nonneg _)
    · filter_upwards with y
      calc bivariateGaussianPDF ρ x y * |ρ * y - x|
          ≤ ((2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
              Real.exp (-(y - ρ * x)^2 / (2 * (1 - ρ^2)))) * |ρ * y - x| := by
            apply mul_le_mul_of_nonneg_right (bivariateGaussianPDF_le_shifted_gaussian ρ x y hσsq_pos)
              (abs_nonneg _)
        _ = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
            (Real.exp (-(y - ρ * x)^2 / (2 * (1 - ρ^2))) * |ρ * y - x|) := by ring
        _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
            (Real.exp (-(1 / (2 * (1 - ρ^2))) * (y - ρ * x)^2) *
             (|ρ| * |y - ρ * x| + |(1 - ρ^2) * x|)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h_exp_eq : -(y - ρ * x)^2 / (2 * (1 - ρ^2)) = -(1 / (2 * (1 - ρ^2))) * (y - ρ * x)^2 := by
            field_simp
          rw [h_exp_eq]
          apply mul_le_mul_of_nonneg_left (linear_bound_correlation ρ x y) (Real.exp_nonneg _)
    · -- Upper bound → 0
      rw [show (0 : ℝ) = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * 0 by ring]
      apply Tendsto.const_mul
      -- Change of variables: z = y - ρx → -∞ as y → -∞
      have h_shift : Tendsto (fun y => y - ρ * x) atBot atBot :=
        tendsto_atBot_add_const_right _ _ tendsto_id
      -- Apply the exponential decay lemma
      exact (tendsto_exp_mul_linear_sum_atBot _ |ρ| |(1 - ρ^2) * x| hc).comp h_shift
  -- |f · (ρy - x)| → 0 implies f · (ρy - x) → 0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simp only [norm_eq_abs]; exact h_abs_tendsto)

/-- Symmetric version: for `|ρ| < 1` and fixed `y`, `bivariateGaussianPDF ρ x y · (ρx - y) → 0`
as `x → -∞`. -/
lemma tendsto_pdf_mul_linear_atBot' (ρ y : ℝ) (hρ : |ρ| < 1) :
    Tendsto (fun x => bivariateGaussianPDF ρ x y * (ρ * x - y)) atBot (nhds 0) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_abs_tendsto : Tendsto (fun x => |bivariateGaussianPDF ρ x y * (ρ * x - y)|) atBot (nhds 0) := by
    have h_eq : ∀ x, |bivariateGaussianPDF ρ x y * (ρ * x - y)| =
        bivariateGaussianPDF ρ x y * |ρ * x - y| := fun x => by
      rw [abs_mul, abs_of_nonneg (bivariateGaussianPDF_nonneg ρ x y)]
    simp_rw [h_eq]
    have hc : 0 < 1 / (2 * (1 - ρ^2)) := by positivity
    apply squeeze_zero'
    · filter_upwards with x using mul_nonneg (bivariateGaussianPDF_nonneg ρ x y) (abs_nonneg _)
    · filter_upwards with x
      calc bivariateGaussianPDF ρ x y * |ρ * x - y|
          ≤ ((2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
              Real.exp (-(x - ρ * y)^2 / (2 * (1 - ρ^2)))) * |ρ * x - y| := by
            apply mul_le_mul_of_nonneg_right (bivariateGaussianPDF_le_shifted_gaussian' ρ x y hσsq_pos)
              (abs_nonneg _)
        _ = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
            (Real.exp (-(x - ρ * y)^2 / (2 * (1 - ρ^2))) * |ρ * x - y|) := by ring
        _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
            (Real.exp (-(1 / (2 * (1 - ρ^2))) * (x - ρ * y)^2) *
             (|ρ| * |x - ρ * y| + |(1 - ρ^2) * y|)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h_exp_eq : -(x - ρ * y)^2 / (2 * (1 - ρ^2)) = -(1 / (2 * (1 - ρ^2))) * (x - ρ * y)^2 := by
            field_simp
          rw [h_exp_eq]
          apply mul_le_mul_of_nonneg_left (linear_bound_correlation' ρ x y) (Real.exp_nonneg _)
    · rw [show (0 : ℝ) = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * 0 by ring]
      apply Tendsto.const_mul
      have h_shift : Tendsto (fun x => x - ρ * y) atBot atBot :=
        tendsto_atBot_add_const_right _ _ tendsto_id
      exact (tendsto_exp_mul_linear_sum_atBot _ |ρ| |(1 - ρ^2) * y| hc).comp h_shift
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simp only [norm_eq_abs]; exact h_abs_tendsto)
end Gaussian
