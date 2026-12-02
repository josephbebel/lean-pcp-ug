import Mathlib.Algebra.Order.Star.Real
import Gaussian.Bivariate.ConditionalCDF

/-!
# Conditional standard deviation of the bivariate Gaussian

The conditional standard deviation `σ = √(1-ρ²)`, the conditional argument `(b - ρx)/σ`,
and the limits of the conditional CDF `Φ((b - ρx)/σ)` as `x → ±∞` for `0 < ρ < 1`.
-/

namespace Gaussian
/-- The conditional standard deviation `σ = √(1-ρ²)` of `Y` given `X` for the bivariate
Gaussian. -/
noncomputable def conditionalStdDev (ρ : ℝ) : ℝ := Real.sqrt (1 - ρ^2)

/-- The conditional standard deviation is positive for |ρ| < 1. -/
lemma conditionalStdDev_pos (ρ : ℝ) (hρ : |ρ| < 1) : 0 < conditionalStdDev ρ := by
  unfold conditionalStdDev
  apply Real.sqrt_pos_of_pos
  have h := abs_lt.mp hρ
  nlinarith [sq_nonneg ρ]

/-- The conditional standard deviation is non-negative. -/
lemma conditionalStdDev_nonneg (ρ : ℝ) (_hρ : |ρ| ≤ 1) : 0 ≤ conditionalStdDev ρ := by
  unfold conditionalStdDev
  apply Real.sqrt_nonneg

/-- The conditional argument `(b - ρx)/σ`, with `σ = √(1-ρ²)`, at which the conditional CDF
evaluates `Φ`. -/
noncomputable def conditionalArg (ρ b x : ℝ) : ℝ :=
  (b - ρ * x) / conditionalStdDev ρ

/-- For `0 < ρ < 1`, the conditional argument is strictly decreasing in `x`. -/
lemma conditionalArg_strictAnti (ρ b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    StrictAnti (conditionalArg ρ b) := by
  intro x₁ x₂ hx
  unfold conditionalArg
  apply div_lt_div_of_pos_right _ (conditionalStdDev_pos ρ (abs_lt.mpr ⟨by linarith, hρ.2⟩))
  have h1 : ρ * x₁ < ρ * x₂ := by
    have hpos : 0 < ρ * (x₂ - x₁) := mul_pos hρ.1 (sub_pos.mpr hx)
    nlinarith
  linarith

/-- The conditional argument at x = 0 equals b/σ. -/
lemma conditionalArg_zero (ρ b : ℝ) : conditionalArg ρ b 0 = b / conditionalStdDev ρ := by
  unfold conditionalArg
  simp

/-- The conditional CDF equals `Φ((b - ρx)/σ)` (true by definition). -/
lemma conditionalCDF_eq_stdNormalCDF (ρ b x : ℝ) (_hρ : |ρ| < 1) :
    conditionalCDF_bivariate ρ b x = stdNormalCDF (conditionalArg ρ b x) := by
  unfold conditionalCDF_bivariate conditionalArg conditionalStdDev
  rfl

/-- The conditional CDF lies in `[0,1]`. -/
lemma conditionalCDF_bounded (ρ b x : ℝ) :
    0 ≤ conditionalCDF_bivariate ρ b x ∧ conditionalCDF_bivariate ρ b x ≤ 1 := by
  unfold conditionalCDF_bivariate
  exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩

/-- For `0 < ρ < 1`, the conditional CDF tends to 1 as `x → -∞`, since
`(b - ρx)/σ → +∞`. -/
lemma conditionalCDF_tendsto_one_atBot (ρ b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Filter.Tendsto (conditionalCDF_bivariate ρ b) Filter.atBot (nhds 1) := by
  unfold conditionalCDF_bivariate
  have hσ : 0 < conditionalStdDev ρ := conditionalStdDev_pos ρ (abs_lt.mpr ⟨by linarith, hρ.2⟩)
  apply Filter.Tendsto.comp stdNormalCDF_tendsto_atTop
  -- (b - ρx)/σ → +∞ as x → -∞
  -- written as `c + (-k) * x` with `k = ρ/σ > 0`
  have h_neg : -(ρ / Real.sqrt (1 - ρ^2)) < 0 := neg_neg_of_pos (div_pos hρ.1 hσ)
  have h1 : Filter.Tendsto (fun x => (-(ρ / Real.sqrt (1 - ρ^2))) * x) Filter.atBot Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_neg h_neg).mpr Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x => b / Real.sqrt (1 - ρ^2) + (-(ρ / Real.sqrt (1 - ρ^2))) * x)
                           Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ h1
  convert h2 using 1
  ext x; ring

/-- For `0 < ρ < 1`, the conditional CDF tends to 0 as `x → +∞`, since
`(b - ρx)/σ → -∞`. -/
lemma conditionalCDF_tendsto_zero_atTop (ρ b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Filter.Tendsto (conditionalCDF_bivariate ρ b) Filter.atTop (nhds 0) := by
  unfold conditionalCDF_bivariate
  have hσ : 0 < conditionalStdDev ρ := conditionalStdDev_pos ρ (abs_lt.mpr ⟨by linarith, hρ.2⟩)
  apply Filter.Tendsto.comp stdNormalCDF_tendsto_atBot
  -- (b - ρx)/σ → -∞ as x → +∞
  have h_neg : -(ρ / Real.sqrt (1 - ρ^2)) < 0 := neg_neg_of_pos (div_pos hρ.1 hσ)
  have h1 : Filter.Tendsto (fun x => (-(ρ / Real.sqrt (1 - ρ^2))) * x) Filter.atTop Filter.atBot :=
    (Filter.tendsto_const_mul_atBot_of_neg h_neg).mpr Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x => b / Real.sqrt (1 - ρ^2) + (-(ρ / Real.sqrt (1 - ρ^2))) * x)
                           Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_add_const_left _ _ h1
  convert h2 using 1
  ext x; ring
end Gaussian
