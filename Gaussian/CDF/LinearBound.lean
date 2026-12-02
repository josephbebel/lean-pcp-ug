import Gaussian.CDF.Derivatives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset

/-!
# Linear bounds on the standard normal CDF gap

This file bounds the gap `1/2 - Φ(y)` for `y ≤ 0`, where `Φ` is the standard normal CDF.

## Main results

* `gaussianPDF01_ge_eighth_of_abs_le`: the density is at least `1/8` when `|x| ≤ 1`.
* `stdNormalCDF_gap_ge_abs_div_eight`: for `y ∈ [-1, 0]`, `1/2 - Φ(y) ≥ |y|/8`.
* `stdNormalCDF_gap_ge_eighth_min`: for `y ≥ 0`, `1/2 - Φ(-y) ≥ (1/8) min(y, 1)`.

## Proof strategy

Since `Φ' = φ`, the mean value theorem gives
  `Φ(0) - Φ(y) = φ(ξ) * (0 - y) = φ(ξ) * |y|`  for some `ξ ∈ (y, 0)`.

For `|x| ≤ 1` we have `exp(-x²/2) ≥ exp(-1/2) > 1/2 > √(2π)/8`, so `φ(x) ≥ 1/8` on `[-1, 1]`.
This gives the linear bound on the CDF gap; for `y ≥ 1` monotonicity gives the constant bound
`1/8`.

## Application

The bound `1/2 - Φ(-y) ≥ (1/8) min(y, 1)` is used in `Gaussian.Halfspace.MassTransportBound` to
bound how much mass the Ornstein–Uhlenbeck semigroup moves across a halfspace boundary
(`halfspace_mass_transport_bound`), a step of the time-reversal argument of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-! ### PDF Lower Bounds -/

/-- The standard normal PDF at 0 equals 1/√(2π). -/
lemma gaussianPDF01_zero : gaussianPDF01 0 = 1 / Real.sqrt (2 * Real.pi) := by
  unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal
  simp only [sub_zero, sq, mul_zero, neg_zero, zero_div, Real.exp_zero, NNReal.coe_one, mul_one,
    one_div]

/-- √(2π) < 3 (since 2π < 9). -/
lemma sqrt_two_pi_lt_three : Real.sqrt (2 * Real.pi) < 3 := by
  have h : 2 * Real.pi < 9 := by nlinarith [Real.pi_lt_four]
  have h_pos : 0 ≤ 2 * Real.pi := by positivity
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (3:ℝ) ≥ 0)]
  calc Real.sqrt (2 * Real.pi) < Real.sqrt 9 := Real.sqrt_lt_sqrt h_pos h
    _ = 3 := h9

/-- 1/√(2π) > 1/8, since √(2π) ≈ 2.507 < 3 < 8. -/
lemma one_div_sqrt_two_pi_gt_eighth : 1 / Real.sqrt (2 * Real.pi) > 1 / 8 := by
  have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h_sqrt_lt_8 : Real.sqrt (2 * Real.pi) < 8 := by linarith [sqrt_two_pi_lt_three]
  rw [one_div, one_div]
  exact (inv_lt_inv₀ (by norm_num) h_sqrt_pos).mpr h_sqrt_lt_8

/-- The standard normal PDF at 0 is greater than 1/8. -/
lemma gaussianPDF01_zero_gt_eighth : gaussianPDF01 0 > 1 / 8 := by
  rw [gaussianPDF01_zero]
  exact one_div_sqrt_two_pi_gt_eighth

/-- The PDF formula: gaussianPDF01 x = exp(-x²/2) / √(2π). -/
lemma gaussianPDF01_eq (x : ℝ) :
    gaussianPDF01 x = Real.exp (-(x^2) / 2) / Real.sqrt (2 * Real.pi) := by
  unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one, mul_one]
  ring_nf

/-- exp(1/2) < 2. Proof: exp(1) < 3 < 4, so exp(1/2) = √(exp(1)) < 2. -/
lemma exp_half_lt_two : Real.exp (1/2) < 2 := by
  have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp (1/2) = Real.sqrt (Real.exp 1) := by
    rw [← Real.exp_half]
  rw [h2]
  have h3 : Real.exp 1 < 4 := by linarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (2:ℝ) ≥ 0)]
  calc Real.sqrt (Real.exp 1) < Real.sqrt 4 := Real.sqrt_lt_sqrt (le_of_lt (Real.exp_pos 1)) h3
    _ = 2 := h4

/-- exp(-1/2) > 1/2. This follows from exp(1/2) < 2. -/
lemma exp_neg_half_gt_half : Real.exp (-1/2) > 1/2 := by
  have h : Real.exp (1/2) < 2 := exp_half_lt_two
  have h_inv : (Real.exp (1/2))⁻¹ > 2⁻¹ := (inv_lt_inv₀ (by norm_num : (0:ℝ) < 2) (Real.exp_pos _)).mpr h
  have key : Real.exp (-1/2) = (Real.exp (1/2))⁻¹ := by
    have : (-1:ℝ)/2 = -(1/2) := by ring
    rw [this, Real.exp_neg]
  rw [key, gt_iff_lt, show (1:ℝ)/2 = 2⁻¹ by norm_num]
  rw [show (1:ℝ)/2 = 2⁻¹ by norm_num] at h_inv
  exact h_inv

/-- √(2π)/8 < 1/2 (since √(2π) < 3 < 4). -/
lemma sqrt_two_pi_div_eight_lt_half : Real.sqrt (2 * Real.pi) / 8 < 1/2 := by
  have h1 : Real.sqrt (2 * Real.pi) < 3 := sqrt_two_pi_lt_three
  calc Real.sqrt (2 * Real.pi) / 8 < 3 / 8 := by nlinarith
    _ < 1/2 := by norm_num

/-- `√(2π)/8 < exp(-1/2)`. -/
lemma sqrt_two_pi_div_eight_lt_exp_neg_half :
    Real.sqrt (2 * Real.pi) / 8 < Real.exp (-1/2) := by
  have h1 : Real.sqrt (2 * Real.pi) / 8 < 1/2 := sqrt_two_pi_div_eight_lt_half
  have h2 : (1:ℝ)/2 < Real.exp (-1/2) := exp_neg_half_gt_half
  linarith

/-- The PDF is ≥ 1/8 when |x| ≤ 1.

For |x| ≤ 1: x² ≤ 1, so exp(-x²/2) ≥ exp(-1/2) > 1/2 > √(2π)/8.
Thus PDF(x) = exp(-x²/2)/√(2π) > (√(2π)/8)/√(2π) = 1/8.
-/
lemma gaussianPDF01_ge_eighth_of_abs_le (x : ℝ) (hx : |x| ≤ 1) :
    gaussianPDF01 x ≥ 1 / 8 := by
  rw [gaussianPDF01_eq]
  have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)

  -- x² ≤ 1
  have hx_sq : x^2 ≤ 1 := by
    have h1 : x^2 = |x|^2 := (sq_abs x).symm
    rw [h1]
    have h2 : |x|^2 ≤ 1^2 := by
      apply sq_le_sq'
      · linarith [abs_nonneg x]
      · exact hx
    linarith

  -- exp(-(x²)/2) ≥ exp(-1/2)
  have h_exp_lower : Real.exp (-1/2) ≤ Real.exp (-(x^2)/2) := by
    apply Real.exp_le_exp_of_le
    linarith

  -- √(2π)/8 < exp(-1/2) ≤ exp(-(x²)/2)
  have h_bound : Real.sqrt (2 * Real.pi) / 8 < Real.exp (-(x^2)/2) :=
    lt_of_lt_of_le sqrt_two_pi_div_eight_lt_exp_neg_half h_exp_lower

  -- 1/8 = (√(2π)/8) / √(2π) < exp(-(x²)/2) / √(2π)
  have h_target : 1 / 8 < Real.exp (-(x^2)/2) / Real.sqrt (2 * Real.pi) := by
    calc 1 / 8 = (Real.sqrt (2 * Real.pi) / 8) / Real.sqrt (2 * Real.pi) := by field_simp
      _ < Real.exp (-(x^2)/2) / Real.sqrt (2 * Real.pi) :=
          div_lt_div_of_pos_right h_bound h_sqrt_pos
  linarith

/-- The PDF is ≥ 1/8 on the interval [-1, 0]. -/
lemma gaussianPDF01_ge_eighth_of_mem_Icc (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    gaussianPDF01 x ≥ 1 / 8 := by
  apply gaussianPDF01_ge_eighth_of_abs_le
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-! ### CDF Gap Bounds via Mean Value Theorem -/

/-- The standard normal CDF is differentiable everywhere. -/
lemma stdNormalCDF_differentiableAt (x : ℝ) : DifferentiableAt ℝ stdNormalCDF x :=
  (stdNormalCDF_hasDerivAt x).differentiableAt

/-- The CDF is differentiable on any interval. -/
lemma stdNormalCDF_differentiableOn (s : Set ℝ) : DifferentiableOn ℝ stdNormalCDF s :=
  fun x _ => (stdNormalCDF_differentiableAt x).differentiableWithinAt

/-- The derivative of the CDF equals the PDF. -/
lemma stdNormalCDF_deriv (x : ℝ) : deriv stdNormalCDF x = gaussianPDF01 x :=
  (stdNormalCDF_hasDerivAt x).deriv

/-- For `y ∈ [-1, 0]`, the gap from `1/2` satisfies `1/2 - Φ(y) ≥ |y|/8`.

By the mean value theorem, `Φ(0) - Φ(y) = Φ'(ξ) |y|` for some `ξ ∈ (y, 0)`, and
`Φ'(ξ) = φ(ξ) ≥ 1/8` since `|ξ| ≤ 1`. -/
lemma stdNormalCDF_gap_ge_abs_div_eight (y : ℝ) (hy_neg : y ≤ 0) (hy_bound : -1 ≤ y) :
    1/2 - stdNormalCDF y ≥ |y| / 8 := by
  by_cases hy_zero : y = 0
  · simp [hy_zero, stdNormalCDF_zero]
  · -- y < 0
    have hy_lt : y < 0 := lt_of_le_of_ne hy_neg hy_zero
    -- Mean value theorem: some `ξ ∈ (y, 0)` has `Φ'(ξ) = (Φ(0) - Φ(y))/(0 - y)`
    have h_cont : ContinuousOn stdNormalCDF (Set.Icc y 0) :=
      stdNormalCDF_continuous.continuousOn
    have h_diff : DifferentiableOn ℝ stdNormalCDF (Set.Ioo y 0) :=
      stdNormalCDF_differentiableOn _
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope stdNormalCDF hy_lt h_cont h_diff
    rw [stdNormalCDF_deriv] at hξ_eq

    -- Rewrite the slope equation
    have h_rhs : (stdNormalCDF 0 - stdNormalCDF y) / (0 - y) = (1/2 - stdNormalCDF y) / |y| := by
      rw [stdNormalCDF_zero, abs_of_neg hy_lt]
      ring
    rw [h_rhs] at hξ_eq

    -- `1/2 - Φ(y) = φ(ξ) |y|`
    have hy_abs_pos : |y| > 0 := abs_pos.mpr hy_zero
    have h_gap : 1/2 - stdNormalCDF y = gaussianPDF01 ξ * |y| := by
      field_simp at hξ_eq
      linarith

    -- PDF(ξ) ≥ 1/8 since ξ ∈ (y, 0) ⊆ [-1, 0]
    have hξ_in_range : ξ ∈ Set.Icc (-1 : ℝ) 0 := by
      constructor
      · linarith [hξ_mem.1]
      · exact le_of_lt hξ_mem.2
    have h_pdf_bound : gaussianPDF01 ξ ≥ 1/8 := gaussianPDF01_ge_eighth_of_mem_Icc ξ hξ_in_range

    calc 1/2 - stdNormalCDF y = gaussianPDF01 ξ * |y| := h_gap
      _ ≥ (1/8) * |y| := by nlinarith [abs_nonneg y]
      _ = |y| / 8 := by ring

/-- The gap `1/2 - Φ(y)` is positive for `y < 0`. -/
lemma stdNormalCDF_gap_pos (y : ℝ) (hy : y < 0) : 1/2 - stdNormalCDF y > 0 := by
  have h := stdNormalCDF_strictMono hy
  rw [stdNormalCDF_zero] at h
  linarith

/-- Equivalent form of `stdNormalCDF_gap_ge_abs_div_eight`: `Φ(y) ≤ 1/2 - |y|/8` for
`y ∈ [-1, 0]`. -/
lemma stdNormalCDF_le_half_sub_abs_div_eight (y : ℝ) (hy_neg : y ≤ 0) (hy_bound : -1 ≤ y) :
    stdNormalCDF y ≤ 1/2 - |y| / 8 := by
  linarith [stdNormalCDF_gap_ge_abs_div_eight y hy_neg hy_bound]

/-- For `y ∈ [0, 1]`, `Φ(-y) ≤ 1/2 - y/8`. -/
lemma stdNormalCDF_neg_le_with_eighth (y : ℝ) (hy_nonneg : 0 ≤ y) (hy_le_one : y ≤ 1) :
    stdNormalCDF (-y) ≤ 1/2 - (1/8) * y := by
  have h := stdNormalCDF_gap_ge_abs_div_eight (-y) (by linarith) (by linarith)
  rw [abs_of_nonpos (by linarith : -y ≤ 0), neg_neg] at h
  linarith

/-- Every `y ∈ [0, 1]` satisfies `Φ(-y) ≤ 1/2 - (1/8) y`; this is
`stdNormalCDF_neg_le_with_eighth` stated as a universally quantified proposition. -/
lemma cdf_constant_eighth_valid :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → stdNormalCDF (-y) ≤ 1/2 - (1/8) * y :=
  fun y hy hy1 => stdNormalCDF_neg_le_with_eighth y hy hy1

/-- For `y ≥ 1`, `1/2 - Φ(-y) ≥ 1/8`.

Since `Φ(-y) ≤ Φ(-1) ≤ 1/2 - 1/8 = 3/8`. -/
lemma stdNormalCDF_gap_ge_eighth_of_ge_one (y : ℝ) (hy : 1 ≤ y) :
    1/2 - stdNormalCDF (-y) ≥ 1/8 := by
  have h1 : stdNormalCDF (-y) ≤ stdNormalCDF (-1) := by
    apply stdNormalCDF_strictMono.monotone
    linarith
  have h2 : 1/2 - stdNormalCDF (-1) ≥ 1/8 := by
    have := stdNormalCDF_gap_ge_abs_div_eight (-1) (by norm_num) (by norm_num)
    simp only [abs_neg, abs_one] at this
    linarith
  linarith

/-- For every `y ≥ 0`, `1/2 - Φ(-y) ≥ min(y, 1)/8`.

This combines the linear bound for `y ≤ 1` with the constant bound for `y ≥ 1`. -/
lemma stdNormalCDF_gap_ge_min_div_eight (y : ℝ) (hy : 0 ≤ y) :
    1/2 - stdNormalCDF (-y) ≥ min y 1 / 8 := by
  by_cases h : y ≤ 1
  · -- y ∈ [0, 1]: use linear bound
    simp only [min_eq_left h]
    have := stdNormalCDF_gap_ge_abs_div_eight (-y) (by linarith) (by linarith)
    rw [abs_of_nonpos (by linarith : -y ≤ 0), neg_neg] at this
    linarith
  · -- y > 1: use constant bound
    push Not at h
    simp only [min_eq_right (le_of_lt h)]
    exact stdNormalCDF_gap_ge_eighth_of_ge_one y (le_of_lt h)

/-- For `y ≥ 0`, `1/2 - Φ(-y) ≥ (1/8) min(y, 1)`; the form of
`stdNormalCDF_gap_ge_min_div_eight` used in `Gaussian.Halfspace.MassTransportBound`. -/
lemma stdNormalCDF_gap_ge_eighth_min (y : ℝ) (hy : 0 ≤ y) :
    1/2 - stdNormalCDF (-y) ≥ (1/8) * min y 1 := by
  have := stdNormalCDF_gap_ge_min_div_eight y hy
  linarith

end Gaussian
