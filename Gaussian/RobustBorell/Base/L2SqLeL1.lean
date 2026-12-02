import Gaussian.RobustBorell.NearOpt.Defs

/-!
# Gaussian `L²` distance squared is at most the `L¹` distance

For measurable real-valued functions with pointwise difference bounded by `1`,

`‖g - h‖²_{L²(γⁿ)} ≤ ‖g - h‖_{L¹(γⁿ)}`.

In particular, this applies to any `[0,1]`-valued functions. It is used in the per-level
arguments, where `g` and `h` are smoothed indicators.
-/

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- If `|g - h| ≤ 1` pointwise, then `‖g - h‖₂² ≤ ‖g - h‖₁` in Gaussian space. -/
lemma gaussianL2Distance'_sq_le_gaussianL1Distance'_of_abs_sub_le_one
    (g h : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (habs : ∀ x, |g x - h x| ≤ 1) :
    (gaussianL2Distance' n g h) ^ 2 ≤ gaussianL1Distance' n g h := by
  -- Unfold and cancel the outer `sqrt`.
  have h0 :
      0 ≤ ∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _x => sq_nonneg _)
  -- Pointwise bound: `d^2 ≤ |d|` for `|d| ≤ 1`.
  have hpoint : ∀ x, (g x - h x) ^ 2 ≤ |g x - h x| := by
    intro x
    have h0' : 0 ≤ |g x - h x| := abs_nonneg _
    have hle1 : |g x - h x| ≤ 1 := habs x
    -- `|d|^2 ≤ |d|` since `0 ≤ |d| ≤ 1`.
    have : |g x - h x| ^ 2 ≤ |g x - h x| := by
      have : |g x - h x| * |g x - h x| ≤ |g x - h x| * 1 :=
        mul_le_mul_of_nonneg_left hle1 h0'
      simpa [pow_two, mul_one] using this
    -- `d^2 = |d|^2`.
    simpa [sq_abs] using this
  -- Integrate the pointwise bound.
  have hint :
      (∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn) ≤ ∫ x : Fin n → ℝ, |g x - h x| ∂γn := by
    -- The RHS is integrable since it is bounded by `1` pointwise.
    have hRint : MeasureTheory.Integrable (fun x : Fin n → ℝ => |g x - h x|) γn := by
      refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
      · simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          (hg_meas.sub hh_meas).norm.aestronglyMeasurable
      · refine Filter.Eventually.of_forall ?_
        intro x
        simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using habs x
    -- Now apply `integral_mono` with integrability of both sides.
    have hLint : MeasureTheory.Integrable (fun x : Fin n → ℝ => (g x - h x) ^ 2) γn := by
      refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
      · exact (hg_meas.sub hh_meas).pow_const (2 : ℕ) |>.aestronglyMeasurable
      · refine Filter.Eventually.of_forall ?_
        intro x
        have : (g x - h x) ^ 2 ≤ 1 := by
          exact sq_le_one_of_abs_le_one_real (habs x)
        have hnonneg : 0 ≤ (g x - h x) ^ 2 := by positivity
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using this
    exact MeasureTheory.integral_mono hLint hRint hpoint
  -- `(sqrt I)^2 = I` for `I ≥ 0`.
  have hsq : (gaussianL2Distance' n g h) ^ 2 = ∫ x : Fin n → ℝ, (g x - h x) ^ 2 ∂γn := by
    simp [gaussianL2Distance', Real.sq_sqrt h0]
  -- Replace the squared `L²` distance by the defining integral.
  simpa [hsq, gaussianL1Distance'] using hint

/-- For measurable `[0,1]`-valued `g, h`, `‖g - h‖₂² ≤ ‖g - h‖₁` in Gaussian space. -/
lemma gaussianL2Distance'_sq_le_gaussianL1Distance'_of_range01
    (g h : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    (gaussianL2Distance' n g h) ^ 2 ≤ gaussianL1Distance' n g h := by
  refine gaussianL2Distance'_sq_le_gaussianL1Distance'_of_abs_sub_le_one (n := n) (g := g) (h := h)
    hg_meas hh_meas ?_
  intro x
  exact abs_sub_le_one_of_zero_le_le_one (hg01 x).1 (hg01 x).2 (hh01 x).1 (hh01 x).2

end

end Gaussian.RobustBorell
