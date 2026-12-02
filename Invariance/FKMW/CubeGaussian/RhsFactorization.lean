import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Gaussian.Isoperimetry.PathB
open Finset

/-!
# Third absolute moments of the swapped coordinate

At coordinate `k`, the right-hand side of the Lindeberg swap bound in the cube-to-Gaussian step of
Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*) has the shape
`E[|B|³ · (|X_k|³ + |Y_k|³)]`, where `B` depends only on the coordinates `≠ k`; it factorizes
over the product measure (`integral_abs_polySplitB_pow_three_mul_abs_coord_pow_three_eq_mul`).
This file bounds the one-dimensional factors:

* `gaussian_third_abs_moment_le_three`: `E|Z|³ ≤ 3` for a standard Gaussian `Z`;
* `integral_abs_pow_three_stdBool_eq_closed_form`: for `0 < p < 1`,
  `E|stdBool p|³ = ((1-p)² + p²)/√(p(1-p))`;
* `integral_abs_pow_three_stdBool_le_inv_sqrt`: hence `E|stdBool p|³ ≤ 1/√(p(1-p))`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {p : ℝ}

/-- The standard Gaussian satisfies `E|Z|³ ≤ 3`. -/
lemma gaussian_third_abs_moment_le_three :
    (∫ z : ℝ, |z| ^ (3 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) ≤ 3 := by
  -- This bound is proved in the Gaussian library (via a fourth-moment bound).
  simpa using Gaussian.gaussian_third_abs_moment_le

lemma integral_abs_pow_three_stdBool (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0)) =
      p0 * |(1 - p0) / Real.sqrt (p0 * (1 - p0))| ^ (3 : ℕ) +
        (1 - p0) * |(-p0) / Real.sqrt (p0 * (1 - p0))| ^ (3 : ℕ) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  -- Use the explicit `Bool` integral formula.
  have hI : Integrable (fun b : Bool => |stdBool p0 b| ^ (3 : ℕ)) (CubeMeasure.bernoulliBool p0) := by
    classical
    -- On a finite type, every function is integrable under a finite measure.
    simp only [Integrable.of_finite]
  rw [MeasureTheory.integral_fintype (μ := CubeMeasure.bernoulliBool p0)
    (f := fun b : Bool => |stdBool p0 b| ^ (3 : ℕ)) hI]
  have htrue : (CubeMeasure.bernoulliBool p0).real ({true} : Set Bool) = p0 := by
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_true, hp0.le]
  have hfalse : (CubeMeasure.bernoulliBool p0).real ({false} : Set Bool) = 1 - p0 := by
    have : 0 ≤ (1 - p0) := sub_nonneg.mpr hp1.le
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_false, this]
  -- Expand the `Bool` sum and simplify.
  simp [htrue, hfalse, stdBool, abs_div]

/-- For `0 < p0 < 1`, the standardized Bernoulli variable has
`E|stdBool p0|³ = ((1-p0)² + p0²)/√(p0(1-p0))`. -/
lemma integral_abs_pow_three_stdBool_eq_closed_form (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
      = ((1 - p0) ^ (2 : ℕ) + p0 ^ (2 : ℕ)) / Real.sqrt (p0 * (1 - p0)) := by
  have hbase := integral_abs_pow_three_stdBool (p0 := p0) hp0 hp1
  have hσpos : 0 < Real.sqrt (p0 * (1 - p0)) := by
    apply Real.sqrt_pos.2
    exact mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p0 * (1 - p0)) ≠ 0 := ne_of_gt hσpos
  have hp0_nonneg : 0 ≤ p0 := hp0.le
  have hp1_nonneg : 0 ≤ (1 - p0) := sub_nonneg.mpr hp1.le
  calc
    (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
        = p0 * (((1 - p0) / Real.sqrt (p0 * (1 - p0))) ^ (3 : ℕ))
          + (1 - p0) * ((p0 / Real.sqrt (p0 * (1 - p0))) ^ (3 : ℕ)) := by
            have hmul : p0 * (1 - p0) = p0 - p0 ^ (2 : ℕ) := by ring
            rw [hbase]
            simp [abs_div, abs_of_nonneg hp1_nonneg, abs_of_nonneg hp0_nonneg,
              abs_of_nonneg (Real.sqrt_nonneg _), abs_neg, hmul]
    _ = ((1 - p0) ^ (2 : ℕ) + p0 ^ (2 : ℕ)) / Real.sqrt (p0 * (1 - p0)) := by
          field_simp [hσne]
          have hsq : (Real.sqrt (p0 * (1 - p0))) ^ (2 : ℕ) = p0 * (1 - p0) := by
            simpa [pow_two] using (Real.sq_sqrt (mul_nonneg hp0_nonneg hp1_nonneg))
          rw [hsq]

/-- For `0 < p0 < 1`, `E|stdBool p0|³ ≤ 1/√(p0(1-p0))`. -/
lemma integral_abs_pow_three_stdBool_le_inv_sqrt (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    (∫ b : Bool, |stdBool p0 b| ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0))
      ≤ 1 / Real.sqrt (p0 * (1 - p0)) := by
  have hclosed := integral_abs_pow_three_stdBool_eq_closed_form (p0 := p0) hp0 hp1
  have hσpos : 0 < Real.sqrt (p0 * (1 - p0)) := by
    apply Real.sqrt_pos.2
    exact mul_pos hp0 (sub_pos.mpr hp1)
  have hpoly : (1 - p0) ^ (2 : ℕ) + p0 ^ (2 : ℕ) ≤ 1 := by
    nlinarith [sq_nonneg (p0 - (1 / 2 : ℝ))]
  rw [hclosed]
  have := (div_le_div_of_nonneg_right hpoly hσpos.le)
  simpa using this

end CubeGaussian

end

end Invariance.FKMW
