import Gaussian.CDF.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Strict monotonicity of the standard normal CDF

`stdNormalCDF` is strictly monotone, hence injective, and takes values in the open interval
`(0, 1)`.
-/

namespace Gaussian
open _root_.MeasureTheory ProbabilityTheory
/-- The standard normal CDF is strictly monotone.

Proof: For x < y, the interval (x, y) is a nonempty open set.
Since volume ≪ gaussianReal 0 1 (from gaussianReal_absolutelyContinuous'), nonempty open
sets have positive Gaussian measure. Therefore Φ(y) - Φ(x) > 0. -/
lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro x y hxy
  unfold stdNormalCDF
  have : IsProbabilityMeasure (gaussianReal 0 1) :=
    instIsProbabilityMeasureGaussianReal 0 1
  -- Express the CDF values as measures of `Iic x` and `Iic y`
  rw [cdf_eq_real, cdf_eq_real]
  -- Since volume ≪ gaussianReal and volume(Ioo x y) > 0, gaussianReal(Ioo x y) > 0
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have h_ac : volume ≪ gaussianReal 0 1 :=
    gaussianReal_absolutelyContinuous' 0 hv
  -- (x, y) has positive Lebesgue measure
  have h_vol_pos : 0 < volume (Set.Ioo x y) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  -- So it has positive Gaussian measure
  have h_gauss_pos : 0 < gaussianReal 0 1 (Set.Ioo x y) := by
    by_contra h_neg
    push Not at h_neg
    have h_zero : gaussianReal 0 1 (Set.Ioo x y) = 0 :=
      le_antisymm h_neg zero_le
    have := h_ac h_zero
    exact h_vol_pos.ne' this
  -- Ioo x y ⊆ Iic y \ Iic x
  have hIoo_sub : Set.Ioo x y ⊆ Set.Iic y \ Set.Iic x := by
    intro z hz
    exact ⟨hz.2.le, not_le.mpr hz.1⟩
  -- So gaussianReal(Iic y \ Iic x) > 0
  have h_diff_pos : 0 < gaussianReal 0 1 (Set.Iic y \ Set.Iic x) :=
    h_gauss_pos.trans_le (measure_mono hIoo_sub)
  -- μ.real(Iic y) - μ.real(Iic x) = μ.real(Iic y \ Iic x) > 0
  have h_Iic_x_finite : gaussianReal 0 1 (Set.Iic x) ≠ ⊤ :=
    measure_ne_top _ _
  have h_Iic_y_finite : gaussianReal 0 1 (Set.Iic y) ≠ ⊤ :=
    measure_ne_top _ _
  have h_sub : (gaussianReal 0 1).real (Set.Iic y \ Set.Iic x) =
      (gaussianReal 0 1).real (Set.Iic y) -
      (gaussianReal 0 1).real (Set.Iic x) := by
    rw [measureReal_sdiff (Set.Iic_subset_Iic.mpr hxy.le) measurableSet_Iic h_Iic_y_finite]
  have h_diff_real_pos : 0 < (gaussianReal 0 1).real (Set.Iic y \ Set.Iic x) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos h_diff_pos.ne' (measure_ne_top _ _)
  linarith

/-- The standard normal CDF is strictly positive: `Φ(x) > Φ(x - 1) ≥ 0` by strict
monotonicity. -/
lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  have hlt : x - 1 < x := by linarith
  have h := stdNormalCDF_strictMono hlt
  exact lt_of_le_of_lt (stdNormalCDF_nonneg (x - 1)) h

/-- The standard normal CDF is strictly less than 1: `Φ(x) < Φ(x + 1) ≤ 1` by strict
monotonicity. -/
lemma stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  have hlt : x < x + 1 := by linarith
  have h := stdNormalCDF_strictMono hlt
  exact lt_of_lt_of_le h (stdNormalCDF_le_one (x + 1))

/-- The standard normal CDF is injective (from strict monotonicity). -/
lemma stdNormalCDF_injective : Function.Injective stdNormalCDF :=
  stdNormalCDF_strictMono.injective
end Gaussian
