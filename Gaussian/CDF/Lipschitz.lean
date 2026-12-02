import Mathlib.Analysis.Calculus.MeanValue
import Gaussian.Borell.BivariateIBP.DensityIdentity
import Gaussian.Bivariate.LogConcavity

namespace Gaussian

open scoped BigOperators
open Real

/-!
# Lipschitz bounds for `stdNormalCDF`

This file provides two small analytic lemmas used in the robust Borell argument:

* `stdNormalPDF_le_inv_sqrt_two_pi`: the standard normal density is at most `1/√(2π)`.
* `lipschitzWith_stdNormalCDF`: hence `Φ` is `1/√(2π)`-Lipschitz.

These are used to transfer `L²` (or `L¹`) closeness through `stdNormalCDF`, e.g. from
`v_t = stdNormalQuantile ∘ P_t f` back to `P_t f = stdNormalCDF ∘ v_t`.
-/

/-- The standard normal density is at most `1/√(2π)`. -/
lemma stdNormalPDF_le_inv_sqrt_two_pi (x : ℝ) :
    stdNormalPDF x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold stdNormalPDF
  have h_exp : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  -- `(√(2π))⁻¹ * exp(…) ≤ (√(2π))⁻¹ * 1`
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by
          exact mul_le_mul_of_nonneg_left h_exp h0
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := by simp

/-- `‖Φ'(x)‖₊ ≤ 1/√(2π)` for every `x`. -/
lemma nnnorm_deriv_stdNormalCDF_le_inv_sqrt_two_pi (x : ℝ) :
    ‖deriv stdNormalCDF x‖₊ ≤ ⟨(Real.sqrt (2 * Real.pi))⁻¹, (by positivity : (0 : ℝ) ≤ _)⟩ := by
  -- `deriv stdNormalCDF x = gaussianPDF01 x = stdNormalPDF x`
  have hderiv : deriv stdNormalCDF x = stdNormalPDF x := by
    simpa [gaussianPDF01_eq_stdNormalPDF] using (stdNormalCDF_hasDerivAt x).deriv
  -- Everything is nonnegative, so `‖·‖₊` is just coercion.
  have h0 : 0 ≤ deriv stdNormalCDF x := by
    rw [hderiv]
    exact stdNormalPDF_nonneg x
  have hle : deriv stdNormalCDF x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [hderiv]
    exact stdNormalPDF_le_inv_sqrt_two_pi x
  -- Convert to `ℝ≥0` inequality.
  change ((‖deriv stdNormalCDF x‖₊ : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹)
  simpa [Real.nnnorm_of_nonneg h0] using hle

/-- The standard normal CDF `Φ` is Lipschitz with constant `1/√(2π)`, by the mean value theorem
and `Φ' = φ ≤ 1/√(2π)`. -/
theorem lipschitzWith_stdNormalCDF :
    LipschitzWith ⟨(Real.sqrt (2 * Real.pi))⁻¹, (by positivity : (0 : ℝ) ≤ _)⟩ stdNormalCDF := by
  -- Mean value theorem: global bound on `‖deriv‖` gives global Lipschitz.
  refine lipschitzWith_of_nnnorm_deriv_le (C := ⟨(Real.sqrt (2 * Real.pi))⁻¹, (by positivity : (0 : ℝ) ≤ _)⟩)
    ?_ ?_
  · intro x
    exact (stdNormalCDF_hasDerivAt x).differentiableAt
  · intro x
    exact nnnorm_deriv_stdNormalCDF_le_inv_sqrt_two_pi x

end Gaussian
