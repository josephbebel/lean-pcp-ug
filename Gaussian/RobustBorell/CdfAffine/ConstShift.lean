import Gaussian.RobustBorell.CdfAffine.Lipschitz
import Gaussian.Measure.Basic

/-!
# Constant shifts inside `stdNormalCDF` in Gaussian `L²`

If two functions `Φ(u + c₁)` and `Φ(u + c₂)` differ only by a constant shift of the argument,
their Gaussian `L²` distance is at most `|c₁ - c₂| / √(2π)`, the global Lipschitz constant of
`Φ` times the shift. This gives control linear in a halfspace threshold shift, rather than
the square-root bound that comes from the measure of the symmetric difference of indicators.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- `‖Φ(u + c₁) - Φ(u + c₂)‖_{L²(γ)} ≤ |c₁ - c₂| / √(2π)` for measurable `u`. -/
lemma gaussianL2Distance'_stdNormalCDF_add_const_le
    (u : (Fin n → ℝ) → ℝ) (hu_meas : Measurable u) (c₁ c₂ : ℝ) :
    gaussianL2Distance' n
        (fun x => stdNormalCDF (u x + c₁))
        (fun x => stdNormalCDF (u x + c₂)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |c₁ - c₂| := by
  classical
  have hu1_meas : Measurable fun x => u x + c₁ := hu_meas.add measurable_const
  have hu2_meas : Measurable fun x => u x + c₂ := hu_meas.add measurable_const
  have hInt :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => ((u x + c₁) - (u x + c₂)) ^ 2) (gaussianPi n) := by
    -- The integrand is the constant `(c₁ - c₂)^2`.
    have :
        (fun x : Fin n → ℝ => ((u x + c₁) - (u x + c₂)) ^ 2) =
          fun _x : Fin n → ℝ => (c₁ - c₂) ^ 2 := by
      funext x
      ring
    simp [gaussianPi]
  have hLip :=
    gaussianL2Distance'_stdNormalCDF_comp_le (n := n)
      (u := fun x => u x + c₁) (v := fun x => u x + c₂)
      (hu_meas := hu1_meas) (hv_meas := hu2_meas) hInt
  -- Compute the `L²` distance between `u + c₁` and `u + c₂`.
  have hconst :
      gaussianL2Distance' n (fun x => u x + c₁) (fun x => u x + c₂) = |c₁ - c₂| := by
    unfold gaussianL2Distance'
    -- The integrand is constant.
    have hint :
        (∫ x, ((u x + c₁) - (u x + c₂)) ^ 2 ∂(gaussianPi n)) = (c₁ - c₂) ^ 2 := by
      have :
          (fun x : Fin n → ℝ => ((u x + c₁) - (u x + c₂)) ^ 2) =
            fun _x : Fin n → ℝ => (c₁ - c₂) ^ 2 := by
        funext x
        ring
      simp [gaussianPi]
    simp [Real.sqrt_sq_eq_abs]
  simpa [hconst] using hLip

end

end Gaussian.RobustBorell
