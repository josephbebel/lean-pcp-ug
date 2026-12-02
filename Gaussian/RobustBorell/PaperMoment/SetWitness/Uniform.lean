import Gaussian.RobustBorell.PaperMoment.SetWitness.Defs
import Gaussian.RobustBorell.PaperMoment.SetWitness.Lower
import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities
import Gaussian.RobustBorell.PaperMoment.SetWitness.Bridge

/-!
# Closed forms at the base time `t₀ = -log ρ`

For `0 < ρ < 1`, at the Section 6 base time `t₀ = -log ρ` of Mossel–Neeman, *Robust optimality
of Gaussian noise stability*: `k_{t₀} = ρ / √(1 - ρ²)` and `β = 1 / (6 k_{t₀}²) = (1 - ρ²) / (6ρ²)`.
These closed forms are used to make the constant `C(ε)` of the final theorem uniform over a
compact window of `ρ` bounded away from `0` and `1`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

/-- For `0 < ρ < 1`, `k_t` at the base time `t₀ = -log ρ` equals `ρ / √(1 - ρ²)`. -/
lemma k_t_baseTime_eq_div_sqrt_one_sub_sq
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    k_t (section6_paperBaseTime ρ) = ρ / Real.sqrt (1 - ρ ^ 2) := by
  have ht : 0 < (-Real.log ρ) := by
    have hlog : Real.log ρ < 0 := by
      have : Real.log ρ < Real.log 1 := Real.log_lt_log hρ hρ1
      simpa using (this.trans_eq (by simp))
    exact neg_pos.2 hlog
  unfold k_t k_t'
  simp only [section6_paperBaseTime, not_le.mpr ht, ↓reduceIte]
  -- Rewrite `exp (2 * (-log ρ)) - 1` as `(1 - ρ^2) / ρ^2`.
  have hexp_neglog : Real.exp (-Real.log ρ) = 1 / ρ := by
    simp [Real.exp_neg, Real.exp_log hρ]
  have hexp2 :
      Real.exp (2 * (-Real.log ρ)) = (1 / ρ) * (1 / ρ) := by
    have htwo : (2 * (-Real.log ρ) : ℝ) = (-Real.log ρ) + (-Real.log ρ) := by ring
    simp [htwo, Real.exp_add, hexp_neglog]
  have hexp2_neg :
      Real.exp (-(2 * Real.log ρ)) = (1 / ρ) * (1 / ρ) := by
    have hrew : (-(2 * Real.log ρ) : ℝ) = 2 * (-Real.log ρ) := by ring
    rw [hrew]
    exact hexp2
  have hden :
      Real.exp (2 * (-Real.log ρ)) - 1 = (1 - ρ ^ 2) / ρ ^ 2 := by
    have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ
    have hcalc : (1 / ρ) * (1 / ρ) - 1 = (1 - ρ ^ 2) / ρ ^ 2 := by
      field_simp [hρ_ne]
    calc
      Real.exp (2 * (-Real.log ρ)) - 1
          = (1 / ρ) * (1 / ρ) - 1 := by rw [hexp2]
      _ = (1 - ρ ^ 2) / ρ ^ 2 := hcalc
  have hden_neg :
      Real.exp (-(2 * Real.log ρ)) - 1 = (1 - ρ ^ 2) / ρ ^ 2 := by
    have hrew : (-(2 * Real.log ρ) : ℝ) = 2 * (-Real.log ρ) := by ring
    rw [hrew]
    exact hden
  -- Simplify `1 / sqrt ((1 - ρ^2) / ρ^2)` to `ρ / sqrt (1 - ρ^2)`.
  have hρ0 : 0 ≤ ρ := hρ.le
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1mρ2_nonneg : 0 ≤ 1 - ρ ^ 2 := h1mρ2_pos.le
  have hρ2_pos : 0 < ρ ^ 2 := by
    have : (0 : ℝ) < ρ := hρ
    exact pow_pos this 2
  have hsqrt_div :
      Real.sqrt ((1 - ρ ^ 2) / ρ ^ 2) = Real.sqrt (1 - ρ ^ 2) / |ρ| := by
    -- `sqrt (a / b) = sqrt a / sqrt b` and `sqrt (ρ^2) = |ρ|`.
    calc
      Real.sqrt ((1 - ρ ^ 2) / ρ ^ 2)
          = Real.sqrt (1 - ρ ^ 2) / Real.sqrt (ρ ^ 2) := by
              simpa [div_eq_mul_inv] using (Real.sqrt_div h1mρ2_nonneg (ρ ^ 2))
      _ = Real.sqrt (1 - ρ ^ 2) / |ρ| := by simp [Real.sqrt_sq_eq_abs]
  have habs : |ρ| = ρ := abs_of_nonneg hρ0
  calc
    1 / Real.sqrt (Real.exp (2 * (-Real.log ρ)) - 1)
        = 1 / Real.sqrt ((1 - ρ ^ 2) / ρ ^ 2) := by rw [hden]
    _ = 1 / (Real.sqrt (1 - ρ ^ 2) / |ρ|) := by simp [hsqrt_div]
    _ = |ρ| / Real.sqrt (1 - ρ ^ 2) := by
          have hsq_ne : (Real.sqrt (1 - ρ ^ 2) : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.2 h1mρ2_pos)
          field_simp [hsq_ne]
    _ = ρ / Real.sqrt (1 - ρ ^ 2) := by simp [habs]

/-- For `0 < ρ < 1`, `β = 1 / (6 k_{t₀}²) = (1 - ρ²) / (6ρ²)`. -/
lemma section6_paperBeta_baseTime_eq
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    section6_paperBeta ρ = (1 - ρ ^ 2) / (6 * ρ ^ 2) := by
  unfold section6_paperBeta
  have hk :
      k_t (section6_paperBaseTime ρ) = ρ / Real.sqrt (1 - ρ ^ 2) :=
    k_t_baseTime_eq_div_sqrt_one_sub_sq (hρ := hρ) (hρ1 := hρ1)
  -- Simplify `1 / (6 * (ρ / sqrt(1-ρ^2))^2)`.
  have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsq_ne : (Real.sqrt (1 - ρ ^ 2) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1mρ2_pos)
  -- `k^2 = ρ^2 / (1-ρ^2)` then invert.
  calc
    1 / (6 * (k_t (section6_paperBaseTime ρ)) ^ 2)
        = 1 / (6 * (ρ / Real.sqrt (1 - ρ ^ 2)) ^ 2) := by simp [hk]
    _ = (1 - ρ ^ 2) / (6 * ρ ^ 2) := by
          field_simp [hρ_ne, hsq_ne]
          have : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = (1 - ρ ^ 2) := by
            simpa using (sq_sqrt (show 0 ≤ 1 - ρ ^ 2 by nlinarith))
          simp [this]

end BorellTexUniform

end

end Gaussian.RobustBorell
