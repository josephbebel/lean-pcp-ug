import Gaussian.RobustBorell.Route2.Entry.EtaDelta

/-!
# Absorbing the additive `δ` term

The epigraph argument with `η := δ` gives an `L¹` error of the form

`δ + C * ((2δ)/sqrt(1-ρ))^(1/4)`.

For `0 ≤ δ ≤ 1` and `0 ≤ ρ < 1`, the deficit scale

`T := (δ / sqrt(1-ρ))^(1/4)`

dominates `δ` itself (`delta_le_deficitScale_rpow_quarter`), so

`δ + C * ((2δ)/sqrt(1-ρ))^(1/4) ≤ (1 + C * 2^(1/4)) * T`

(`route2_error_eta_eq_delta_le_mul_deficitScale`). This removes the additive `δ` term from the
final bound, as in Mossel–Neeman's statement.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

/-- For `0 ≤ ρ < 1` and `0 ≤ δ ≤ 1`, `δ ≤ (δ / √(1-ρ))^(1/4)`. -/
lemma delta_le_deficitScale_rpow_quarter
    {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ≤ (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
  set D : ℝ := (1 - ρ).sqrt with hD
  have hDpos : 0 < D := by
    have : 0 < 1 - ρ := by linarith
    simpa [D, hD] using (Real.sqrt_pos.2 this)
  have hDle1 : D ≤ 1 := by
    have : 1 - ρ ≤ 1 := by linarith
    simpa [D, hD] using (Real.sqrt_le_one).2 this

  have hδ_le_div : δ ≤ δ / D := by
    have hmul : δ * D ≤ δ := by
      simpa [mul_one] using (mul_le_mul_of_nonneg_left hDle1 hδ0)
    simpa [div_eq_mul_inv, D] using (le_div_iff₀ hDpos).2 hmul

  have hpow_div : δ ^ (1 / 4 : ℝ) ≤ (δ / D) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hδ0 hδ_le_div (by norm_num)

  have hpow_ge : δ ^ (1 : ℝ) ≤ δ ^ (1 / 4 : ℝ) := by
    -- On `[0,1]`, `x^y` decreases with `y`, so `x^1 ≤ x^(1/4)`.
    have : (1 / 4 : ℝ) ≤ (1 : ℝ) := by norm_num
    simpa [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' (x := δ) (y := (1 : ℝ)) (z := (1 / 4 : ℝ))
        hδ0 hδ1 (by norm_num) this)

  have hδ_le_pow : δ ≤ δ ^ (1 / 4 : ℝ) := by
    simpa [Real.rpow_one] using hpow_ge

  -- `δ ≤ δ^(1/4) ≤ (δ/D)^(1/4)`.
  have : δ ≤ (δ / D) ^ (1 / 4 : ℝ) := le_trans hδ_le_pow (le_trans hpow_div (le_rfl))
  simpa [D, hD] using this

/-- For `0 ≤ ρ < 1` and `0 ≤ δ ≤ 1`,
`δ + C·((δ+δ)/√(1-ρ))^(1/4) ≤ (1 + C·2^(1/4)) · (δ/√(1-ρ))^(1/4)`. -/
lemma route2_error_eta_eq_delta_le_mul_deficitScale
    {ρ δ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    :
    δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤
      (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
  have hδ_le_T :
      δ ≤ (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) :=
    delta_le_deficitScale_rpow_quarter (ρ := ρ) (δ := δ) hρ0 hρ1 hδ0 hδ1

  have hδ_div0 : 0 ≤ δ / (1 - ρ).sqrt := by
    have hDpos : 0 < (1 - ρ).sqrt := by
      have : 0 < 1 - ρ := by linarith
      exact Real.sqrt_pos.2 this
    exact div_nonneg hδ0 (le_of_lt hDpos)

  have htwo : 0 ≤ (2 : ℝ) := by norm_num

  have hsplit :
      ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    -- `(2 * (δ/D))^(1/4) = 2^(1/4) * (δ/D)^(1/4)`.
    have : (δ + δ) / (1 - ρ).sqrt = (2 : ℝ) * (δ / (1 - ρ).sqrt) := by
      ring
    simpa [this, mul_assoc, mul_left_comm, mul_comm] using
      (Real.mul_rpow (x := (2 : ℝ)) (y := (δ / (1 - ρ).sqrt)) (z := (1 / 4 : ℝ)) htwo hδ_div0)

  have hrewrite :
      C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) =
        (C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    rw [hsplit]
    simp [mul_assoc]

  have hmain :
      δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤
        (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) +
          (C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    exact add_le_add hδ_le_T (le_of_eq hrewrite)

  have : (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) +
        (C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) =
      (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    ring
  exact hmain.trans_eq this

end OneFunc

end

end Gaussian.RobustBorell
