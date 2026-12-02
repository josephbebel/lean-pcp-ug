import Mathlib

/-!
# Constant bounds for the robust Borell theorem

Two elementary inequalities used to put the error terms of the one-function robust Borell theorem
of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, into the form
`C * (δ / √(1-ρ))^(1/4)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/--
For `0 ≤ η ≤ 1`, `max η (D * √η) ≤ max 1 D * √η`.

This turns the `max η (D * √η)` term coming from time reversal into a multiple of `√η`. The
hypothesis `η ≤ 1` holds in the application: the per-level `L²` distance is at most `1` and the
levels are integrated over an interval of length `1`.
-/
lemma max_eta_Dsqrt_le_mul_sqrt
    (D η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    max η (D * Real.sqrt η) ≤ max (1 : ℝ) D * Real.sqrt η := by
  have hη_le_sqrt : η ≤ Real.sqrt η := by
    -- `η ≤ √η` is equivalent to `η^2 ≤ η`, and `η^2 ≤ η` holds for `0 ≤ η ≤ 1`.
    have hsq : η ^ 2 ≤ η := by
      have : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0
      simpa [pow_two, mul_one] using this
    exact (Real.le_sqrt hη0 hη0).2 hsq

  have hmax_le : max η (D * Real.sqrt η) ≤ max (Real.sqrt η) (D * Real.sqrt η) := by
    exact max_le_max hη_le_sqrt le_rfl

  -- Bound `max (√η) (D √η)` by `(max 1 D) * √η`.
  have hsqrt0 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_sqrt_le : Real.sqrt η ≤ max (1 : ℝ) D * Real.sqrt η := by
    have hcoef : (1 : ℝ) ≤ max (1 : ℝ) D := le_max_left _ _
    simpa [one_mul] using (mul_le_mul_of_nonneg_right hcoef hsqrt0)
  have h_Dsqrt_le : D * Real.sqrt η ≤ max (1 : ℝ) D * Real.sqrt η := by
    have hcoef : D ≤ max (1 : ℝ) D := le_max_right _ _
    exact mul_le_mul_of_nonneg_right hcoef hsqrt0
  have hmax_factor :
      max (Real.sqrt η) (D * Real.sqrt η) ≤ max (1 : ℝ) D * Real.sqrt η :=
    max_le h_sqrt_le h_Dsqrt_le

  calc
    max η (D * Real.sqrt η) ≤ max (Real.sqrt η) (D * Real.sqrt η) := hmax_le
    _ ≤ max (1 : ℝ) D * Real.sqrt η := hmax_factor

/--
Absorb a `√η`-type error term into the deficit exponent `1/4`.

For `0 < ρ < 1`, `δ > 0` and `K > 0`, if `η ≤ K * (δ / √(1-ρ))^(1/2)`, then
`√η ≤ √K * (δ / √(1-ρ))^(1/4)`.
-/
lemma sqrt_eta_le_of_deficit
    (ρ δ η K : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 < δ)
    (hK : 0 < K)
    (hη_le : η ≤ K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) :
    Real.sqrt η ≤ Real.sqrt K * (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
  have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1mρ_sqrt_pos : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ_pos
  have hx_pos : 0 < δ / (1 - ρ).sqrt := div_pos hδ h1mρ_sqrt_pos
  have hx0 : 0 ≤ δ / (1 - ρ).sqrt := le_of_lt hx_pos

  have hsqrt_le : Real.sqrt η ≤ Real.sqrt (K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) :=
    Real.sqrt_le_sqrt hη_le

  have h_mul :
      Real.sqrt (K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) =
        Real.sqrt K * Real.sqrt ((δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) := by
    simpa [mul_assoc] using (Real.sqrt_mul (le_of_lt hK) ((δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)))

  have h_sqrt_rpow :
      Real.sqrt ((δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) =
        (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
    -- `sqrt z = z^(1/2)` and `(x^(1/2))^(1/2) = x^(1/4)` for `x ≥ 0`.
    calc
      Real.sqrt ((δ / (1 - ρ).sqrt) ^ (1/2 : ℝ))
          = ((δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) ^ (1/2 : ℝ) := by
              simp [Real.sqrt_eq_rpow]
      _ = (δ / (1 - ρ).sqrt) ^ ((1/2 : ℝ) * (1/2 : ℝ)) := by
            simpa using (Real.rpow_mul hx0 (1/2 : ℝ) (1/2 : ℝ)).symm
      _ = (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by norm_num

  calc
    Real.sqrt η
        ≤ Real.sqrt (K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) := hsqrt_le
    _ = Real.sqrt K * Real.sqrt ((δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) := h_mul
    _ = Real.sqrt K * (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by rw [h_sqrt_rpow]

end

end Gaussian.RobustBorell
