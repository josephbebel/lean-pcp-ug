import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real

variable {n r : ℕ}

open Classical

/-!
# Elementary facts about the correlation coefficient

Positivity of `1 - ρ²`, `√(1 - ρ²)`, `ρ/√(1 - ρ²)` and `ρ/(2π√(1 - ρ²))` for `ρ ∈ (0,1)`, and the
identity moving the factor `1/(2π)` between the coefficient and the bound term.
-/

/-- For ρ ∈ (0, 1), we have 1 - ρ² > 0. -/
lemma one_sub_sq_pos_of_mem_Ioo (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) : 0 < 1 - ρ^2 := by
  have h1 : ρ^2 < 1 := by
    calc ρ^2 < 1^2 := sq_lt_sq' (by linarith) hρ.2
      _ = 1 := one_pow 2
  linarith

/-- For ρ ∈ (0, 1), we have √(1 - ρ²) > 0. -/
lemma sqrt_one_sub_sq_pos (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) : 0 < Real.sqrt (1 - ρ^2) :=
  Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_Ioo ρ hρ)

/-- For ρ ∈ (0, 1), the coefficient ρ / √(1 - ρ²) is positive. -/
lemma rho_div_sqrt_one_sub_sq_pos (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    0 < ρ / Real.sqrt (1 - ρ^2) :=
  div_pos hρ.1 (sqrt_one_sub_sq_pos ρ hρ)

/-- For ρ ∈ (0, 1), the coefficient ρ / (2π√(1 - ρ²)) is positive. -/
lemma deriv_coeff_pos (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    0 < ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2)) := by
  apply div_pos hρ.1
  apply mul_pos
  · linarith [Real.pi_pos]
  · exact sqrt_one_sub_sq_pos ρ hρ

/-- For ρ ∈ (0, 1), the coefficient ρ / (2π√(1 - ρ²)) is non-negative. -/
lemma deriv_coeff_nonneg (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    0 ≤ ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2)) :=
  le_of_lt (deriv_coeff_pos ρ hρ)

/-- `(ρ/(2π√B)) · X = (ρ/√B) · (X/(2π))`: the factor `1/(2π)` moves from the coefficient to the
bound term. -/
lemma two_pi_factor_absorption (ρ B X : ℝ) :
    (ρ / (2 * Real.pi * Real.sqrt B)) * X = (ρ / Real.sqrt B) * (X / (2 * Real.pi)) := by
  ring

/-- The scalar `e^t / √(2π)`. It does not depend on its function argument, and no Lipschitz bound
for `v_t = Φ⁻¹ ∘ P_t f` is proved about it. -/
noncomputable def lipschitz_v_t {n : ℕ} (t : ℝ) (_f : (Fin n → ℝ) → ℝ) : ℝ :=
  Real.exp t / Real.sqrt (2 * Real.pi)



end Gaussian.RobustBorell
