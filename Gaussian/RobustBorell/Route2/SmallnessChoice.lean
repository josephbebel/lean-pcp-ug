import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Choosing `η := δ` so that the epigraph error is `< ε0`

The epigraph argument gives the one-function robust Borell bound under the hypothesis

`η + C * ((δ + η) / sqrt(1-ρ))^(1/4) < ε0`,

where `ε0` is the interior margin (`ε0 ≤ f ≤ 1-ε0`) and `C` is the constant given by the robust
set inequality applied to the epigraph.

This file shows that with `η := δ` the hypothesis follows from

1. `δ ≤ ε0/4`, and
2. `(2δ / sqrt(1-ρ))^(1/4) ≤ ε0 / (4C)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real

noncomputable section

namespace OneFunc

/-- If `C > 0`, `δ ≤ ε0/4` and `(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)`, then
`δ + C·(2δ/√(1-ρ))^(1/4) ≤ ε0/2`. -/
lemma route2_error_bound_le_of_eta_eq_delta
    {ρ δ ε0 C : ℝ}
    (hC : 0 < C)
    (hδ_le : δ ≤ ε0 / 4)
    (hpow : (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C)) :
    δ + C * (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / 2 := by
  have hC0 : 0 ≤ C := le_of_lt hC
  have hterm :
      C * (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ C * (ε0 / (4 * C)) := by
    exact mul_le_mul_of_nonneg_left hpow hC0
  have hC_cancel : C * (ε0 / (4 * C)) = ε0 / 4 := by
    have hCne : C ≠ 0 := ne_of_gt hC
    field_simp [hCne]
  have hterm' : C * (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / 4 := by
    simpa [hC_cancel] using hterm
  linarith

/--
If `ε0, C > 0`, `δ ≤ ε0/4` and `(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)`, then the epigraph error with
`η := δ` satisfies `δ + C·((δ+δ)/√(1-ρ))^(1/4) < ε0`.
-/
theorem route2_error_lt_eps0_of_eta_eq_delta
    {ρ δ ε0 C : ℝ}
    (hε0 : 0 < ε0)
    (hC : 0 < C)
    (hδ_le : δ ≤ ε0 / 4)
    (hpow : (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C)) :
    δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) < ε0 := by
  have hle :
      δ + C * (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / 2 :=
    route2_error_bound_le_of_eta_eq_delta (ρ := ρ) (δ := δ) (ε0 := ε0) (C := C) hC hδ_le hpow
  have hhalf : (ε0 / 2 : ℝ) < ε0 := by linarith [hε0]
  have : δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / 2 := by
    simpa [two_mul, add_comm, add_left_comm, add_assoc] using hle
  exact lt_of_le_of_lt this hhalf

end OneFunc

end

end Gaussian.RobustBorell
