import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real

variable {n r : ℕ}

open Classical

/-!
# The reverse-Hölder constant

The constant `c = 1/(32π)` of Proposition 6.1 (the reverse-Hölder step) of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*, used in `derivative_lower_bound_1_func`, and the
identity `c · 2π = 1/16` relating it to the coefficient `ρ/(2π√(1-ρ²))` of `deriv_R_t_formula`.
-/

/-- The universal constant `c = 1/(32π)` of Proposition 6.1 of Mossel–Neeman.

The derivative formula `deriv_R_t_formula` carries the coefficient `ρ/(2π√(1-ρ²))`, while the
derivative lower bound is stated with `ρ/√(1-ρ²)`; the factor `1/(2π)` is absorbed into `c`,
so that `c · 2π = 1/16`. -/
noncomputable def reverseHolderConst : ℝ := 1 / (32 * Real.pi)

/-- Shorthand for the reverse-Hölder constant in theorem statements. -/
noncomputable abbrev c : ℝ := reverseHolderConst

/-- `c · 2π = 1/16`, the form of `c` that multiplies the derivative formula's coefficient
`ρ/(2π√(1-ρ²))`. -/
lemma reverseHolderConst_two_pi : c * (2 * Real.pi) = 1 / 16 := by
  unfold c reverseHolderConst
  field_simp
  ring

/-- `c · 2π` is positive. -/
lemma reverseHolderConst_formula_pos : 0 < c * (2 * Real.pi) := by
  rw [reverseHolderConst_two_pi]
  norm_num

/-- The reverse-Hölder constant c is positive. -/
lemma reverseHolderConst_pos : 0 < c := by
  unfold c reverseHolderConst
  apply div_pos one_pos
  apply mul_pos
  · norm_num
  · exact Real.pi_pos



end Gaussian.RobustBorell
