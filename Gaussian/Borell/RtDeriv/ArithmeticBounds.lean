import Gaussian.OU.Parameters
import Gaussian.Borell.BivariateIBP.Identity
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Elementary power inequalities

Monotonicity of `x ↦ x^a` in the exponent and small polynomial inequalities used in the
estimates for `dR_t/dt`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

lemma sq_mul_two_le_pow_four_add_one (x : ℝ) : 2 * x^2 ≤ x^4 + 1 := by
  have h := sq_nonneg (x^2 - 1)
  calc 2 * x^2 = x^4 + 1 - (x^2 - 1)^2 := by ring
    _ ≤ x^4 + 1 := by linarith

/-- For `x ≥ 1`, `x^a ≤ x^b` when `a ≤ b` (real exponents). -/
lemma rpow_mono_of_one_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x^a ≤ x^b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

/-- For `0 < x ≤ 1`, `x^b ≤ x^a` when `a ≤ b` (real exponents). -/
lemma rpow_anti_of_le_one {x a b : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ 1) (hab : a ≤ b) :
    x^b ≤ x^a :=
  Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le hab

/-- `1 ≤ (x + 1)^n` for `x ≥ 0`. -/
lemma one_le_pow_add_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 ≤ (x + 1)^n := by
  have h1 : 1 ≤ x + 1 := by linarith
  induction n with
  | zero => simp
  | succ k ih =>
    calc 1 ≤ (x + 1)^k := ih
      _ ≤ (x + 1)^k * (x + 1) := by nlinarith
      _ = (x + 1)^(k + 1) := by ring

end Gaussian
