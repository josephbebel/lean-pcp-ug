import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Nonnegativity of growth constants

A constant `C` in a pointwise growth bound `|f z| ≤ C * (...)` with a positive right-hand factor
is nonnegative; these lemmas record this for the bounds used in the Gaussian toolkit.
-/

namespace Gaussian
/-- Given a polynomial growth bound `|f z| + |g z| ≤ C * (1 + |z|²) * exp(z²/4)`,
    the constant `C` must be nonnegative (evaluate at z = 0). -/
lemma C_nonneg_of_polynomial_growth_bound (f g : ℝ → ℝ) {C : ℝ}
    (hC : ∀ z : ℝ, |f z| + |g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    0 ≤ C := by
  have h0 := hC 0
  simp at h0
  linarith [abs_nonneg (f 0), abs_nonneg (g 0)]

/-- Single-function form: a bound `|f z| ≤ C * (1 + |z|²) * exp(z²/4)` for all `z` forces
`0 ≤ C`. -/
lemma C_nonneg_of_single_growth_bound (f : ℝ → ℝ) {C : ℝ}
    (hC : ∀ z : ℝ, |f z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    0 ≤ C := by
  have h0 := hC 0
  simp at h0
  linarith [abs_nonneg (f 0)]

/-- A bound `‖f z‖ ≤ C * (1 + ‖z‖²)` for all `z : Fin n → ℝ` forces `0 ≤ C` (evaluate at
`z = 0`). -/
lemma C_nonneg_of_norm_polynomial_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → ℝ) → E) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖^2)) :
    0 ≤ C := by
  have h0 := hC 0
  have h0' : ‖f 0‖ ≤ C := by
    have hnorm0 : ‖(0 : Fin n → ℝ)‖ = 0 := by
      simp
    calc
      ‖f 0‖ ≤ C * (1 + ‖(0 : Fin n → ℝ)‖ ^ 2) := h0
      _ = C := by simp [hnorm0]
  by_contra hCneg
  have hneg : C < 0 := lt_of_not_ge hCneg
  have : ‖f 0‖ < 0 := lt_of_le_of_lt h0' hneg
  exact (not_lt_of_ge (norm_nonneg (f 0))) this
end Gaussian
