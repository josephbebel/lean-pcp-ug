import Gaussian.Integrability.Basic

/-!
# Absolute moments of the standard Gaussian

The bound `E|Z|^m ≤ 4 · m!` for `Z ~ N(0,1)`.
-/

namespace Gaussian
open ProbabilityTheory _root_.MeasureTheory

/-- Gaussian absolute moment bound: `E|Z|^m ≤ 4 · m!` for `Z ~ N(0,1)`.

From the Taylor series of `exp`, `|z|^m ≤ m! · e^{|z|}`, and `E[e^{|Z|}] ≤ 4`
(`integral_exp_abs_gaussianReal_le`). -/
lemma integral_abs_pow_gaussianReal_le (m : ℕ) :
    ∫ z, |z|^m ∂(gaussianReal 0 1) ≤ 4 * (m.factorial : ℝ) := by
  have h_int : Integrable (fun z => |z|^m) (gaussianReal 0 1) := by
    have h := integrable_abs_rpow_gaussianReal (m := m) (Nat.cast_nonneg m)
    convert h using 1
    funext z
    exact (Real.rpow_natCast |z| m).symm
  -- Pointwise bound: |z|^m ≤ m! · e^|z| from Taylor series
  have h_bound : ∀ z : ℝ, |z|^m ≤ (m.factorial : ℝ) * Real.exp (|z|) := by
    intro z
    calc |z|^m = (m.factorial : ℝ) * (|z|^m / m.factorial) := by field_simp
      _ ≤ (m.factorial : ℝ) * Real.exp (|z|) := by
          gcongr
          exact Real.pow_div_factorial_le_exp (x := |z|) (abs_nonneg z) m
  -- Integrate the bound
  calc ∫ z, |z|^m ∂(gaussianReal 0 1)
      ≤ ∫ z, (m.factorial : ℝ) * Real.exp |z| ∂(gaussianReal 0 1) := by
        apply integral_mono h_int (integrable_exp_abs_gaussianReal.const_mul _) h_bound
    _ = (m.factorial : ℝ) * ∫ z, Real.exp |z| ∂(gaussianReal 0 1) := integral_const_mul _ _
    _ ≤ (m.factorial : ℝ) * 4 := by gcongr; exact integral_exp_abs_gaussianReal_le
    _ = 4 * (m.factorial : ℝ) := by ring
end Gaussian
