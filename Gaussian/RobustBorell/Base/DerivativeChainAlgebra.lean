import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rearranging a derivative lower bound into a moment bound

In Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, a pointwise
lower bound on the derivative of `R_t` (Proposition 6.1)

`deriv R_t ≥ K * W * (E[energy^r])^(1/r)`

is combined with an upper bound `deriv R_t ≤ U` to bound the `r`-moment `E[energy^r]`. This file
proves the algebraic step, `rpow_le_of_mul_rpow_le`.

The choice of a time `t` with small derivative (via the mean value theorem and near-optimality)
is in `Gaussian.RobustBorell.DerivativeChain.TimeChoice.ToMoment`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real

/-- If `r > 0`, `K > 0`, `W > 0`, `X ≥ 0` and `K * W * X^(1/r) ≤ U`, then
`X ≤ (U / (K*W))^r`. -/
lemma rpow_le_of_mul_rpow_le
    {r K W U X : ℝ}
    (hr0 : 0 < r)
    (hK : 0 < K) (hW : 0 < W)
    (hX0 : 0 ≤ X)
    (h : K * W * X ^ (1 / r) ≤ U) :
    X ≤ (U / (K * W)) ^ r := by
  have hKW : 0 < K * W := mul_pos hK hW
  -- First isolate `X^(1/r)`.
  have hX : X ^ (1 / r) ≤ U / (K * W) := by
    -- divide both sides of `h` by the positive factor `K*W`.
    have hmul : (X ^ (1 / r)) * (K * W) ≤ U := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    exact (le_div_iff₀ hKW).2 hmul
  -- Raise both sides to the power `r` (monotone since `r>0`) and simplify.
  have hXr : (X ^ (1 / r)) ^ r ≤ (U / (K * W)) ^ r :=
    Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) hX hr0.le
  have hr_ne : r ≠ 0 := hr0.ne'
  -- Simplify `(X ^ (1 / r)) ^ r = X`.
  have hsimp : (X ^ (1 / r)) ^ r = X := by
    calc
      (X ^ (1 / r)) ^ r = X ^ ((1 / r) * r) := by
        simpa using (Real.rpow_mul hX0 (1 / r) r).symm
      _ = X ^ (1 : ℝ) := by
        congr 1
        field_simp [hr_ne]
      _ = X := by simp
  have hsimp' : (X ^ (r⁻¹)) ^ r = X := by
    simpa [one_div] using hsimp
  simpa [one_div, hsimp'] using hXr

end Gaussian.RobustBorell
