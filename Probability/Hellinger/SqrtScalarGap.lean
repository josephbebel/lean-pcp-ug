import Probability.Hellinger.Threshold

/-!
# Absorbing square-root losses into linear terms

Real-variable inequalities that absorb a square-root loss `c √x` into a linear term `w x`:
`c √x - w x ≤ c² / (4w)` for `w > 0`, its two-variable sum, and the consequence that
`1 - wP c0 - wU x - wV y + c (√x + √y) ≤ 1 - wP c0 / 2` once
`c² / (4 wU) + c² / (4 wV) ≤ wP c0 / 2`.
-/

noncomputable section

namespace Probability

/--
Completing the square in `√x`:

`c * sqrt x - w * x ≤ c^2 / (4w)` for `w > 0`, `x ≥ 0`.
-/
theorem sqrt_linear_sub_quadratic_le {w c x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) :
    c * Real.sqrt x - w * x ≤ c ^ 2 / (4 * w) := by
  rw [le_div_iff₀ (by nlinarith)]
  have hsq : 0 ≤ (2 * w * Real.sqrt x - c) ^ 2 := sq_nonneg _
  have hsqrt : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  rw [sub_sq, mul_pow, hsqrt] at hsq
  ring_nf at hsq ⊢
  nlinarith

/-- Sum of two copies of `sqrt_linear_sub_quadratic_le`: for `wU, wV > 0` and `x, y ≥ 0`,
`c (√x + √y) - wU x - wV y ≤ c² / (4 wU) + c² / (4 wV)`. -/
theorem two_sqrt_losses_le_quadratic_budget
    {wU wV c x y : ℝ} (hwU : 0 < wU) (hwV : 0 < wV)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * (Real.sqrt x + Real.sqrt y) - wU * x - wV * y
      ≤ c ^ 2 / (4 * wU) + c ^ 2 / (4 * wV) := by
  have hxbound := sqrt_linear_sub_quadratic_le (w := wU) (c := c) (x := x) hwU hx
  have hybound := sqrt_linear_sub_quadratic_le (w := wV) (c := c) (x := y) hwV hy
  linarith

/--
For `wU, wV > 0` and `x, y ≥ 0`, if `c² / (4 wU) + c² / (4 wV) ≤ wP c0 / 2`, then

`1 - wP*c0 - wU*x - wV*y + c*(sqrt x + sqrt y) ≤ 1 - wP*c0/2`.
-/
theorem mixedValue_sqrt_losses_le_one_sub_half_gap
    {wU wV wP c0 c x y : ℝ}
    (hwU : 0 < wU) (hwV : 0 < wV) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbudget : c ^ 2 / (4 * wU) + c ^ 2 / (4 * wV) ≤ wP * c0 / 2) :
    1 - wP * c0 - wU * x - wV * y + c * (Real.sqrt x + Real.sqrt y)
      ≤ 1 - wP * c0 / 2 := by
  have hpen := two_sqrt_losses_le_quadratic_budget
    (wU := wU) (wV := wV) (c := c) (x := x) (y := y) hwU hwV hx hy
  linarith

end Probability

end
