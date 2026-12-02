import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivative bounds for real powers on `[0,1]`

The second derivative of `y ↦ y^q` and bounds on its first two derivatives on `[0, 1]`:
`|φ'| ≤ q` for `q ≥ 1`, `|φ''| ≤ q(q-1)` for `q ≥ 2`, and the constants `3` and `6` when
`2 ≤ q ≤ 3`. These are used in the growth estimates for powers of smooth inputs.
-/

namespace Gaussian

/-- The second derivative of `y ↦ y^q`: `q(q-1) y^(q-2)`. -/
lemma iteratedDeriv_two_rpow_const_core (q x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => y ^ q) x = q * (q - 1) * x ^ (q - 2) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const q x 2]
  norm_num [descPochhammer]

lemma abs_deriv_rpow_const_le_three_of_mem_Icc_core
    {q x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    |deriv (fun y : ℝ => y ^ q) x| ≤ 3 := by
  rw [Real.deriv_rpow_const]
  have hq_nonneg : 0 ≤ q := by linarith
  have hxpow : x ^ (q - 1) ≤ 1 := by
    exact Real.rpow_le_one hx0 hx1 (by linarith)
  have hxpow_nonneg : 0 ≤ x ^ (q - 1) := Real.rpow_nonneg hx0 _
  rw [abs_mul, abs_of_nonneg hq_nonneg, abs_of_nonneg hxpow_nonneg]
  nlinarith

lemma abs_iteratedDeriv_two_rpow_const_le_six_of_mem_Icc_core
    {q x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    |iteratedDeriv 2 (fun y : ℝ => y ^ q) x| ≤ 6 := by
  rw [iteratedDeriv_two_rpow_const_core, abs_mul, abs_mul]
  have hq_nonneg : 0 ≤ q := by linarith
  have hq1_nonneg : 0 ≤ q - 1 := by linarith
  have hcoeff : q * (q - 1) ≤ 6 := by
    nlinarith
  have hxpow : x ^ (q - 2) ≤ 1 := by
    exact Real.rpow_le_one hx0 hx1 (by linarith)
  have hxpow_nonneg : 0 ≤ x ^ (q - 2) := Real.rpow_nonneg hx0 _
  rw [abs_of_nonneg hq_nonneg, abs_of_nonneg hq1_nonneg,
    abs_of_nonneg hxpow_nonneg]
  have hprod : q * (q - 1) * x ^ (q - 2) ≤ 6 := by
    have hmul : q * (q - 1) * x ^ (q - 2) ≤ (q * (q - 1)) * 1 := by
      gcongr
    nlinarith
  nlinarith

/-- General-`q` version of `abs_deriv_rpow_const_le_three_of_mem_Icc_core`: on `[0, 1]` the
derivative of `y ↦ y ^ q` is bounded by `q` (no upper cap on `q`). -/
lemma abs_deriv_rpow_const_le_of_mem_Icc
    {q x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq1 : 1 ≤ q) :
    |deriv (fun y : ℝ => y ^ q) x| ≤ q := by
  rw [Real.deriv_rpow_const]
  have hq_nonneg : 0 ≤ q := by linarith
  have hxpow : x ^ (q - 1) ≤ 1 := Real.rpow_le_one hx0 hx1 (by linarith)
  have hxpow_nonneg : 0 ≤ x ^ (q - 1) := Real.rpow_nonneg hx0 _
  rw [abs_mul, abs_of_nonneg hq_nonneg, abs_of_nonneg hxpow_nonneg]
  nlinarith

/-- General-`q` version of `abs_iteratedDeriv_two_rpow_const_le_six_of_mem_Icc_core`: on `[0, 1]`
the second derivative of `y ↦ y ^ q` is bounded by `q * (q - 1)` (no upper cap on `q`). -/
lemma abs_iteratedDeriv_two_rpow_const_le_of_mem_Icc
    {q x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq2 : 2 ≤ q) :
    |iteratedDeriv 2 (fun y : ℝ => y ^ q) x| ≤ q * (q - 1) := by
  rw [iteratedDeriv_two_rpow_const_core, abs_mul, abs_mul]
  have hq_nonneg : 0 ≤ q := by linarith
  have hq1_nonneg : 0 ≤ q - 1 := by linarith
  have hxpow : x ^ (q - 2) ≤ 1 := Real.rpow_le_one hx0 hx1 (by linarith)
  have hxpow_nonneg : 0 ≤ x ^ (q - 2) := Real.rpow_nonneg hx0 _
  rw [abs_of_nonneg hq_nonneg, abs_of_nonneg hq1_nonneg, abs_of_nonneg hxpow_nonneg]
  have hcoeff_nonneg : 0 ≤ q * (q - 1) := mul_nonneg hq_nonneg hq1_nonneg
  nlinarith

end Gaussian
