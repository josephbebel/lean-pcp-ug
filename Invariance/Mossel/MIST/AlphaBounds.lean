import Invariance.Mossel.MIST.Replacement.SummedBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coarse `α` bounds for the final Majority is Stablest parameter choice

The final threshold in the Majority is Stablest theorem (Theorem 6.3 of Mossel, *Gaussian bounds
for noise correlation of functions*) requires the denominator from the smoothed invariance theorem
to be a constant multiple of `log(1/α)`. This file proves that for the explicit exponential base
`gaussianBlockZetaCjAbsorbBase α 1` of the two-function argument, which comes from the
invariance principle (Theorem 4.1, `CJ` in Lean names).

The numerical constants are deliberately coarse. They are absolute and keep the dependence linear
in `log(1/α)`, which is what the theorem needs.
-/

namespace Invariance.Mossel

noncomputable section

/-- Coarse bound `propBddCjAlphaBase α ≤ 1000 / α` for `0 < α ≤ 1/2`. -/
lemma propBddCjAlphaBase_le_const_div_alpha
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) :
    propBddCjAlphaBase α ≤ 1000 / α := by
  unfold propBddCjAlphaBase
  have hαle1 : α ≤ 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hα_le_sqrt : α ≤ Real.sqrt α := by
    have hsq : α ^ (2 : ℕ) ≤ (Real.sqrt α) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hα0.le]
      nlinarith [hα0, hαle1]
    have habs : |α| ≤ |Real.sqrt α| := (sq_le_sq.mp hsq)
    simpa [abs_of_nonneg hα0.le, abs_of_nonneg (Real.sqrt_nonneg α)] using habs
  have hconst : 16 * Real.sqrt 2 ≤ (1000 : ℝ) := by
    have hsq2 : (Real.sqrt 2) ^ (2 : ℕ) = (2 : ℝ) :=
      Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 2)]
  rw [div_le_div_iff₀ hsqrt_pos hα0]
  nlinarith [hα_le_sqrt, hconst]

/-- Coarse bound `gaussianBlockZetaCjAbsorbBase α 1 ≤ 100000 / α` for `0 < α ≤ 1/2`. -/
lemma gaussianBlockZetaCjAbsorbBase_one_le_const_div_alpha
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) :
    gaussianBlockZetaCjAbsorbBase α 1 ≤ 100000 / α := by
  have hbase : propBddCjAlphaBase α ≤ 1000 / α :=
    propBddCjAlphaBase_le_const_div_alpha hα0 hαhalf
  have hone_le : (1 : ℝ) ≤ 1000 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have hmaxbase : max (propBddCjAlphaBase α) 1 ≤ 1000 / α :=
    max_le hbase hone_le
  unfold gaussianBlockZetaCjAbsorbBase gaussianBlockZetaCjPrefactor
  norm_num
  calc
    40 * max (propBddCjAlphaBase α) 1 ≤ 40 * (1000 / α) := by
      exact mul_le_mul_of_nonneg_left hmaxbase (by norm_num)
    _ = 40000 / α := by ring
    _ ≤ 100000 / α := by
      gcongr
      norm_num

/--
The denominator inflation needed to absorb the explicit base `gaussianBlockZetaCjAbsorbBase α 1`
is at most an absolute constant times `log(1/α)` for `0 < α ≤ 1/2`.
-/
theorem log_gaussianBlockZetaCjAbsorbBase_one_add_one_le_const_mul_log_inv_alpha
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) :
    Real.log (gaussianBlockZetaCjAbsorbBase α 1) + 1 ≤
      300000 * Real.log (1 / α) := by
  let A := gaussianBlockZetaCjAbsorbBase α 1
  let K := Real.log (1 / α)
  have hαlt1 : α < 1 := by linarith
  have hKpos : 0 < K := by
    dsimp [K]
    exact Real.log_pos (one_lt_one_div hα0 hαlt1)
  have htwo_le_inv : (2 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have hK_ge_log2 : Real.log 2 ≤ K := by
    dsimp [K]
    exact Real.log_le_log (by norm_num) htwo_le_inv
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt
      (lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803)
        Real.log_two_gt_d9)
  have hKhalf : (1 / 2 : ℝ) ≤ K := hhalf_le_log2.trans hK_ge_log2
  have hApos : 0 < A := by
    dsimp [A]
    exact lt_trans zero_lt_one (one_lt_gaussianBlockZetaCjAbsorbBase α 1)
  have hbound : A ≤ 100000 / α := by
    dsimp [A]
    exact gaussianBlockZetaCjAbsorbBase_one_le_const_div_alpha hα0 hαhalf
  have hlog_le : Real.log A ≤ Real.log (100000 / α) :=
    Real.log_le_log hApos hbound
  have hlog_eq : Real.log (100000 / α) = Real.log (100000 : ℝ) + K := by
    dsimp [K]
    rw [Real.log_div (by norm_num : (100000 : ℝ) ≠ 0) hα0.ne']
    rw [show Real.log (1 / α) = -Real.log α by
      simp [one_div, Real.log_inv]]
    ring
  have hlog_const : Real.log (100000 : ℝ) ≤ 100000 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000)
    linarith
  calc
    Real.log A + 1 ≤ Real.log (100000 / α) + 1 := by linarith
    _ = Real.log (100000 : ℝ) + K + 1 := by rw [hlog_eq]
    _ ≤ 100000 + K + 1 := by linarith
    _ ≤ 300000 * K := by nlinarith

end

end Invariance.Mossel
