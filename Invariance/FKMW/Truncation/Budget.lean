import Invariance.FKMW.Truncation.Height

/-!
# Choosing the truncation height `M`

The truncation arguments of the slice invariance proof produce error bounds of the form
`offset + a·M + b/M` in a free truncation height `M > 0`, or the scaled form
`offset + Mtr·a + (scale²/Mtr)·b`. These lemmas choose `M` with the optimizer of
`Invariance.FKMW.Truncation.Height`, giving `offset + 2√(ab)` (for `a, b > 0`) or
`offset + a + b + 2√(ab)` (for `a, b ≥ 0`), and `offset + scale·a + 2·scale·√(ab)` in the scaled
form.
-/

namespace Invariance.FKMW

open Real

/-- For `a, b ≥ 0` there is `M > 0` with `offset + (a·M + b/M) ≤ offset + a + b + 2√(ab)`. -/
lemma exists_pos_truncationBudget_le
    {offset a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ M : ℝ, 0 < M ∧
      offset + (a * M + b / M) ≤ offset + a + b + 2 * Real.sqrt (a * b) := by
  by_cases ha0 : a = 0
  · refine ⟨1, by norm_num, ?_⟩
    simp [ha0, add_comm]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rcases exists_pos_mul_add_div_le_add_two_mul_sqrt_mul (a := a) (b := b) ha_pos hb with
      ⟨M, hM_pos, hMbound⟩
    refine ⟨M, hM_pos, ?_⟩
    calc
      offset + (a * M + b / M) ≤ offset + (a + 2 * Real.sqrt (a * b)) := by
        simpa [add_assoc, add_left_comm, add_comm] using add_le_add_left hMbound offset
      _ ≤ offset + a + b + 2 * Real.sqrt (a * b) := by
        have hb_nonneg' : 0 ≤ b := hb
        simpa [add_assoc, add_left_comm, add_comm] using
          add_le_add_left hb_nonneg' (offset + a + 2 * Real.sqrt (a * b))

/-- For `a, b > 0` there is `M > 0` with `offset + (a·M + b/M) = offset + 2√(ab)`. -/
lemma exists_pos_truncationBudget_eq
    {offset a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧
      offset + (a * M + b / M) = offset + 2 * Real.sqrt (a * b) := by
  rcases exists_pos_mul_add_div_eq_two_mul_sqrt_mul (a := a) (b := b) ha hb with
    ⟨M, hM_pos, hEq⟩
  refine ⟨M, hM_pos, ?_⟩
  exact congrArg (fun t => offset + t) hEq

lemma scaled_truncationBudget_eq
    {scale a b M : ℝ} (hscale : scale ≠ 0) (hM : M ≠ 0) :
    (scale * M) * a + (scale ^ 2 / (scale * M)) * b = scale * (a * M + b / M) := by
  field_simp [hscale, hM]

/-- For `scale > 0`, `a > 0` and `b ≥ 0` there is `Mtr > 0` with
`offset + (Mtr·a + (scale²/Mtr)·b) ≤ offset + scale·a + 2·scale·√(ab)`. -/
lemma exists_pos_scaled_truncationBudget_le
    {offset scale a b : ℝ} (hscale_pos : 0 < scale) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ Mtr : ℝ, 0 < Mtr ∧
      offset + (Mtr * a + (scale ^ 2 / Mtr) * b) ≤
        offset + scale * a + 2 * scale * Real.sqrt (a * b) := by
  rcases exists_pos_mul_add_div_le_add_two_mul_sqrt_mul (a := a) (b := b) ha hb with
    ⟨M, hM_pos, hMbound⟩
  refine ⟨scale * M, mul_pos hscale_pos hM_pos, ?_⟩
  have hscale_nonneg : 0 ≤ scale := le_of_lt hscale_pos
  have hscaled :
      scale * (a * M + b / M) ≤ scale * (a + 2 * Real.sqrt (a * b)) := by
    exact mul_le_mul_of_nonneg_left hMbound hscale_nonneg
  have hbudget :
      offset + ((scale * M) * a + (scale ^ 2 / (scale * M)) * b) ≤
        offset + scale * (a + 2 * Real.sqrt (a * b)) := by
    have hEq :
        (scale * M) * a + (scale ^ 2 / (scale * M)) * b = scale * (a * M + b / M) :=
      scaled_truncationBudget_eq (scale := scale) (a := a) (b := b) (M := M)
        hscale_pos.ne' hM_pos.ne'
    rw [hEq]
    simpa [add_assoc, add_left_comm, add_comm] using add_le_add_left hscaled offset
  have htarget :
      offset + scale * (a + 2 * Real.sqrt (a * b)) =
        offset + scale * a + 2 * scale * Real.sqrt (a * b) := by
    ring
  simpa [htarget] using hbudget

end Invariance.FKMW
