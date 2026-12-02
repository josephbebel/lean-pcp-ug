import Invariance.FKMW.Truncation.Budget

/-!
# Optimizing the truncation height `M`

If a bound holds for every truncation height `M > 0` with an error term `a M + b/M`, then
optimizing over `M` replaces `a M + b/M` by `a + b + 2√(ab)` (or by `2√(ab)` when `a, b > 0`, at
`M = √(b/a)`). The lemmas below state this for the shapes in which the term appears in the proof
of the invariance principle of Filmus–Kindler–Mossel–Wimmer: inside a numerator divided by `σ/32`,
and scaled as `M a + (s²/M) b`.
-/

namespace Invariance.FKMW

open Real

/-- If `lhs ≤ main + (offset + (a M + b/M)) / (σ/32) + tail` for every `M > 0` (with `a, b ≥ 0`),
then `lhs ≤ main + (offset + a + b + 2√(ab)) / (σ/32) + tail`. -/
lemma chooseM_budget_over_sigma
    {lhs main tail offset a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ_pos : 0 < σ)
    (hboundM :
      ∀ M : ℝ, 0 < M →
        lhs ≤ main + (offset + (a * M + b / M)) / (σ / 32) + tail) :
    lhs ≤ main + (offset + a + b + 2 * Real.sqrt (a * b)) / (σ / 32) + tail := by
  rcases exists_pos_truncationBudget_le (offset := offset) (a := a) (b := b) ha hb with
    ⟨M, hM_pos, hbudget⟩
  have hσ32_pos : 0 < (σ / 32 : ℝ) := by
    positivity
  have hbase := hboundM M hM_pos
  have hdiv :
      (offset + (a * M + b / M)) / (σ / 32) ≤
        (offset + a + b + 2 * Real.sqrt (a * b)) / (σ / 32) := by
    exact div_le_div_of_nonneg_right hbudget (le_of_lt hσ32_pos)
  have hstep :
      main + (offset + (a * M + b / M)) / (σ / 32) + tail ≤
        main + (offset + a + b + 2 * Real.sqrt (a * b)) / (σ / 32) + tail := by
    gcongr
  exact le_trans hbase hstep

/-- If `lhs ≤ main + ((offset + (a M + b/M)) + extra) / (σ/32)` for every `M > 0` (with
`a, b ≥ 0`), then `lhs ≤ main + ((offset + a + b + 2√(ab)) + extra) / (σ/32)`. -/
lemma chooseM_budget_in_num_over_sigma
    {lhs main extra offset a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ_pos : 0 < σ)
    (hboundM :
      ∀ M : ℝ, 0 < M →
        lhs ≤ main + ((offset + (a * M + b / M)) + extra) / (σ / 32)) :
    lhs ≤ main + ((offset + a + b + 2 * Real.sqrt (a * b)) + extra) / (σ / 32) := by
  rcases exists_pos_truncationBudget_le (offset := offset) (a := a) (b := b) ha hb with
    ⟨M, hM_pos, hbudget⟩
  have hσ32_pos : 0 < (σ / 32 : ℝ) := by
    positivity
  have hbase := hboundM M hM_pos
  have hnum :
      (offset + (a * M + b / M)) + extra ≤
        (offset + a + b + 2 * Real.sqrt (a * b)) + extra := by
    simpa [add_assoc, add_comm, add_left_comm] using add_le_add_right hbudget extra
  have hdiv :
      ((offset + (a * M + b / M)) + extra) / (σ / 32) ≤
        ((offset + a + b + 2 * Real.sqrt (a * b)) + extra) / (σ / 32) := by
    exact div_le_div_of_nonneg_right hnum (le_of_lt hσ32_pos)
  have hstep :
      main + ((offset + (a * M + b / M)) + extra) / (σ / 32) ≤
        main + ((offset + a + b + 2 * Real.sqrt (a * b)) + extra) / (σ / 32) := by
    gcongr
  exact le_trans hbase hstep

/-- For `a, b > 0`: if `lhs ≤ main + ((offset + (a M + b/M)) + extra) / (σ/32)` for every
`M > 0`, then `lhs ≤ main + ((offset + 2√(ab)) + extra) / (σ/32)`. -/
lemma chooseM_budget_eq_in_num_over_sigma
    {lhs main extra offset a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ_pos : 0 < σ)
    (hboundM :
      ∀ M : ℝ, 0 < M →
        lhs ≤ main + ((offset + (a * M + b / M)) + extra) / (σ / 32)) :
    lhs ≤ main + ((offset + 2 * Real.sqrt (a * b)) + extra) / (σ / 32) := by
  rcases exists_pos_truncationBudget_eq (offset := offset) (a := a) (b := b) ha hb with
    ⟨M, hM_pos, hbudget⟩
  have hσ32_pos : 0 < (σ / 32 : ℝ) := by
    positivity
  have hbase := hboundM M hM_pos
  have hnum :
      (offset + (a * M + b / M)) + extra ≤
        (offset + 2 * Real.sqrt (a * b)) + extra := by
    exact le_of_eq <| congrArg (fun t : ℝ => t + extra) hbudget
  have hdiv :
      ((offset + (a * M + b / M)) + extra) / (σ / 32) ≤
        ((offset + 2 * Real.sqrt (a * b)) + extra) / (σ / 32) := by
    exact div_le_div_of_nonneg_right hnum (le_of_lt hσ32_pos)
  have hstep :
      main + ((offset + (a * M + b / M)) + extra) / (σ / 32) ≤
        main + ((offset + 2 * Real.sqrt (a * b)) + extra) / (σ / 32) := by
    gcongr
  exact le_trans hbase hstep

/-- For `s > 0`, `a > 0`, `b ≥ 0`: if `lhs ≤ offset + (M a + (s²/M) b)` for every `M > 0`, then
`lhs ≤ offset + s a + 2 s √(ab)`. -/
lemma chooseM_scaled_budget
    {lhs offset scale a b : ℝ}
    (hscale_pos : 0 < scale) (ha : 0 < a) (hb : 0 ≤ b)
    (hboundM :
      ∀ Mtr : ℝ, 0 < Mtr →
        lhs ≤ offset + (Mtr * a + (scale ^ 2 / Mtr) * b)) :
    lhs ≤ offset + scale * a + 2 * scale * Real.sqrt (a * b) := by
  rcases exists_pos_scaled_truncationBudget_le
      (offset := offset) (scale := scale) (a := a) (b := b) hscale_pos ha hb with
    ⟨Mtr, hMtr_pos, hbudget⟩
  exact le_trans (hboundM Mtr hMtr_pos) hbudget

end Invariance.FKMW
