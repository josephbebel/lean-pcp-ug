import Invariance.Mossel.RhoBound.Recurrence

/-!
# Deterministic facts for the Lemma 5.4 recurrence

Elementary algebra for the nonlinear drop map `x ↦ x (1 - x^{1/α}/2)` used in Lemma 5.4 of
Mossel's "Gaussian bounds for noise correlation of functions": its power-decrement form, that it
lies in `[0, x]` for `x ∈ [0, 1]` and `α > 0`, and that a nonnegative sequence with
`B_{j+1} ≤ B_j (1 - B_j^{1/α}/2)` is nonincreasing.
-/

namespace Invariance.Mossel

noncomputable section

/--
For `x > 0`, the recurrence drop is an explicit power decrement:
`x (1 - x^{1/α}/2) = x - x^{1 + 1/α}/2`.
-/
theorem rhoBoundRecurrenceDrop_eq_sub_power
    {α x : ℝ} (hx : 0 < x) :
    rhoBoundRecurrenceDrop α x =
      x - (1 / 2 : ℝ) * x ^ (1 + 1 / α) := by
  unfold rhoBoundRecurrenceDrop
  have hmul : x * x ^ (1 / α) = x ^ (1 + 1 / α) := by
    calc
      x * x ^ (1 / α) = x ^ (1 : ℝ) * x ^ (1 / α) := by
        rw [Real.rpow_one]
      _ = x ^ (1 + 1 / α) := by
        rw [← Real.rpow_add hx]
  calc
    x * (1 - (1 / 2 : ℝ) * x ^ (1 / α))
        = x - (1 / 2 : ℝ) * (x * x ^ (1 / α)) := by
        ring
    _ = x - (1 / 2 : ℝ) * x ^ (1 + 1 / α) := by
        rw [hmul]

/-- The recurrence drop never exceeds the current value on the nonnegative half-line. -/
theorem rhoBoundRecurrenceDrop_le_self
    {α x : ℝ} (hx : 0 ≤ x) :
    rhoBoundRecurrenceDrop α x ≤ x := by
  unfold rhoBoundRecurrenceDrop
  have hxpow_nonneg : 0 ≤ x ^ (1 / α) := Real.rpow_nonneg hx _
  have hfactor : 1 - (1 / 2 : ℝ) * x ^ (1 / α) ≤ 1 := by
    nlinarith
  calc
    x * (1 - (1 / 2 : ℝ) * x ^ (1 / α)) ≤ x * 1 :=
      mul_le_mul_of_nonneg_left hfactor hx
    _ = x := by
      ring

/-- The recurrence drop remains nonnegative for `0 ≤ x ≤ 1` and positive exponent parameter. -/
theorem rhoBoundRecurrenceDrop_nonneg_of_mem_Icc
    {α x : ℝ} (hα : 0 < α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ rhoBoundRecurrenceDrop α x := by
  unfold rhoBoundRecurrenceDrop
  have hp : 0 ≤ 1 / α := div_nonneg zero_le_one hα.le
  have hxpow_le_one : x ^ (1 / α) ≤ 1 :=
    Real.rpow_le_one hx0 hx1 hp
  have hfactor : 0 ≤ 1 - (1 / 2 : ℝ) * x ^ (1 / α) := by
    nlinarith
  exact mul_nonneg hx0 hfactor

/--
Any sequence controlled by the recurrence drop is nonincreasing as long as its
current terms are nonnegative.
-/
theorem sequence_succ_le_self_of_recurrenceDrop_step
    (B : ℕ → ℝ) {α : ℝ}
    (hB_nonneg : ∀ j : ℕ, 0 ≤ B j)
    (hstep : ∀ j : ℕ, B (j + 1) ≤ rhoBoundRecurrenceDrop α (B j)) :
    ∀ j : ℕ, B (j + 1) ≤ B j := by
  intro j
  exact (hstep j).trans (rhoBoundRecurrenceDrop_le_self (hB_nonneg j))

/--
`sequence_succ_le_self_of_recurrenceDrop_step` for Mossel's recursive sequence: if its terms
are nonnegative and satisfy the recurrence-drop step bound, the sequence is nonincreasing.
-/
theorem rhoBoundSequence_succ_le_self_of_recurrenceDrop_step
    {ρ μ α : ℝ}
    (hB_nonneg : ∀ j : ℕ, 0 ≤ rhoBoundSequence ρ μ j)
    (hstep : ∀ j : ℕ,
      rhoBoundSequence ρ μ (j + 1)
        ≤ rhoBoundRecurrenceDrop α (rhoBoundSequence ρ μ j)) :
    ∀ j : ℕ, rhoBoundSequence ρ μ (j + 1) ≤ rhoBoundSequence ρ μ j :=
  sequence_succ_le_self_of_recurrenceDrop_step
    (rhoBoundSequence ρ μ) hB_nonneg hstep

end

end Invariance.Mossel
