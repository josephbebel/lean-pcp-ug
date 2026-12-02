import Gaussian.RobustBorell.Slope.PoincareBridge
import Gaussian.RobustBorell.Slope.TimeShiftBound

/-!
# Slope closeness implies a small time shift

`poincare_to_smoothedHalfspace_via_timeShift` assumes `|t' - t| ≤ min (t/2) (1/2)` for
`t' = timeOfSlope ‖E[∇v_t]‖₂`. This file derives that hypothesis, and `E[∇v_t] ≠ 0`, from a
bound on `|‖E[∇v_t]‖₂ - k_t t|`, using `timeOfSlope_shift_small_of_abs_sub_le`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real

noncomputable section

variable {n : ℕ}

/-- If `0 < t` and `|‖E[∇v_t]‖₂ - k_t t| ≤ k_t t / 4`, then `E[∇v_t] ≠ 0`. -/
lemma expectedGradient_ne_zero_of_slopeNorm_close
    {t : ℝ} (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hclose :
      |slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) - k_t t| ≤ (k_t t) / 4) :
    (expectedGradient (n := n) (v_t t f)) ≠ 0 := by
  have hkpos : 0 < k_t t := k_t_pos t ht
  have hLpos : 0 < slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) := by
    have hneg : -(k_t t / 4) ≤ slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) - k_t t := by
      have := neg_abs_le (slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) - k_t t)
      linarith
    have hLge : (3 / 4 : ℝ) * (k_t t) ≤ slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) := by
      nlinarith [hneg, hclose]
    have : 0 < (3 / 4 : ℝ) * (k_t t) := by nlinarith [hkpos]
    exact lt_of_lt_of_le this hLge
  intro hg0
  have : slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) = 0 := by
    simp [slopeNorm, hg0]
  linarith

/-- If `0 < t`, `E[∇v_t] ≠ 0` and `|‖E[∇v_t]‖₂ - k_t t| ≤ (k_t t / 2) · min (t/2) (1/2)`, then
`t' = timeOfSlope ‖E[∇v_t]‖₂` satisfies `|t' - t| ≤ min (t/2) (1/2)`. -/
lemma ht_shift_small_of_slopeNorm_close
    {t : ℝ} (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hg_nonzero : (expectedGradient (n := n) (v_t t f)) ≠ 0)
    (hclose :
      |slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) - k_t t| ≤
        (k_t t) / 2 * min (t / 2) (1 / 2)) :
    ∀ t' : ℝ,
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t f))) →
        |t' - t| ≤ min (t / 2) (1 / 2) := by
  intro t' ht'
  subst ht'
  have hLpos :
      0 < slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) :=
    slopeNorm_pos_of_ne_zero (n := n) _ hg_nonzero
  simpa [abs_sub_comm] using
    timeOfSlope_shift_small_of_abs_sub_le (t := t)
      (L := slopeNorm (n := n) (expectedGradient (n := n) (v_t t f))) ht hLpos hclose

end

end Gaussian.RobustBorell
