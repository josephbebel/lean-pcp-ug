import Gaussian.Calculus.Arithmetic

/-!
# Numeric facts about the Section 6 exponent

Elementary facts about `β = r / (1-r)`, and the consequences `A ≤ 2/3` and `A < 1` of the
condition `6 β L² ≤ 1`, where `A = (4β/(1+ρ)) L²`.
-/

namespace Gaussian.RobustBorell

/-- `β = r / (1-r)` is nonnegative for `0 < r < 1`. -/
lemma beta_nonneg_of_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ r / (1 - r) := by
  have h : 0 < 1 - r := sub_pos.2 hr1
  exact div_nonneg hr0.le h.le

/-- If `β ≥ 0`, `ρ > 0` and `6 β L² ≤ 1`, then `(4β/(1+ρ)) L² ≤ 2/3`. -/
lemma A_le_two_thirds_of_six_beta_L_sq_le_one
    {ρ β L : ℝ} (hβ0 : 0 ≤ β) (hρ : 0 < ρ) (hβL : 6 * β * L ^ 2 ≤ 1) :
    (4 * β / (1 + ρ)) * L ^ 2 ≤ (2 / 3 : ℝ) := by
  have hβL2 : β * L ^ 2 ≤ (1 / 6 : ℝ) := by nlinarith [hβL]
  have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith
  have hdiv : (4 * β / (1 + ρ) : ℝ) ≤ 4 * β :=
    div_le_self (by nlinarith [hβ0]) h1ρ_ge_one
  have hmul :=
    mul_le_mul_of_nonneg_right hdiv (by nlinarith : 0 ≤ L ^ 2)
  have : (4 * β) * L ^ 2 ≤ (2 / 3 : ℝ) := by nlinarith [hβL2]
  exact le_trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul) this

lemma A_lt_one_of_A_le_two_thirds {A : ℝ} (hA : A ≤ (2 / 3 : ℝ)) : A < 1 := by
  linarith

/-- If `β ≥ 0`, `ρ > 0` and `6 β L² ≤ 1`, then `(4β/(1+ρ)) L² < 1`. -/
lemma A_lt_one_of_six_beta_L_sq_le_one
    {ρ β L : ℝ} (hβ0 : 0 ≤ β) (hρ : 0 < ρ) (hβL : 6 * β * L ^ 2 ≤ 1) :
    (4 * β / (1 + ρ)) * L ^ 2 < 1 :=
  A_lt_one_of_A_le_two_thirds
    (A := (4 * β / (1 + ρ)) * L ^ 2)
    (A_le_two_thirds_of_six_beta_L_sq_le_one (ρ := ρ) (β := β) (L := L) hβ0 hρ hβL)

end Gaussian.RobustBorell
