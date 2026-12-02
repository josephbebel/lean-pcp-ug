import Mathlib.Analysis.Complex.ExponentialBounds
import PCP.MRTwoQuery.Section10.RMLPRConstruction

/-!
# Arithmetic inequalities for the Section 8 realizations

Small real and natural-number inequalities used in `PCP.MRTwoQuery.Section8Realizations`
(the Section 8 parameter choices of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error").
They are stated as separate lemmas so that the `nlinarith` calls are not re-elaborated inside
large dependent records.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

theorem section8_eight_le_twelve_log_two : (8 : ℝ) ≤ 12 * Real.log 2 := by
  nlinarith [Real.log_two_gt_d9]

theorem section8_four_mul_le_eight_mul_pred_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    4 * c ≤ 8 * (c - 1) := by
  nlinarith [hc]

theorem section8_twelve_mul_le_twelve_mul {x y : ℝ} (hxy : x ≤ y) :
    12 * x ≤ 12 * y := by
  nlinarith [hxy]

theorem section8_inv_two_mul_lt_inv {x : ℝ} (hx : 0 < x) :
    (1 : ℝ) / (2 * x) < 1 / x := by
  rw [div_lt_div_iff₀ (by positivity) hx]
  nlinarith [hx]

theorem section8_inv_two_sq_lt_inv_sq {x : ℝ} (hx : 0 < x) :
    (1 : ℝ) / (2 * x ^ 2) < 1 / x ^ 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_ne_zero (ne_of_gt hx)]

theorem section8_five_mul_sum_le_twentieths {x y : ℝ}
    (hx : x ≤ 1 / 20) (hy : y ≤ 1 / 20) :
    5 * (x + y) ≤ 5 * (1 / 20 + 1 / 20) := by
  nlinarith [hx, hy]

theorem section8_five_mul_sum_lt_one {x y : ℝ}
    (hx : x ≤ 1 / 20) (hy : y ≤ 1 / 20) :
    5 * (x + y) < 1 := by
  nlinarith [hx, hy]

/-- `5·(8x+4y) ≤ 3/8` for `x, y ≤ 1/160`. -/
theorem section8_five_mul_coeff_sum_le {x y : ℝ}
    (hx : x ≤ 1 / 160) (hy : y ≤ 1 / 160) :
    5 * (8 * x + 4 * y) ≤ 3 / 8 := by
  nlinarith [hx, hy]

theorem section8_hadArity_final_step {T k : ℕ}
    (h : 5 ≤ 63 * (T ^ 4 * k)) :
    T ^ 4 * k + 5 ≤ T ^ 4 * (64 * k) := by
  nlinarith [h]

theorem section8_absorb_first_branch_real {Base D k F : ℝ}
    (hkey : 4 * Base ^ 4 * D + k ≤ F) :
    D * (4 * Base ^ 4) ≤ F - k := by
  nlinarith [hkey]

theorem section8_mul_lt_one_of_lt_inv_131072 {x : ℝ}
    (hx : x < 1 / 131072) :
    x * 131072 < 1 := by
  nlinarith [hx]

theorem section8_div_le_inv_of_scaled_le {d F c : ℝ}
    (hF : 0 < F) (hc : 0 < c) (h : c * d ≤ F) :
    d / F ≤ 1 / c := by
  rw [div_le_div_iff₀ hF hc]
  nlinarith [h]

theorem section8_nonneg_add_six_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x + 6 := by
  nlinarith [hx]

theorem section8_two_le_prime_power {p e : ℕ}
    (hp : Nat.Prime p) (he : 0 < e) :
    2 ≤ p ^ e := by
  calc
    2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.one_le he

theorem section8_lt_of_scaled_succ_lt {d k F : ℕ}
    (h : d * (k + 1) + k + 1 < F) :
    d < F := by
  have hd_le : d ≤ d * (k + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos k)
  omega

theorem section8_four_le_four_mul_sq_of_pos {B : ℕ} (hB : 0 < B) :
    4 ≤ 4 * B ^ 2 := by
  have hB1 : 1 ≤ B := Nat.succ_le_of_lt hB
  calc
    4 = 4 * 1 := by norm_num
    _ ≤ 4 * B ^ 2 := Nat.mul_le_mul_left 4 (one_le_pow₀ hB1)

end

end
end PCP.MRTwoQuery
