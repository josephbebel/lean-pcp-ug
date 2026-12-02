import Boolean.Cube.BernoulliParam
import Invariance.FKMW.Regime.Constants

/-!
# Elementary bounds on `n`, `d` and `p`

Elementary facts about `n`, `d` and `p` used throughout the proof of the invariance principle:
`d < n` from `2d ≤ n`, positivity of `p(1-p)`, `p(1-p)n` and `p(1-p)a` (for `0 < p < 1`, for
`0 < p ≤ 1/2`, or from `BernoulliPData p`), and small comparisons of natural numbers and reals.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section
open Boolean

lemma d_lt_n_of_two_mul_d_le
    {d n : ℕ} (hd_pos : 0 < d) (hd_small : 2 * d ≤ n) :
    (d : ℝ) < (n : ℝ) := by
  have hd_lt_two_mul : d < 2 * d := by omega
  exact_mod_cast lt_of_lt_of_le hd_lt_two_mul hd_small

lemma n_sub_d_pos_of_two_mul_d_le
    {d n : ℕ} (hd_pos : 0 < d) (hd_small : 2 * d ≤ n) :
    0 < (n : ℝ) - (d : ℝ) := by
  exact sub_pos.mpr (d_lt_n_of_two_mul_d_le hd_pos hd_small)

lemma p_mul_one_sub_p_pos
    {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 < p * (1 - p) := by
  exact (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one).prod_pos

lemma p_mul_one_sub_p_pos_of_data
    {p : ℝ} (hp : BernoulliPData p) :
    0 < p * (1 - p) :=
  hp.prod_pos

lemma hp_lt_one_of_le_half
    {p : ℝ} (hp_le_half : p ≤ 1 / 2) :
    p < 1 := by
  exact lt_of_le_of_lt hp_le_half (by norm_num)

lemma one_sub_p_pos_of_le_half
    {p : ℝ} (hp_le_half : p ≤ 1 / 2) :
    0 < 1 - p := by
  exact sub_pos.mpr (hp_lt_one_of_le_half hp_le_half)

lemma p_mul_one_sub_p_pos_of_le_half
    {p : ℝ} (hp_pos : 0 < p) (hp_le_half : p ≤ 1 / 2) :
    0 < p * (1 - p) := by
  exact (BernoulliPData.of_le_half hp_pos hp_le_half).prod_pos

lemma sq_le_one_of_nonneg_of_le_one
    {x : ℝ} (hx_nonneg : 0 ≤ x) (hx_le_one : x ≤ 1) :
    x ^ (2 : ℕ) ≤ 1 := by
  have hsq_le : x * x ≤ 1 * 1 := by
    exact mul_le_mul hx_le_one hx_le_one hx_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  simpa [pow_two] using hsq_le

lemma p_mul_one_sub_p_mul_nat_pos
    {p : ℝ} {n : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (hn_pos : 0 < (n : ℝ)) :
    0 < p * (1 - p) * (n : ℝ) := by
  exact mul_pos (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one).prod_pos hn_pos

lemma p_mul_one_sub_p_mul_nat_pos_of_data
    {p : ℝ} {n : ℕ}
    (hp : BernoulliPData p) (hn_pos : 0 < (n : ℝ)) :
    0 < p * (1 - p) * (n : ℝ) := by
  exact mul_pos hp.prod_pos hn_pos

lemma p_mul_one_sub_p_mul_sub_pos
    {p a : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (ha_pos : 0 < a) :
    0 < p * (1 - p) * a := by
  exact mul_pos (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one).prod_pos ha_pos

lemma p_mul_one_sub_p_mul_sub_pos_of_data
    {p a : ℝ}
    (hp : BernoulliPData p) (ha_pos : 0 < a) :
    0 < p * (1 - p) * a := by
  exact mul_pos hp.prod_pos ha_pos

lemma two_mul_nat_le_mul_nat
    {d c : ℕ} (hc : 2 ≤ c) :
    2 * d ≤ c * d := by
  exact Nat.mul_le_mul_right d hc

lemma three_mul_nat_le_mul_nat
    {d c : ℕ} (hc : 3 ≤ c) :
    3 * d ≤ c * d := by
  exact Nat.mul_le_mul_right d hc

lemma add_le_two_mul_of_le
    {x y : ℝ} (hxy : x ≤ y) :
    x + y ≤ (2 : ℝ) * y := by
  calc
    x + y ≤ y + y := by simpa [add_comm] using add_le_add_right hxy y
    _ = (2 : ℝ) * y := by ring

lemma self_le_mul_of_one_le_of_nonneg
    {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    x ≤ x * y := by
  simpa [one_mul] using (mul_le_mul_of_nonneg_left hy hx)

end
end

end

end Invariance.FKMW
