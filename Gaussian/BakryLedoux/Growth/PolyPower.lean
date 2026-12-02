import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Gaussian.BakryLedoux.Growth.Polynomial
import Gaussian.BakryLedoux.Arithmetic

/-!
# Power bounds for polynomial growth terms

Elementary inequalities for terms of the form `1 + t^m`: transfer of a norm comparison to powers,
domination of products by a single power, and fourth-power bounds.
-/

namespace Gaussian
open Gaussian

/-- For reals `x, z ≥ 0` with `x ≤ c z` (`c ≥ 0`) and `m ≥ 0`: `1 + x^m ≤ (c + 1)^m (1 + z^m)`. -/
lemma power_bound_transfer {c : ℝ} (hc : 0 ≤ c) (m : ℝ) (hm : 0 ≤ m)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (h_bound : x ≤ c * z) :
    1 + x^m ≤ (c + 1)^m * (1 + z^m) := by
  have h1 : x^m ≤ (c * z)^m := Real.rpow_le_rpow hx h_bound hm
  have h2 : (c * z)^m = c^m * z^m := Real.mul_rpow hc hz
  have h3 : c^m ≤ (c + 1)^m := Real.rpow_le_rpow hc (by linarith : c ≤ c + 1) hm
  have h_one_le : 1 ≤ (c + 1)^m := Real.one_le_rpow (by linarith : 1 ≤ c + 1) hm
  calc 1 + x^m ≤ 1 + c^m * z^m := by linarith [h1, h2]
    _ ≤ (c + 1)^m + (c + 1)^m * z^m := by
        have hz_nn : 0 ≤ z^m := Real.rpow_nonneg hz m
        nlinarith [h3, h_one_le, hz_nn]
    _ = (c + 1)^m * (1 + z^m) := by ring

/-- For `t ≥ 0` and `m₁, m₂, m₃ ≥ 0`:
`(1 + t^{m₁})(1 + t^{m₂})(1 + t^{m₃})(1 + t) ≤ 16 (1 + t^{m₁+m₂+m₃+1})⁴`. -/
lemma polynomial_product_domination (t : ℝ) (ht : 0 ≤ t) (m1 m2 m3 : ℝ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) :
    (1 + t^m1) * (1 + t^m2) * (1 + t^m3) * (1 + t) ≤ 16 * (1 + t^(m1 + m2 + m3 + 1))^4 := by
  have h_M_nn : 0 ≤ m1 + m2 + m3 + 1 := by linarith
  have h_B_nn : 0 ≤ t^(m1 + m2 + m3 + 1) := Real.rpow_nonneg ht _
  -- Each factor (1 + t^mᵢ) ≤ 2 * (1 + t^M) when mᵢ ≤ M
  have h_bound_factor : ∀ m : ℝ, 0 ≤ m → m ≤ m1 + m2 + m3 + 1 →
      (1 + t^m) ≤ 2 * (1 + t^(m1 + m2 + m3 + 1)) := by
    intro m hm h_le
    have h_A_bound : t^m ≤ t^(m1 + m2 + m3 + 1) + 1 := by
      by_cases hz : t ≤ 1
      · have : t^m ≤ 1 := Real.rpow_le_one ht hz hm
        linarith
      · push Not at hz
        have ht1 : 1 ≤ t := le_of_lt hz
        have : t^m ≤ t^(m1 + m2 + m3 + 1) := Real.rpow_le_rpow_of_exponent_le ht1 h_le
        linarith
    linarith
  have h1 : (1 + t^m1) ≤ 2 * (1 + t^(m1 + m2 + m3 + 1)) := h_bound_factor m1 hm1 (by linarith)
  have h2 : (1 + t^m2) ≤ 2 * (1 + t^(m1 + m2 + m3 + 1)) := h_bound_factor m2 hm2 (by linarith)
  have h3 : (1 + t^m3) ≤ 2 * (1 + t^(m1 + m2 + m3 + 1)) := h_bound_factor m3 hm3 (by linarith)
  have h4 : (1 + t) ≤ 2 * (1 + t^(m1 + m2 + m3 + 1)) := by
    have h_t_bound : t ≤ t^(m1 + m2 + m3 + 1) + 1 := by
      by_cases hz : t ≤ 1
      · linarith
      · push Not at hz
        have ht1 : 1 ≤ t := le_of_lt hz
        have h_exp_ge_1 : 1 ≤ m1 + m2 + m3 + 1 := by linarith
        have : t ≤ t^(m1 + m2 + m3 + 1) := by
          calc t = t^(1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ t^(m1 + m2 + m3 + 1) := Real.rpow_le_rpow_of_exponent_le ht1 h_exp_ge_1
        linarith
    linarith
  have hp : 0 ≤ 1 + t^(m1 + m2 + m3 + 1) := by linarith
  have hp1 : 0 ≤ 1 + t^m1 := by positivity
  have hp2 : 0 ≤ 1 + t^m2 := by positivity
  have hp3 : 0 ≤ 1 + t^m3 := by positivity
  have hp4 : 0 ≤ 1 + t := by linarith
  calc (1 + t^m1) * (1 + t^m2) * (1 + t^m3) * (1 + t)
      ≤ (2 * (1 + t^(m1 + m2 + m3 + 1))) * (2 * (1 + t^(m1 + m2 + m3 + 1))) *
        (2 * (1 + t^(m1 + m2 + m3 + 1))) * (2 * (1 + t^(m1 + m2 + m3 + 1))) := by
          have := mul_le_mul h1 h2 hp2 (by linarith : 0 ≤ 2 * (1 + t^(m1 + m2 + m3 + 1)))
          have := mul_le_mul this h3 hp3 (by nlinarith [hp])
          have := mul_le_mul this h4 hp4 (by nlinarith [hp])
          convert this using 1
    _ = 16 * (1 + t^(m1 + m2 + m3 + 1))^4 := by ring

/-- Power of 4 bound: `(1 + t^M)^4 ≤ 8 * (1 + t^{4M})` for nonnegative t and M. -/
lemma polynomial_power_four_bound (t : ℝ) (ht : 0 ≤ t) (M : ℝ) (hM : 0 ≤ M) :
    (1 + t^M)^4 ≤ 8 * (1 + t^(4 * M)) := by
  have h2M_nn : 0 ≤ 2 * M := by linarith
  have h1 := Arithmetic.rpow_growth_sq_le_two ht hM
  have h2 := Arithmetic.rpow_growth_sq_le_two ht h2M_nn
  have h_4eq : 2 * (2 * M) = 4 * M := by ring
  rw [h_4eq] at h2
  have hp1 : 0 ≤ (1 + t^M)^2 := sq_nonneg _
  have hp2 : 0 ≤ 2 * (1 + t^(2*M)) := by linarith [Real.rpow_nonneg ht (2*M)]
  calc (1 + t^M)^4
      = ((1 + t^M)^2)^2 := by ring
    _ ≤ (2 * (1 + t^(2 * M)))^2 := pow_le_pow_left₀ hp1 h1 2
    _ = 4 * (1 + t^(2 * M))^2 := by ring
    _ ≤ 4 * (2 * (1 + t^(4 * M))) := by linarith [Real.rpow_nonneg ht (4*M), sq_nonneg (1 + t^(2*M))]
    _ = 8 * (1 + t^(4 * M)) := by ring

/-- Polynomial product bound: for `mᵢ ≤ M` and `1 ≤ M`,
`(1 + z^m₁)(1 + z^m₂)(1 + z^m₃)(1 + z) ≤ 16 (1 + z^M)^4`. -/
lemma prod_one_add_le_sixteen_rpow {z m1 m2 m3 M : ℝ} (hz : 0 ≤ z)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (_hM : 0 ≤ M)
    (h_m1 : m1 ≤ M) (h_m2 : m2 ≤ M) (h_m3 : m3 ≤ M) (h_1 : 1 ≤ M) :
    (1 + z^m1) * (1 + z^m2) * (1 + z^m3) * (1 + z) ≤ 16 * (1 + z^M)^4 := by
  have h_B_nn : 0 ≤ z^M := Real.rpow_nonneg hz M
  have h1 : (1 + z^m1) ≤ 2 * (1 + z^M) := by
    have h_A_bound : z^m1 ≤ z^M + 1 := rpow_le_rpow_add_one z m1 M hz hm1 h_m1
    linarith [h_A_bound, h_B_nn]
  have h2 : (1 + z^m2) ≤ 2 * (1 + z^M) := by
    have h_A_bound : z^m2 ≤ z^M + 1 := rpow_le_rpow_add_one z m2 M hz hm2 h_m2
    linarith [h_A_bound, h_B_nn]
  have h3 : (1 + z^m3) ≤ 2 * (1 + z^M) := by
    have h_A_bound : z^m3 ≤ z^M + 1 := rpow_le_rpow_add_one z m3 M hz hm3 h_m3
    linarith [h_A_bound, h_B_nn]
  have h4 : (1 + z) ≤ 2 * (1 + z^M) := by
    have h_A_bound : z ≤ z^M + 1 := by
      have := rpow_le_rpow_add_one z 1 M hz (by norm_num) h_1
      simp only [Real.rpow_one] at this; exact this
    linarith [h_A_bound, h_B_nn]
  calc (1 + z^m1) * (1 + z^m2) * (1 + z^m3) * (1 + z)
      ≤ (2 * (1 + z^M)) * (1 + z^m2) * (1 + z^m3) * (1 + z) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (2 * (1 + z^M)) * (2 * (1 + z^M)) * (1 + z^m3) * (1 + z) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (2 * (1 + z^M)) * (2 * (1 + z^M)) * (2 * (1 + z^M)) * (1 + z) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (2 * (1 + z^M)) * (2 * (1 + z^M)) * (2 * (1 + z^M)) * (2 * (1 + z^M)) := by
        apply mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 16 * (1 + z^M)^4 := by ring

/-- `c * a ≤ c * b` when `a ≤ b` and `0 ≤ c`. -/
lemma mul_assoc_le_mul_assoc {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc

/-- `4 t^m t^n = 4 t^{m+n}` for `t ≥ 1`. -/
lemma four_mul_rpow_mul_le {t m n : ℝ} (ht : 1 ≤ t) :
    4 * t^m * t^n = 4 * t^(m + n) := by
  rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < t)]

/-- `t ≤ 1 + t`. -/
lemma le_one_add_self (t : ℝ) : t ≤ 1 + t := by linarith
end Gaussian
