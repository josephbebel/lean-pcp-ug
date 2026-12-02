import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Gaussian.IBP.PolyGrowth.Helpers

/-! # Elementary inequalities for polynomial growth bounds

Elementary real inequalities for the polynomial growth bounds in the Gaussian
integration-by-parts (IBP) proofs: case analysis on `|z| ≤ 1` versus `|z| > 1`, and expansions of
products of `1 + ·` factors.
-/

open Real

namespace Gaussian

/-- `1 + |z| ≤ 2 * (1 + |z|²)` for any `z`. -/
lemma one_add_abs_le_two_mul_one_add_sq (z : ℝ) : 1 + |z| ≤ 2 * (1 + |z|^2) := by
  have hz : 0 ≤ |z| := abs_nonneg z
  by_cases hz1 : |z| ≤ 1
  · -- |z| ≤ 1: 1 + |z| ≤ 2 ≤ 2 * (1 + |z|²)
    have h1 : 1 + |z| ≤ 2 := by linarith
    have h2 : (2 : ℝ) ≤ 2 * (1 + |z|^2) := by nlinarith [sq_nonneg |z|]
    exact le_trans h1 h2
  · -- |z| > 1: 1 + |z| ≤ 2|z| ≤ 2|z|² ≤ 2(1 + |z|²)
    push Not at hz1
    have h1 : 1 + |z| ≤ 2 * |z| := by linarith
    have h2 : |z| ≤ |z|^2 := by
      have h_eq : |z|^2 = |z| * |z| := sq |z|
      rw [h_eq]
      exact le_mul_of_one_le_right hz hz1.le
    have h3 : 2 * |z| ≤ 2 * |z|^2 := by nlinarith
    have h4 : 2 * |z|^2 ≤ 2 * (1 + |z|^2) := by nlinarith
    exact le_trans (le_trans h1 h3) h4

/-- Degree downgrade when `m ≤ 2` and `|z| ≥ 1`: `|z|^m ≤ |z|^2`. -/
lemma rpow_le_sq_of_le_two {m : ℝ} (hm_le : m ≤ 2) (z : ℝ) (hz : 1 ≤ |z|) :
    |z|^m ≤ |z|^2 := by
  have h := rpow_le_rpow_of_exponent_le hz hm_le
  rwa [rpow_two] at h

/-- Product bound: `1 + 2^m * (a + b) ≤ (1 + 2^m) * (1 + a + b)` for `a, b ≥ 0`. -/
lemma one_add_two_rpow_mul_sum_le_one_add_two_rpow_mul (m a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + (2 : ℝ)^m * (a + b) ≤ (1 + (2 : ℝ)^m) * (1 + a + b) := by
  have h2m_nn : 0 ≤ (2 : ℝ)^m := rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m
  have h_expand : (1 + (2 : ℝ)^m) * (1 + a + b) =
      1 + a + b + (2 : ℝ)^m + (2 : ℝ)^m * a + (2 : ℝ)^m * b := by ring
  rw [h_expand]
  nlinarith [h2m_nn, ha, hb]

/-- Product bound: `(1 + c) * (1 + a + b) ≤ (1 + c) * (1 + a) * (1 + b)` for `a, b, c ≥ 0`. -/
lemma one_add_mul_one_add_add_le_prod (c a b : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + c) * (1 + a + b) ≤ (1 + c) * (1 + a) * (1 + b) := by
  have h1 : (1 + c) * (1 + a) * (1 + b) = (1 + c) * (1 + a + b + a * b) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1 + c)
  linarith [mul_nonneg ha hb]

/-- `1 + a + b ≤ (1 + a) * (1 + b)` for `a, b ≥ 0`. -/
lemma one_add_add_le_one_add_mul_one_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + a + b ≤ (1 + a) * (1 + b) := by
  have h1 : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
  rw [h1]
  linarith [mul_nonneg ha hb]

/-- Step bound for gradient integrability: `1 + |t|^m ≤ 2 * (1 + |t|^k)` when
`|t|^m ≤ 1 + |t|^k`. -/
lemma one_add_rpow_le_two_mul_one_add_pow {t : ℝ} {m : ℝ} {k : ℕ}
    (h : |t|^m ≤ 1 + |t|^k) : 1 + |t|^m ≤ 2 * (1 + |t|^k) := by
  have htk_nn : 0 ≤ |t|^k := pow_nonneg (abs_nonneg _) k
  linarith

/-- Section growth step: `C (1 + c (w + t)) ≤ C (1 + c)(1 + w)(1 + t)` for nonnegative
`C, c, w, t` (here `c` is `h2m`). -/
lemma section_growth_combine {C h2m w t : ℝ}
    (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m) (hw_nn : 0 ≤ w) (ht_nn : 0 ≤ t) :
    C * (1 + h2m * (w + t)) ≤ C * (1 + h2m) * (1 + w) * (1 + t) := by
  have hstep1 : 1 + h2m * (w + t) ≤ (1 + h2m) * (1 + w + t) := by
    have h_expand : (1 + h2m) * (1 + w + t) = 1 + w + t + h2m + h2m * w + h2m * t := by ring
    rw [h_expand]; nlinarith [h2m_nn, hw_nn, ht_nn]
  have hstep2 : (1 + h2m) * (1 + w + t) ≤ (1 + h2m) * (1 + w) * (1 + t) := by
    apply one_add_mul_one_add_add_le_prod h2m w t h2m_nn hw_nn ht_nn
  calc C * (1 + h2m * (w + t))
      ≤ C * ((1 + h2m) * (1 + w + t)) := by apply mul_le_mul_of_nonneg_left hstep1 hC
    _ ≤ C * ((1 + h2m) * (1 + w) * (1 + t)) := by apply mul_le_mul_of_nonneg_left hstep2 hC
    _ = C * (1 + h2m) * (1 + w) * (1 + t) := by ring

/-- The bound of `section_growth_combine`, with the right side multiplied by a factor `≥ 1`
(the exponential weight in the 1D IBP growth hypothesis). -/
lemma section_growth_bound_1d {C h2m w t exp_val : ℝ}
    (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m) (hw_nn : 0 ≤ w) (ht_nn : 0 ≤ t)
    (h_exp : 1 ≤ exp_val) :
    C * (1 + h2m * (w + t)) ≤ C * (1 + h2m) * (1 + w) * (1 + t) * exp_val := by
  have h1 := section_growth_combine hC h2m_nn hw_nn ht_nn
  have h_prod_nn : 0 ≤ C * (1 + h2m) * (1 + w) * (1 + t) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)) (by linarith)
  nlinarith

/-- `2^m ≥ 1` for `m ≥ 0`. -/
lemma two_rpow_ge_one {m : ℝ} (hm : 0 ≤ m) : (2 : ℝ)^m ≥ 1 :=
  one_le_rpow (by norm_num) hm

/-- The expansion identity for the final growth bound:
    `2^m * (1 + w) * (1 + t) = 2^m + 2^m * w + 2^m * t + 2^m * w * t`. -/
lemma two_rpow_prod_expand (m w t : ℝ) :
    (2 : ℝ)^m * (1 + w) * (1 + t) =
    (2 : ℝ)^m + (2 : ℝ)^m * w + (2 : ℝ)^m * t + (2 : ℝ)^m * w * t := by ring

/-- An inequality for section growth: for `m, w, t ≥ 0`,
    `1 + 2^m * w + 2^m * t ≤ 2^m + 2^m * w + 2^m * t + 2^m * w * t`. -/
lemma section_growth_key_ineq {m w t : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    1 + (2 : ℝ)^m * w + (2 : ℝ)^m * t ≤
    (2 : ℝ)^m + (2 : ℝ)^m * w + (2 : ℝ)^m * t + (2 : ℝ)^m * w * t := by
  have h2m_ge_1 : (2 : ℝ)^m ≥ 1 := two_rpow_ge_one hm
  have h2m_nn : 0 ≤ (2 : ℝ)^m := rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m
  have h_prod_nn : 0 ≤ w * t := mul_nonneg hw ht
  have h1 : 1 ≤ (2 : ℝ)^m + (2 : ℝ)^m * w * t := by
    calc 1 ≤ (2 : ℝ)^m := h2m_ge_1
      _ ≤ (2 : ℝ)^m + (2 : ℝ)^m * w * t := by linarith [mul_nonneg h2m_nn h_prod_nn]
  linarith

end Gaussian
