import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial growth bounds

Elementary inequalities for products and powers of terms of the form `1 + t^m` (`t ≥ 0`, real
exponents), used throughout the Bakry–Ledoux development to prove integrability and polynomial
growth bounds under the Gaussian measure. The file also contains simple bounds on constants
(`C² ≤ (C + 1)²` and the like, over `ℝ` and for natural numbers cast to `ℝ`) and the transfer
`1 + x^m ≤ (c + 1)^m (1 + z^m)` for `0 ≤ x ≤ c z`.

## Main results

* `one_add_rpow_sq_le` - `(1 + t^m)² ≤ 2(1 + t^(2m))`
* `one_add_rpow_fourth_le` - `(1 + t^M)⁴ ≤ 8(1 + t^(4M))`
* `one_add_rpow_prod_le` - `(1 + t^m₁)(1 + t^m₂) ≤ 4(1 + t^(m₁+m₂))`
* `one_add_rpow_prod_le_eight_mul` - `(1 + t^m₁)(1 + t^m₂) ≤ 8(1 + t^M)` when `m₁ + m₂ ≤ M`
* `one_add_rpow_triple_le_sixteen_mul` - `(1 + t^m₁)(1 + t^m₂)(1 + t) ≤ 16(1 + t^M)` when
  `m₁ + m₂ + 1 ≤ M`
-/

namespace Gaussian

open Real

/-! ### Basic rpow inequalities -/

/-- For z ≥ 0 and m ≤ M with m ≥ 0, we have z^m ≤ z^M + 1. -/
lemma rpow_le_rpow_add_one (z m M : ℝ) (hz : 0 ≤ z) (hm : 0 ≤ m) (hM : m ≤ M) :
    z^m ≤ z^M + 1 := by
  by_cases hz1 : z ≤ 1
  · have h1 : z^m ≤ 1 := Real.rpow_le_one hz hz1 hm
    linarith [Real.rpow_nonneg hz M]
  · push Not at hz1
    have h1 : z^m ≤ z^M := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz1) hM
    linarith

/-- When t ≤ 1, 0 ≤ t, 0 ≤ m, we have t^m ≤ 1 -/
lemma rpow_le_one_of_le_one {t m : ℝ} (ht_nn : 0 ≤ t) (ht : t ≤ 1) (hm : 0 ≤ m) :
    t^m ≤ 1 := Real.rpow_le_one ht_nn ht hm

/-- For `1 ≤ t` and `m ≤ M`, we have `t^m ≤ t^M`. -/
lemma rpow_le_rpow_of_exponent_le' {t m M : ℝ} (ht : 1 ≤ t) (hm : m ≤ M) :
    t^m ≤ t^M := Real.rpow_le_rpow_of_exponent_le ht hm

/-- When t ≥ 1 and m ≥ 0, we have 1 + t^m ≤ 2 * t^m -/
lemma one_add_le_two_mul_rpow {t m : ℝ} (ht : 1 ≤ t) (hm : 0 ≤ m) :
    1 + t^m ≤ 2 * t^m := by
  have h1 : 1 ≤ t^m := Real.one_le_rpow ht hm
  linarith

/-- 1 ≤ 1 + t^m when t ≥ 0 and m ≥ 0 -/
lemma one_le_one_add_rpow' {t m : ℝ} (ht : 0 ≤ t) (_hm : 0 ≤ m) : 1 ≤ 1 + t^m := by
  have h := Real.rpow_nonneg ht m; linarith

/-- 0 ≤ 1 + t^M for nonnegative t -/
lemma rpow_nonneg_add_one (t M : ℝ) (ht : 0 ≤ t) : 0 ≤ 1 + t^M :=
  add_nonneg one_pos.le (Real.rpow_nonneg ht M)

/-! ### Squared polynomial bounds -/

/-- `(1 + z^m)² ≤ 2(1 + z^(2m))` for `z ≥ 0` and `m ≥ 0`. -/
lemma one_add_rpow_sq_le {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) :
    (1 + z^m)^2 ≤ 2 * (1 + z^(2*m)) := by
  have h_ta_nn : 0 ≤ z^m := Real.rpow_nonneg hz m
  have h_rpow_sq : (z^m)^2 = z^(2*m) := by
    rw [sq, show (2:ℝ) * m = m + m by ring]
    by_cases hz' : 0 < z
    · rw [Real.rpow_add hz']
    · push Not at hz'
      have hz_zero : z = 0 := le_antisymm hz' hz
      by_cases hm0 : m = 0
      · simp [hz_zero, hm0]
      · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
        simp [hz_zero, Real.zero_rpow (ne_of_gt hm_pos),
            Real.zero_rpow (ne_of_gt (by linarith : (0:ℝ) < m + m))]
  have h_key : (z^m - 1)^2 ≥ 0 := sq_nonneg _
  have h_expand : (z^m - 1)^2 = (z^m)^2 - 2 * z^m + 1 := by ring
  have h_ineq : 2 * z^m ≤ 1 + (z^m)^2 := by linarith [h_key, h_expand]
  calc (1 + z^m)^2 = 1 + 2 * z^m + (z^m)^2 := by ring
    _ ≤ 1 + (1 + (z^m)^2) + (z^m)^2 := by linarith [h_ineq]
    _ = 2 + 2 * (z^m)^2 := by ring
    _ = 2 * (1 + (z^m)^2) := by ring
    _ = 2 * (1 + z^(2*m)) := by rw [h_rpow_sq]

/-- When 0 ≤ t, 0 ≤ m, we have 2 * t^m ≤ 1 + t^(2*m) -/
lemma two_mul_rpow_le_one_add_double {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    2 * t^m ≤ 1 + t^(2 * m) := by
  have h_sq : (t^m - 1)^2 ≥ 0 := sq_nonneg _
  have h_rpow_sq : (t^m)^2 = t^(2 * m) := by
    rw [sq, show (2:ℝ) * m = m + m by ring]
    by_cases ht' : 0 < t
    · rw [Real.rpow_add ht']
    · push Not at ht'
      have ht_zero : t = 0 := le_antisymm ht' ht
      by_cases hm0 : m = 0
      · simp [ht_zero, hm0]
      · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
        simp [ht_zero, Real.zero_rpow (ne_of_gt hm_pos),
            Real.zero_rpow (ne_of_gt (by linarith : (0:ℝ) < m + m))]
  have h_expand : (t^m - 1)^2 = (t^m)^2 - 2 * t^m + 1 := by ring
  linarith [h_sq, h_expand, h_rpow_sq]

/-! ### Fourth power bounds -/

/-- Polynomial growth bound: (1 + z^M)^4 ≤ 8(1 + z^(4M)) -/
lemma one_add_rpow_fourth_le {z M : ℝ} (hz : 0 ≤ z) (hM : 0 ≤ M) :
    (1 + z^M)^4 ≤ 8 * (1 + z^(4 * M)) := by
  have h2M_nn : 0 ≤ 2 * M := by linarith
  calc (1 + z^M)^4
      = ((1 + z^M)^2)^2 := by ring
    _ ≤ (2 * (1 + z^(2 * M)))^2 := by
        have := one_add_rpow_sq_le hz hM
        nlinarith [Real.rpow_nonneg hz (2 * M)]
    _ = 4 * (1 + z^(2 * M))^2 := by ring
    _ ≤ 4 * (2 * (1 + z^(4 * M))) := by
        have := one_add_rpow_sq_le hz h2M_nn
        have h_4eq : 2 * (2 * M) = 4 * M := by ring
        rw [h_4eq] at this
        exact mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 4)
    _ = 8 * (1 + z^(4 * M)) := by ring

/-! ### Product bounds -/

/-- When a, b ≥ 1, we have (1 + a)(1 + b) ≤ 4ab -/
lemma one_add_prod_le_four_mul_prod {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (1 + a) * (1 + b) ≤ 4 * a * b := by
  have h1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have h2 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h3 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  calc (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
    _ ≤ a * b + a * b + a * b + a * b := by linarith
    _ = 4 * a * b := by ring

/-- `(1 + a)(1 + b) ≤ 4` when `0 ≤ a, b ≤ 1`. -/
lemma one_add_mul_one_add_le_four (a b : ℝ) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 + a) * (1 + b) ≤ 4 := by
  have h1 : 1 + a ≤ 2 := by linarith
  have h2 : 1 + b ≤ 2 := by linarith
  have h3 : 0 ≤ 1 + a := by linarith
  have h4 : 0 ≤ 1 + b := by linarith
  calc (1 + a) * (1 + b) ≤ 2 * 2 := mul_le_mul h1 h2 h4 (by linarith)
    _ = 4 := by ring

/-- `(1 + a)(1 + b)(1 + c) ≤ 8` when `0 ≤ a, b, c ≤ 1`. -/
lemma one_add_mul_triple_le_eight (a b c : ℝ) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (1 + a) * (1 + b) * (1 + c) ≤ 8 := by
  have h1 : (1 + a) * (1 + b) ≤ 4 := one_add_mul_one_add_le_four a b ha1 hb1 ha hb
  have h2 : 1 + c ≤ 2 := by linarith
  have h3 : 0 ≤ (1 + a) * (1 + b) := by positivity
  have h4 : 0 ≤ 1 + c := by linarith
  calc (1 + a) * (1 + b) * (1 + c) ≤ 4 * 2 := mul_le_mul h1 h2 h4 (by linarith)
    _ = 8 := by ring

/-- Product of polynomial terms: (1 + t^m₁)(1 + t^m₂) ≤ 4(1 + t^(m₁+m₂)) -/
lemma one_add_rpow_prod_le {t m₁ m₂ : ℝ} (ht : 0 ≤ t) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    (1 + t^m₁) * (1 + t^m₂) ≤ 4 * (1 + t^(m₁ + m₂)) := by
  by_cases hz : t ≤ 1
  · have h1 : t^m₁ ≤ 1 := rpow_le_one_of_le_one ht hz hm₁
    have h2 : t^m₂ ≤ 1 := rpow_le_one_of_le_one ht hz hm₂
    have hprod : (1 + t^m₁) * (1 + t^m₂) ≤ 4 :=
      one_add_mul_one_add_le_four _ _ h1 h2 (Real.rpow_nonneg ht _) (Real.rpow_nonneg ht _)
    have hone_le : 1 ≤ 1 + t^(m₁ + m₂) := by linarith [Real.rpow_nonneg ht (m₁ + m₂)]
    calc (1 + t^m₁) * (1 + t^m₂) ≤ 4 := hprod
      _ = 4 * 1 := by ring
      _ ≤ 4 * (1 + t^(m₁ + m₂)) := mul_le_mul_of_nonneg_left hone_le (by norm_num)
  · push Not at hz
    have hz1 : 1 ≤ t := le_of_lt hz
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos hz1
    have hrpow1 : 1 ≤ t^m₁ := Real.one_le_rpow hz1 hm₁
    have hrpow2 : 1 ≤ t^m₂ := Real.one_le_rpow hz1 hm₂
    have hprod : (1 + t^m₁) * (1 + t^m₂) ≤ 4 * t^m₁ * t^m₂ :=
      one_add_prod_le_four_mul_prod hrpow1 hrpow2
    have hrpow_add : t^m₁ * t^m₂ = t^(m₁ + m₂) := (Real.rpow_add ht_pos m₁ m₂).symm
    have hpos : 0 ≤ 1 + t^(m₁ + m₂) := rpow_nonneg_add_one _ _ ht
    calc (1 + t^m₁) * (1 + t^m₂)
        ≤ 4 * t^m₁ * t^m₂ := hprod
      _ = 4 * (t^m₁ * t^m₂) := by ring
      _ = 4 * t^(m₁ + m₂) := by rw [hrpow_add]
      _ ≤ 4 * (1 + t^(m₁ + m₂)) := by linarith

/-- When 0 ≤ t and 0 ≤ m₁, m₂ with m₁ + m₂ ≤ M, we have
    (1 + t^m₁)(1 + t^m₂) ≤ 8(1 + t^M) -/
lemma one_add_rpow_prod_le_eight_mul {t m₁ m₂ M : ℝ}
    (ht : 0 ≤ t) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (_hM : 0 ≤ M) (hle : m₁ + m₂ ≤ M) :
    (1 + t^m₁) * (1 + t^m₂) ≤ 8 * (1 + t^M) := by
  by_cases hz : t ≤ 1
  · have h1 : t^m₁ ≤ 1 := rpow_le_one_of_le_one ht hz hm₁
    have h2 : t^m₂ ≤ 1 := rpow_le_one_of_le_one ht hz hm₂
    have hprod : (1 + t^m₁) * (1 + t^m₂) ≤ 4 :=
      one_add_mul_one_add_le_four _ _ h1 h2
        (Real.rpow_nonneg ht _) (Real.rpow_nonneg ht _)
    have hpos : 0 ≤ 1 + t^M := rpow_nonneg_add_one _ _ ht
    calc (1 + t^m₁) * (1 + t^m₂) ≤ 4 := hprod
      _ ≤ 8 * 1 := by norm_num
      _ ≤ 8 * (1 + t^M) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 8)
          linarith [hpos, Real.rpow_nonneg ht M]
  · push Not at hz
    have hz1 : 1 ≤ t := le_of_lt hz
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos hz1
    have hrpow1 : 1 ≤ t^m₁ := Real.one_le_rpow hz1 hm₁
    have hrpow2 : 1 ≤ t^m₂ := Real.one_le_rpow hz1 hm₂
    have hprod : (1 + t^m₁) * (1 + t^m₂) ≤ 4 * t^m₁ * t^m₂ :=
      one_add_prod_le_four_mul_prod hrpow1 hrpow2
    have hrpow_add : t^m₁ * t^m₂ = t^(m₁ + m₂) := (Real.rpow_add ht_pos m₁ m₂).symm
    have h_exp : t^(m₁ + m₂) ≤ t^M := rpow_le_rpow_of_exponent_le' hz1 hle
    have hpos : 0 ≤ 1 + t^M := rpow_nonneg_add_one _ _ ht
    calc (1 + t^m₁) * (1 + t^m₂)
        ≤ 4 * t^m₁ * t^m₂ := hprod
      _ = 4 * (t^m₁ * t^m₂) := by ring
      _ = 4 * t^(m₁ + m₂) := by rw [hrpow_add]
      _ ≤ 4 * t^M := mul_le_mul_of_nonneg_left h_exp (by norm_num)
      _ ≤ 4 * (1 + t^M) := by linarith [hpos]
      _ ≤ 8 * (1 + t^M) := by linarith [hpos]

/-- When 0 ≤ t and 0 ≤ m₁, m₂ with m₁ + m₂ + 1 ≤ M, we have
    (1 + t^m₁)(1 + t^m₂)(1 + t) ≤ 16(1 + t^M) -/
lemma one_add_rpow_triple_le_sixteen_mul {t m₁ m₂ M : ℝ}
    (ht : 0 ≤ t) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (_hM : 0 ≤ M) (hle : m₁ + m₂ + 1 ≤ M) :
    (1 + t^m₁) * (1 + t^m₂) * (1 + t) ≤ 16 * (1 + t^M) := by
  by_cases hz : t ≤ 1
  · have h1 : t^m₁ ≤ 1 := rpow_le_one_of_le_one ht hz hm₁
    have h2 : t^m₂ ≤ 1 := rpow_le_one_of_le_one ht hz hm₂
    have hprod : (1 + t^m₁) * (1 + t^m₂) * (1 + t) ≤ 8 :=
      one_add_mul_triple_le_eight _ _ _ h1 h2 hz
        (Real.rpow_nonneg ht _) (Real.rpow_nonneg ht _) ht
    have hpos : 0 ≤ 1 + t^M := rpow_nonneg_add_one _ _ ht
    calc (1 + t^m₁) * (1 + t^m₂) * (1 + t) ≤ 8 := hprod
      _ ≤ 16 * 1 := by norm_num
      _ ≤ 16 * (1 + t^M) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 16)
          linarith [hpos, Real.rpow_nonneg ht M]
  · push Not at hz
    have hz1 : 1 ≤ t := le_of_lt hz
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos hz1
    have h1 : 1 + t^m₁ ≤ 2 * t^m₁ := one_add_le_two_mul_rpow hz1 hm₁
    have h2 : 1 + t^m₂ ≤ 2 * t^m₂ := one_add_le_two_mul_rpow hz1 hm₂
    have hz_bound : 1 + t ≤ 2 * t := by
      have := one_add_le_two_mul_rpow hz1 (le_refl (0 : ℝ))
      simp only [Real.rpow_zero] at this; linarith
    have hrpow1 : 1 ≤ t^m₁ := Real.one_le_rpow hz1 hm₁
    have hrpow2 : 1 ≤ t^m₂ := Real.one_le_rpow hz1 hm₂
    have hprod12 : (1 + t^m₁) * (1 + t^m₂) ≤ 4 * t^m₁ * t^m₂ :=
      one_add_prod_le_four_mul_prod hrpow1 hrpow2
    have hprod : (1 + t^m₁) * (1 + t^m₂) * (1 + t) ≤ 4 * t^m₁ * t^m₂ * (2 * t) :=
      mul_le_mul hprod12 hz_bound (by linarith) (by positivity)
    have hrpow_add : t^m₁ * t^m₂ * t = t^(m₁ + m₂ + 1) := by
      have h1 : t^m₁ * t^m₂ = t^(m₁ + m₂) := (Real.rpow_add ht_pos m₁ m₂).symm
      have h2 : t^(m₁ + m₂) * t^(1:ℝ) = t^(m₁ + m₂ + 1) := by
        rw [← Real.rpow_add ht_pos]
      calc t^m₁ * t^m₂ * t = t^(m₁ + m₂) * t := by rw [h1]
        _ = t^(m₁ + m₂) * t^(1:ℝ) := by rw [Real.rpow_one]
        _ = t^(m₁ + m₂ + 1) := h2
    have h_exp : t^(m₁ + m₂ + 1) ≤ t^M := rpow_le_rpow_of_exponent_le' hz1 hle
    have hpos : 0 ≤ 1 + t^M := rpow_nonneg_add_one _ _ ht
    calc (1 + t^m₁) * (1 + t^m₂) * (1 + t)
        ≤ 4 * t^m₁ * t^m₂ * (2 * t) := hprod
      _ = 8 * (t^m₁ * t^m₂ * t) := by ring
      _ = 8 * t^(m₁ + m₂ + 1) := by rw [hrpow_add]
      _ ≤ 8 * t^M := mul_le_mul_of_nonneg_left h_exp (by norm_num)
      _ ≤ 8 * (1 + t^M) := by linarith [hpos]
      _ ≤ 16 * (1 + t^M) := by linarith [hpos]

/-! ### Coefficient bounds -/

lemma sq_le_sq_add_one (C : ℝ) (hC : 0 < C) : C^2 ≤ (C + 1)^2 := by nlinarith

lemma mul_le_mul_add_one (C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    C1 * C2 ≤ (C1 + 1) * (C2 + 1) := by nlinarith

lemma one_le_add_one (C : ℝ) (hC : 0 < C) : 1 ≤ C + 1 := by linarith

lemma one_le_sq_add_one (C : ℝ) (hC : 0 < C) : 1 ≤ (C + 1)^2 := by
  have : 1 ≤ C + 1 := by linarith
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (C + 1) * (C + 1) := mul_le_mul this this (by linarith) (by linarith)
    _ = (C + 1)^2 := by ring

lemma four_le_sq_add_one (C : ℝ) (hC : 1 ≤ C) : 4 ≤ (C + 1)^2 := by
  have h1 : 2 ≤ C + 1 := by linarith
  calc (4 : ℝ) = 2 * 2 := by ring
    _ ≤ (C + 1) * (C + 1) := mul_le_mul h1 h1 (by linarith) (by linarith)
    _ = (C + 1)^2 := by ring

lemma mul_le_sq_mul_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a + 1) * (b + 1) ≤ (a + 1)^2 * (b + 1)^2 := by
  have h1 : 1 ≤ a + 1 := by linarith
  have h2 : 1 ≤ b + 1 := by linarith
  have h3 : 1 ≤ (a + 1) * (b + 1) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (a + 1) * (b + 1) := mul_le_mul h1 h2 (by linarith) (by linarith)
  calc (a + 1) * (b + 1)
      = 1 * ((a + 1) * (b + 1)) := by ring
    _ ≤ ((a + 1) * (b + 1)) * ((a + 1) * (b + 1)) := by
        apply mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
    _ = (a + 1)^2 * (b + 1)^2 := by ring

/-! ### Natural number specific bounds -/

lemma sq_le_sq_add_one_nat (n : ℕ) : (n : ℝ)^2 ≤ ((n : ℝ) + 1)^2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  exact sq_le_sq' (by linarith) h

lemma two_le_sq_add_one_of_one_le (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) ≤ ((n : ℝ) + 1)^2 := by
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (2 : ℝ) = 2 * 1 := by ring
    _ ≤ ((n : ℝ) + 1) * 1 := by linarith
    _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left
        · linarith
        · linarith
    _ = ((n : ℝ) + 1)^2 := by ring

lemma n_pow_four_le_add_one_pow_four (n : ℕ) : (n : ℝ)^4 ≤ ((n : ℝ) + 1)^4 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  exact pow_le_pow_left₀ hn h 4

lemma one_le_add_one_pow_four (n : ℕ) : (1 : ℝ) ≤ ((n : ℝ) + 1)^4 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  calc (1 : ℝ) = 1^4 := by ring
    _ ≤ ((n : ℝ) + 1)^4 := pow_le_pow_left₀ (by linarith) h 4

lemma n_pow_three_le_add_one_pow_four (n : ℕ) : (n : ℝ)^3 ≤ ((n : ℝ) + 1)^4 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h2 : (n : ℝ)^3 ≤ ((n : ℝ) + 1)^3 := pow_le_pow_left₀ hn h 3
  calc (n : ℝ)^3 ≤ ((n : ℝ) + 1)^3 := h2
    _ = ((n : ℝ) + 1)^3 * 1 := by ring
    _ ≤ ((n : ℝ) + 1)^3 * ((n : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left h1
        positivity
    _ = ((n : ℝ) + 1)^4 := by ring

/-! ### Growth transfer -/

/-- For reals `x, z ≥ 0` with `x ≤ c z` (`c ≥ 0`) and `m ≥ 0`: `1 + x^m ≤ (c + 1)^m (1 + z^m)`. -/
lemma polynomial_growth_transfer {c : ℝ} (hc : 0 ≤ c) (m : ℝ) (hm : 0 ≤ m)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (h_bound : x ≤ c * z) :
    1 + x^m ≤ (c + 1)^m * (1 + z^m) := by
  have h1 : x^m ≤ (c * z)^m := Real.rpow_le_rpow hx h_bound hm
  have h2 : (c * z)^m = c^m * z^m := Real.mul_rpow hc hz
  have h3 : c^m ≤ (c + 1)^m := Real.rpow_le_rpow hc (by linarith : c ≤ c + 1) hm
  calc 1 + x^m ≤ 1 + c^m * z^m := by linarith [h1, h2]
    _ ≤ (c + 1)^m + (c + 1)^m * z^m := by
        have h_one_le : 1 ≤ (c + 1)^m := Real.one_le_rpow (by linarith : 1 ≤ c + 1) hm
        have hz_nn : 0 ≤ z^m := Real.rpow_nonneg hz m
        nlinarith [h3, h_one_le, hz_nn]
    _ = (c + 1)^m * (1 + z^m) := by ring

/-- √n + 1 ≤ n + 1 for n : ℕ -/
lemma sqrt_add_one_le_add_one (n : ℕ) : Real.sqrt n + 1 ≤ n + 1 := by
  have h : Real.sqrt n ≤ n := by
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have h2 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr h1
      have h3 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr h2
      calc Real.sqrt n = Real.sqrt n * 1 := (mul_one _).symm
        _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  linarith

end Gaussian
