import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic for Hermite growth bounds

Elementary power and exponential inequalities used to bound Hermite polynomials: monotonicity of
`x^n`, products of factors `1 + |z|^a`, the maximum of `t^s * exp(-a*t)` over `t ≥ 0`, and
domination of `|z|^m` and `1 + |z|^m` by `exp(z²/4)`.
-/

namespace Gaussian
/-- For `x ≥ 1` and natural `a ≤ b`, `x^a ≤ x^b`. -/
lemma rpow_natCast_mono {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  rw [← Real.rpow_natCast x a, ← Real.rpow_natCast x b]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.cast_le.mpr hab)

/-- For `0 ≤ x ≤ 1`, `x^n ≤ 1`. -/
lemma rpow_natCast_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    x ^ n ≤ 1 := by
  rw [← Real.rpow_natCast x n]
  exact Real.rpow_le_one hx0 hx1 (Nat.cast_nonneg n)

/-- `|z|^a ≤ 1 + |z|^b` when `a ≤ b`. -/
lemma rpow_natCast_le_one_add {z : ℝ} {a b : ℕ} (hab : a ≤ b) :
    |z| ^ a ≤ 1 + |z| ^ b := by
  by_cases hz : |z| ≤ 1
  · calc |z| ^ a ≤ 1 := rpow_natCast_le_one (abs_nonneg _) hz a
      _ ≤ 1 + |z| ^ b := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  · push Not at hz
    calc |z| ^ a ≤ |z| ^ b := rpow_natCast_mono hz.le hab
      _ ≤ 1 + |z| ^ b := le_add_of_nonneg_left (by norm_num)

/-- `(1 + |z|^a)(1 + |z|^b) ≤ 4(1 + |z|^(a+b))`. -/
lemma one_add_rpow_mul_le_four {z : ℝ} (a b : ℕ) :
    (1 + |z| ^ a) * (1 + |z| ^ b) ≤ 4 * (1 + |z| ^ (a + b)) := by
  have ha : 0 ≤ |z| ^ a := pow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ |z| ^ b := pow_nonneg (abs_nonneg _) _
  have hab : 0 ≤ |z| ^ (a + b) := pow_nonneg (abs_nonneg _) _
  have h_rpow_add : |z| ^ a * |z| ^ b = |z| ^ (a + b) := by rw [← pow_add]
  -- Each of |z|^a and |z|^b is ≤ 1 + |z|^(a+b)
  have ha_le : |z| ^ a ≤ 1 + |z| ^ (a + b) := rpow_natCast_le_one_add (Nat.le_add_right a b)
  have hb_le : |z| ^ b ≤ 1 + |z| ^ (a + b) := rpow_natCast_le_one_add (Nat.le_add_left b a)
  calc (1 + |z| ^ a) * (1 + |z| ^ b)
      = 1 + |z| ^ a + |z| ^ b + |z| ^ a * |z| ^ b := by ring
    _ = 1 + |z| ^ a + |z| ^ b + |z| ^ (a + b) := by rw [h_rpow_add]
    _ ≤ 1 + (1 + |z| ^ (a + b)) + (1 + |z| ^ (a + b)) + |z| ^ (a + b) := by linarith
    _ = 3 + 3 * |z| ^ (a + b) := by ring
    _ ≤ 4 * (1 + |z| ^ (a + b)) := by linarith

/-- For `s > 0` and `u > 0`, `u^s * exp(-s*u) ≤ exp(-s)` (the maximum is at `u = 1`), because
`log u - u ≤ -1`. -/
lemma rpow_mul_exp_neg_le {s : ℝ} (hs : 0 < s) {u : ℝ} (hu : 0 < u) :
    u ^ s * Real.exp (-s * u) ≤ Real.exp (-s) := by
  -- u^s * exp(-s*u) = exp(s*(log(u) - u)) ≤ exp(-s) since log(u) - u ≤ -1
  have h1 : Real.log u - u ≤ -1 := by
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    linarith
  calc u ^ s * Real.exp (-s * u)
      = Real.exp (s * Real.log u) * Real.exp (-s * u) := by
        rw [Real.rpow_def_of_pos hu, mul_comm s]
    _ = Real.exp (s * Real.log u + (-s * u)) := by rw [← Real.exp_add]
    _ = Real.exp (s * (Real.log u - u)) := by ring_nf
    _ ≤ Real.exp (s * (-1)) := by
        apply Real.exp_le_exp_of_le
        apply mul_le_mul_of_nonneg_left h1 hs.le
    _ = Real.exp (-s) := by ring_nf

/-- For `s, a > 0` and `t ≥ 0`, `t^s * exp(-a*t) ≤ (s/a)^s * exp(-s)`; the right side, equal to
`(s/(a e))^s`, is the maximum, attained at `t = s/a`. The proof substitutes `u = a t / s` in
`rpow_mul_exp_neg_le`. -/
lemma rpow_mul_exp_neg_mul_le_sup (s a : ℝ) (hs : 0 < s) (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    t ^ s * Real.exp (-a * t) ≤ (s / a) ^ s * Real.exp (-s) := by
  by_cases ht0 : t = 0
  · simp only [ht0, Real.zero_rpow hs.ne', zero_mul]
    positivity
  · have ht_pos : 0 < t := ht.lt_of_ne' ht0
    -- Substitution: let u = a*t/s, then t = s*u/a
    have hu : 0 < a * t / s := by positivity
    have h_sub := rpow_mul_exp_neg_le hs hu
    -- t^s * exp(-a*t) = (s/a)^s * (a*t/s)^s * exp(-s * (a*t/s))
    have hts : t ^ s = (s / a) ^ s * (a * t / s) ^ s := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ s / a) (by positivity : 0 ≤ a * t / s)]
      congr 1
      field_simp
    have hexp : Real.exp (-a * t) = Real.exp (-s * (a * t / s)) := by
      congr 1
      field_simp
    rw [hts, hexp, mul_assoc]
    apply mul_le_mul_of_nonneg_left h_sub (Real.rpow_nonneg (by positivity) s)


/-- For `m ≥ 0` there is `K > 0` with `|z|^m ≤ K * exp(z²/4)` for all real `z`. -/
lemma rpow_le_const_mul_exp_sq {m : ℝ} (hm : 0 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, |z| ^ m ≤ K * Real.exp (z ^ 2 / 4) := by
  by_cases hm0 : m = 0
  · use 1, one_pos
    intro z
    simp only [hm0, Real.rpow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  · have hm_pos : 0 < m := hm.lt_of_ne' hm0
    -- K = (2m)^(m/2) * e^(-m/2) + 1, from (z²)^(m/2) * exp(-z²/4) ≤ (2m)^(m/2) * exp(-m/2)
    use (2 * m) ^ (m / 2) * Real.exp (-(m / 2)) + 1
    constructor
    · positivity
    · intro z
      -- |z|^m = (|z|²)^(m/2) = (z²)^(m/2)
      have habs_nonneg : 0 ≤ |z| := abs_nonneg z
      have hsq : |z| ^ m = (z ^ 2) ^ (m / 2) := by
        have h1 : |z| ^ m = (|z| ^ 2) ^ (m / 2) := by
          have hm_eq : m = 2 * (m / 2) := by field_simp
          rw [hm_eq, Real.rpow_mul habs_nonneg 2 (m / 2)]
          congr 1
          · exact Real.rpow_natCast |z| 2
          · field_simp
        rw [h1, sq_abs]
      rw [hsq]
      have hzsq : 0 ≤ z ^ 2 := sq_nonneg _
      have hexp_pos : 0 < Real.exp (z ^ 2 / 4) := Real.exp_pos _
      -- Apply the supremum bound with s = m/2, a = 1/4
      have hbound := rpow_mul_exp_neg_mul_le_sup (m / 2) (1 / 4) (by linarith) (by linarith) (z ^ 2) hzsq
      -- Simplify: (m/2) / (1/4) = 2m, so bound is (2m)^(m/2) * exp(-m/2)
      have hsimpl : m / 2 / (1 / 4) = 2 * m := by field_simp; ring
      rw [hsimpl] at hbound
      have hbound2 : (z ^ 2) ^ (m / 2) * Real.exp (-(1 / 4) * z ^ 2) ≤
          (2 * m) ^ (m / 2) * Real.exp (-(m / 2)) := by
        convert hbound using 2
      -- Multiply by exp(z²/4)
      have hkey : (z ^ 2) ^ (m / 2) ≤
          (2 * m) ^ (m / 2) * Real.exp (-(m / 2)) * Real.exp (z ^ 2 / 4) := by
        have heq : (z ^ 2) ^ (m / 2) =
            (z ^ 2) ^ (m / 2) * Real.exp (-(1 / 4) * z ^ 2) * Real.exp (z ^ 2 / 4) := by
          rw [mul_assoc, ← Real.exp_add]
          simp only [neg_mul, one_div]
          ring_nf
          simp only [Real.exp_zero, mul_one]
        rw [heq]
        apply mul_le_mul_of_nonneg_right hbound2 (Real.exp_pos _).le
      calc (z ^ 2) ^ (m / 2)
          ≤ (2 * m) ^ (m / 2) * Real.exp (-(m / 2)) * Real.exp (z ^ 2 / 4) := hkey
        _ ≤ ((2 * m) ^ (m / 2) * Real.exp (-(m / 2)) + 1) * Real.exp (z ^ 2 / 4) := by
            have hpos1 : 0 ≤ (2 * m) ^ (m / 2) * Real.exp (-(m / 2)) := by positivity
            have hpos2 : 0 < Real.exp (z ^ 2 / 4) := Real.exp_pos _
            nlinarith

/-- For `m ≥ 0` there is `K > 0` with `1 + |z|^m ≤ K * (1 + |z|²) * exp(z²/4)` for all real
`z`. -/
lemma rpow_le_quadratic_mul_exp_sq {m : ℝ} (hm : 0 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 1 + |z| ^ m ≤ K * (1 + |z| ^ 2) * Real.exp (z ^ 2 / 4) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := rpow_le_const_mul_exp_sq hm
  use K₁ + 1
  constructor
  · linarith
  · intro z
    have h_quad : 1 ≤ 1 + |z| ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h_exp : 1 ≤ Real.exp (z ^ 2 / 4) := Real.one_le_exp (by positivity)
    have h_prod : 1 ≤ (1 + |z| ^ 2) * Real.exp (z ^ 2 / 4) := by nlinarith
    have h_exp_pos : 0 < Real.exp (z ^ 2 / 4) := Real.exp_pos _
    calc 1 + |z| ^ m
        ≤ 1 + K₁ * Real.exp (z ^ 2 / 4) := by linarith [hK₁ z]
      _ ≤ (1 + |z| ^ 2) * Real.exp (z ^ 2 / 4) + K₁ * Real.exp (z ^ 2 / 4) := by nlinarith
      _ = (1 + |z| ^ 2 + K₁) * Real.exp (z ^ 2 / 4) := by ring
      _ ≤ (K₁ + 1) * (1 + |z| ^ 2) * Real.exp (z ^ 2 / 4) := by
          -- 1 + |z|² + K₁ ≤ (K₁ + 1)(1 + |z|²) since K₁|z|² ≥ 0
          have h_pos : 0 < Real.exp (z ^ 2 / 4) := Real.exp_pos _
          have h_sq : 0 ≤ |z| ^ 2 := sq_nonneg _
          have h_K₁_nonneg : 0 ≤ K₁ := hK₁_pos.le
          have h_key : 1 + |z| ^ 2 + K₁ ≤ (K₁ + 1) * (1 + |z| ^ 2) := by nlinarith
          calc (1 + |z| ^ 2 + K₁) * Real.exp (z ^ 2 / 4)
              ≤ (K₁ + 1) * (1 + |z| ^ 2) * Real.exp (z ^ 2 / 4) := by
                apply mul_le_mul_of_nonneg_right h_key h_pos.le
end Gaussian
