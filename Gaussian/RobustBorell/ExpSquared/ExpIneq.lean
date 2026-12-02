import Gaussian.RobustBorell.ExpSquared.Basic

/-!
# Elementary exponential inequalities

Inequalities such as `exp(a + b) ≤ (exp(2a) + exp(2b))/2` and
`exp(t x y) ≤ (exp(t ε x²) + exp(t ε⁻¹ y²))/2`, used in the proof of the exponential-moment bound
(Lemma 6.4 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*).
-/

namespace Gaussian.RobustBorell

open Real

noncomputable section

lemma exp_mul_le_exp_add_sq_div_two (a b : ℝ) :
    Real.exp (a * b) ≤ Real.exp ((a ^ 2 + b ^ 2) / 2) := by
  have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    have h := two_mul_le_add_sq a b
    linarith
  exact Real.exp_le_exp.2 hab

lemma exp_add_le_avg_exp_sq (a b : ℝ) :
    Real.exp (a + b) ≤ (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by
  have h :=
    (two_mul_le_add_sq (Real.exp a) (Real.exp b))
  have h' : Real.exp a * Real.exp b ≤ (Real.exp a ^ 2 + Real.exp b ^ 2) / 2 := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have : (Real.exp a * Real.exp b) * 2 ≤ Real.exp a ^ 2 + Real.exp b ^ 2 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    exact (le_div_iff₀ h2).2 this
  have hsqa : Real.exp a ^ 2 = Real.exp (2 * a) := by
    calc
      Real.exp a ^ 2 = Real.exp a * Real.exp a := by simp [pow_two]
      _ = Real.exp (a + a) := by simp [Real.exp_add]
      _ = Real.exp (2 * a) := by ring_nf
  have hsqb : Real.exp b ^ 2 = Real.exp (2 * b) := by
    calc
      Real.exp b ^ 2 = Real.exp b * Real.exp b := by simp [pow_two]
      _ = Real.exp (b + b) := by simp [Real.exp_add]
      _ = Real.exp (2 * b) := by ring_nf
  calc
    Real.exp (a + b) = Real.exp a * Real.exp b := by simp [Real.exp_add]
    _ ≤ (Real.exp a ^ 2 + Real.exp b ^ 2) / 2 := h'
    _ = (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by simp [hsqa, hsqb]

lemma exp_mul_le_avg_exp_sq (t x y : ℝ) (ht : 0 ≤ t) :
    Real.exp (t * (x * y)) ≤ (Real.exp (t * x ^ 2) + Real.exp (t * y ^ 2)) / 2 := by
  have hxy : x * y ≤ (x ^ 2 + y ^ 2) / 2 := Gaussian.RobustBorell.mul_le_add_sq_div_two x y
  have hmul : t * (x * y) ≤ t * ((x ^ 2 + y ^ 2) / 2) := by
    exact mul_le_mul_of_nonneg_left hxy ht
  have hmon : Real.exp (t * (x * y)) ≤ Real.exp (t * ((x ^ 2 + y ^ 2) / 2)) :=
    Real.exp_le_exp.2 hmul

  have hsplit :
      Real.exp (t * ((x ^ 2 + y ^ 2) / 2)) =
        Real.exp (t * x ^ 2 / 2) * Real.exp (t * y ^ 2 / 2) := by
    have : t * ((x ^ 2 + y ^ 2) / 2) = t * x ^ 2 / 2 + t * y ^ 2 / 2 := by ring_nf
    simp [this, Real.exp_add]

  have havg :
      Real.exp (t * x ^ 2 / 2) * Real.exp (t * y ^ 2 / 2) ≤
        (Real.exp (t * x ^ 2) + Real.exp (t * y ^ 2)) / 2 := by
    -- Apply `exp_add_le_avg_exp_sq` with `a = t*x^2/2`, `b = t*y^2/2`.
    have := exp_add_le_avg_exp_sq (a := t * x ^ 2 / 2) (b := t * y ^ 2 / 2)
    simpa [Real.exp_add, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this

  calc
    Real.exp (t * (x * y))
        ≤ Real.exp (t * ((x ^ 2 + y ^ 2) / 2)) := hmon
    _ = Real.exp (t * x ^ 2 / 2) * Real.exp (t * y ^ 2 / 2) := hsplit
    _ ≤ (Real.exp (t * x ^ 2) + Real.exp (t * y ^ 2)) / 2 := havg

/-- For `t ≥ 0` and `ε > 0`, `exp(t x y) ≤ (exp(t ε x²) + exp(t ε⁻¹ y²))/2`. -/
lemma exp_mul_le_avg_exp_sq_weighted (t x y ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    Real.exp (t * (x * y)) ≤
      (Real.exp (t * ε * x ^ 2) + Real.exp (t * ε⁻¹ * y ^ 2)) / 2 := by
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsqrtε_ne : Real.sqrt ε ≠ 0 := ne_of_gt hsqrtε_pos
  have hxy' :
      2 * (x * y) ≤ ε * x ^ 2 + ε⁻¹ * y ^ 2 := by
    -- `2ab ≤ a^2+b^2` applied to `a = √ε * x`, `b = y / √ε`, then simplify.
    have h := two_mul_le_add_sq (Real.sqrt ε * x) (y / Real.sqrt ε)
    have hleft : 2 * (Real.sqrt ε * x) * (y / Real.sqrt ε) = 2 * (x * y) := by
      field_simp [hsqrtε_ne]
    have hright :
        (Real.sqrt ε * x) ^ 2 + (y / Real.sqrt ε) ^ 2 = ε * x ^ 2 + ε⁻¹ * y ^ 2 := by
      have ha2 : (Real.sqrt ε * x) ^ 2 = ε * x ^ 2 := by
        simp [pow_two, mul_left_comm, mul_comm, Real.mul_self_sqrt hε.le]
      have hb2 : (y / Real.sqrt ε) ^ 2 = ε⁻¹ * y ^ 2 := by
        have hdiv : (y / Real.sqrt ε) ^ 2 = y ^ 2 / (Real.sqrt ε) ^ 2 := by
          simpa using (div_pow y (Real.sqrt ε) 2)
        -- `(√ε)^2 = ε`, so `y^2 / (√ε)^2 = y^2 / ε = ε⁻¹ * y^2`.
        calc
          (y / Real.sqrt ε) ^ 2 = y ^ 2 / (Real.sqrt ε) ^ 2 := hdiv
          _ = y ^ 2 / ε := by simp [Real.sq_sqrt hε.le]
          _ = ε⁻¹ * y ^ 2 := by ring_nf
      simp [ha2, hb2]
    simpa [hleft, hright] using h
  have hxy : x * y ≤ (ε * x ^ 2 + ε⁻¹ * y ^ 2) / 2 := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    exact (le_div_iff₀ h2).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hxy')
  have hmul : t * (x * y) ≤ t * ((ε * x ^ 2 + ε⁻¹ * y ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hxy ht
  have hmon :
      Real.exp (t * (x * y)) ≤ Real.exp (t * ((ε * x ^ 2 + ε⁻¹ * y ^ 2) / 2)) :=
    Real.exp_le_exp.2 hmul
  have hsplit :
      Real.exp (t * ((ε * x ^ 2 + ε⁻¹ * y ^ 2) / 2)) =
        Real.exp (t * ε * x ^ 2 / 2) * Real.exp (t * ε⁻¹ * y ^ 2 / 2) := by
    have : t * ((ε * x ^ 2 + ε⁻¹ * y ^ 2) / 2) =
        t * ε * x ^ 2 / 2 + t * ε⁻¹ * y ^ 2 / 2 := by ring_nf
    simpa [this] using (Real.exp_add (t * ε * x ^ 2 / 2) (t * ε⁻¹ * y ^ 2 / 2))
  have havg :
      Real.exp (t * ε * x ^ 2 / 2) * Real.exp (t * ε⁻¹ * y ^ 2 / 2) ≤
        (Real.exp (t * ε * x ^ 2) + Real.exp (t * ε⁻¹ * y ^ 2)) / 2 := by
    have :=
      exp_add_le_avg_exp_sq (a := t * ε * x ^ 2 / 2) (b := t * ε⁻¹ * y ^ 2 / 2)
    -- `2*(t*ε*x^2/2) = t*ε*x^2` and similarly for `y`.
    simpa [Real.exp_add, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this
  calc
    Real.exp (t * (x * y))
        ≤ Real.exp (t * ((ε * x ^ 2 + ε⁻¹ * y ^ 2) / 2)) := hmon
    _ = Real.exp (t * ε * x ^ 2 / 2) * Real.exp (t * ε⁻¹ * y ^ 2 / 2) := hsplit
    _ ≤ (Real.exp (t * ε * x ^ 2) + Real.exp (t * ε⁻¹ * y ^ 2)) / 2 := havg

end

end Gaussian.RobustBorell
