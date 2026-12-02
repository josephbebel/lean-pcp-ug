import Mathlib

/-! The exact five exponent deficits in Lemma 5.1. -/

namespace Grassmann.BilinearForms.AffineStrips

/-- Each of the five count terms has at least the prescribed exponent deficit. -/
theorem affineStrip_exponent_deficits {p q r s : ℕ}
    (hs : 3 ≤ s) (hp : s ≤ p) (hq : s ≤ q) (hr : s ≤ r) :
    q * r + s * (s - 1) ≤ (p + q - 1) * r ∧
    p + r + s * (s - 1) ≤ (p + q - 1) * r ∧
    p * r + s * (s - 1) ≤ (p + q - 1) * r ∧
    q + r + s * (s - 1) ≤ (p + q - 1) * r ∧
    p + q + r - 1 + s * (s - 1) ≤ (p + q - 1) * r := by
  have hs1 : s - 1 + 1 = s := by omega
  have hpq : p + q - 1 + 1 = p + q := by omega
  have hpqr : p + q + r - 1 + 1 = p + q + r := by omega
  have hps : 0 ≤ (p : ℤ) - s := by omega
  have hqs : 0 ≤ (q : ℤ) - s := by omega
  have hrs : 0 ≤ (r : ℤ) - s := by omega
  have hsr : s * (s - 1) ≤ (p - 1) * r := by
    have h := Nat.mul_le_mul (show s - 1 ≤ p - 1 by omega) hr
    nlinarith
  have hsq : s * (s - 1) ≤ (q - 1) * r := by
    nlinarith [Nat.mul_le_mul (show s ≤ r from hr) (show s - 1 ≤ q - 1 by omega)]
  have h2 : p + r + s * (s - 1) ≤ (p + q - 1) * r := by
    have hpq1 : 1 ≤ p + q := by omega
    have hspos : 1 ≤ s := by omega
    zify [hpq1, hspos] at *
    nlinarith [mul_nonneg hps (show (0 : ℤ) ≤ r - 1 by omega),
      mul_nonneg hqs (show (0 : ℤ) ≤ r by omega),
      mul_nonneg hrs (show (0 : ℤ) ≤ 2 * s - 2 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ s - 2 by omega)]
  have h4 : q + r + s * (s - 1) ≤ (p + q - 1) * r := by
    have hpq1 : 1 ≤ p + q := by omega
    have hspos : 1 ≤ s := by omega
    zify [hpq1, hspos] at *
    nlinarith [mul_nonneg hqs (show (0 : ℤ) ≤ r - 1 by omega),
      mul_nonneg hps (show (0 : ℤ) ≤ r by omega),
      mul_nonneg hrs (show (0 : ℤ) ≤ 2 * s - 2 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ s - 2 by omega)]
  have h5 : p + q + r - 1 + s * (s - 1) ≤ (p + q - 1) * r := by
    have hpq1 : 1 ≤ p + q := by omega
    have hpqr1 : 1 ≤ p + q + r := by omega
    have hspos : 1 ≤ s := by omega
    zify [hpq1, hpqr1, hspos] at *
    nlinarith [mul_nonneg hps (show (0 : ℤ) ≤ r - 1 by omega),
      mul_nonneg hqs (show (0 : ℤ) ≤ r - 1 by omega),
      mul_nonneg hrs (show (0 : ℤ) ≤ 2 * s - 2 by omega),
      mul_nonneg (show (0 : ℤ) ≤ s by omega) (show (0 : ℤ) ≤ s - 3 by omega)]
  refine ⟨?_, h2, ?_, h4, h5⟩
  · have hp1 : p - 1 + 1 = p := by omega
    nlinarith
  · have hq1 : q - 1 + 1 = q := by omega
    nlinarith

/-- The five terms of (5.1), normalized by the actual strip cardinality,
give precisely the dimension-uniform bound in (5.2). -/
theorem affineStrip_count_bound_normalized {p q r s : ℕ}
    (hs : 3 ≤ s) (hp : s ≤ p) (hq : s ≤ q) (hr : s ≤ r) :
    ((2 : ℝ) ^ (q * r) + 2 ^ (p + r) + 2 ^ (p * r) +
      2 ^ (q + r) + 2 ^ (p + q + r - 1)) / 2 ^ ((p + q - 1) * r) ≤
      5 / (2 : ℝ) ^ (s * (s - 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := affineStrip_exponent_deficits hs hp hq hr
  have hterm (e : ℕ) (he : e + s * (s - 1) ≤ (p + q - 1) * r) :
      (2 : ℝ) ^ e * 2 ^ (s * (s - 1)) ≤ 2 ^ ((p + q - 1) * r) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) he
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [hterm _ h1, hterm _ h2, hterm _ h3, hterm _ h4, hterm _ h5]

end Grassmann.BilinearForms.AffineStrips
