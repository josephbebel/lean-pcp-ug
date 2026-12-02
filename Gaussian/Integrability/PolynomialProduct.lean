import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real

namespace Gaussian

/-! # Polynomial-growth product bounds

Elementary bounds on products `(1 + a^k) * (1 + b^k)` and `(1 + x^a) * (1 + x^b)` of
polynomial-growth factors by a single factor of the same type. -/

/-- Product of two polynomial-growth terms with the same exponent:
`(1 + a^k) * (1 + b^k) ≤ 4 * (1 + a^(2k) + b^(2k))`. -/
lemma polyGrowthProductSameExponentBound
    (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hk : 0 ≤ k) :
    (1 + a ^ k) * (1 + b ^ k) ≤ 4 * (1 + a ^ (2 * k) + b ^ (2 * k)) := by
  have ha_pow : 0 ≤ a ^ k := Real.rpow_nonneg ha k
  have hb_pow : 0 ≤ b ^ k := Real.rpow_nonneg hb k
  have hab : a ^ k * b ^ k ≤ (a ^ k) ^ 2 + (b ^ k) ^ 2 := by
    nlinarith [sq_nonneg (a ^ k - b ^ k)]
  have hrw1 : (a ^ k) ^ 2 = a ^ (2 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    ring_nf
  have hrw2 : (b ^ k) ^ 2 = b ^ (2 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    ring_nf
  have h1 : a ^ k ≤ 1 + a ^ (2 * k) := by
    by_cases hak : a ^ k ≤ 1
    · linarith [Real.rpow_nonneg ha (2 * k)]
    · push Not at hak
      have : a ^ k ≤ (a ^ k) ^ 2 := by nlinarith
      rw [hrw1] at this
      linarith
  have h2 : b ^ k ≤ 1 + b ^ (2 * k) := by
    by_cases hbk : b ^ k ≤ 1
    · linarith [Real.rpow_nonneg hb (2 * k)]
    · push Not at hbk
      have : b ^ k ≤ (b ^ k) ^ 2 := by nlinarith
      rw [hrw2] at this
      linarith
  calc
    (1 + a ^ k) * (1 + b ^ k) = 1 + a ^ k + b ^ k + a ^ k * b ^ k := by ring
    _ ≤ 1 + a ^ k + b ^ k + (a ^ k) ^ 2 + (b ^ k) ^ 2 := by linarith
    _ = 1 + a ^ k + b ^ k + a ^ (2 * k) + b ^ (2 * k) := by rw [hrw1, hrw2]
    _ ≤ 1 + (1 + a ^ (2 * k)) + (1 + b ^ (2 * k)) +
        a ^ (2 * k) + b ^ (2 * k) := by linarith
    _ = 3 + 2 * a ^ (2 * k) + 2 * b ^ (2 * k) := by ring
    _ ≤ 4 * (1 + a ^ (2 * k) + b ^ (2 * k)) := by
      nlinarith [Real.rpow_nonneg ha (2 * k), Real.rpow_nonneg hb (2 * k)]

/-- Expanded form of `polyGrowthProductSameExponentBound`. -/
lemma polyGrowthProductSameExponentBoundExpanded
    (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    (1 + a ^ k) * (1 + b ^ k) ≤ 4 + 4 * a ^ (2 * k) + 4 * b ^ (2 * k) := by
  have h := polyGrowthProductSameExponentBound a b k ha hb hk
  linarith

/-- Product of polynomial growth terms with different exponents on the same base:
`(1 + x^a) * (1 + x^b) ≤ 4 * (1 + x^(a+b))` for `a, b, x ≥ 0`. -/
lemma polyGrowthProductExponentSumBound
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ a) * (1 + x ^ b) ≤ 4 * (1 + x ^ (a + b)) := by
  by_cases h : x ≤ 1
  · have h1 : x ^ a ≤ 1 := Real.rpow_le_one hx h ha
    have h2 : x ^ b ≤ 1 := Real.rpow_le_one hx h hb
    nlinarith [Real.rpow_nonneg hx a, Real.rpow_nonneg hx b,
      Real.rpow_nonneg hx (a + b)]
  · push Not at h
    have h_pos : 0 < x := by linarith
    have h1 : x ^ a ≤ x ^ (a + b) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by linarith)
    have h2 : x ^ b ≤ x ^ (a + b) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by linarith)
    have hprod : x ^ a * x ^ b = x ^ (a + b) := by
      rw [← Real.rpow_add h_pos]
    nlinarith [Real.rpow_nonneg hx (a + b)]

/-- Norm-specialized variant of `polyGrowthProductExponentSumBound`. -/
lemma polyGrowthProductExponentSumBoundNorm
    {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : E) :
    (1 + ‖z‖ ^ a) * (1 + ‖z‖ ^ b) ≤ 4 * (1 + ‖z‖ ^ (a + b)) :=
  polyGrowthProductExponentSumBound ha hb (norm_nonneg z)

end Gaussian
