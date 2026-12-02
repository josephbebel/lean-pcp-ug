import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic
import Gaussian.BakryLedoux.Growth.Lift
import Gaussian.BakryLedoux.Growth.Polynomial

/-!
# Elementary norm and power inequalities for the Bobkov argument

Norm and `rpow` inequalities used in the proof of Bobkov's inequality: positivity of the
polynomial weights `1 + ‖x‖^m`, real power identities, the splitting
`(1 + ‖z‖)^m ≤ 2^m (1 + ‖z‖^m)`, and coefficient-padding and exponent-lifting steps for
polynomial growth bounds.
-/

noncomputable section

open scoped BigOperators

namespace Gaussian.BobkovHelpers

open Real

variable {E : Type*} [SeminormedAddCommGroup E]

/-! ## Norm positivity and polynomial weights -/

/-- `0 < 1 + ‖x‖` for any `x`. -/
lemma one_plus_norm_pos (x : E) : 0 < 1 + ‖x‖ := by
  have h := norm_nonneg x
  linarith

/-- `0 ≤ 1 + ‖x‖` for any `x`. -/
lemma one_plus_norm_nonneg (x : E) : 0 ≤ 1 + ‖x‖ := by
  have h := norm_nonneg x
  linarith

lemma two_mul_norm_add_two_nonneg (x : E) : 0 ≤ 2 * ‖x‖ + 2 := by
  have h := norm_nonneg x
  linarith

lemma two_mul_one_plus_norm_nonneg (x : E) : 0 ≤ 2 * (1 + ‖x‖) := by
  have h := one_plus_norm_nonneg (E := E) x
  nlinarith

/-- `0 ≤ ‖x‖ ^ m` for any `x` and `m`. -/
lemma norm_rpow_nonneg (x : E) (m : ℝ) : 0 ≤ ‖x‖ ^ m :=
  Real.rpow_nonneg (norm_nonneg x) m

/-- `0 ≤ 1 + ‖x‖ ^ m` for any `x` and `m`. -/
lemma one_plus_norm_rpow_nonneg (x : E) (m : ℝ) : 0 ≤ 1 + ‖x‖ ^ m := by
  have h := norm_rpow_nonneg (E := E) x m
  linarith

/-- `1 ≤ 1 + ‖x‖ ^ m` for any `x` and `m`. -/
lemma one_le_one_plus_norm_rpow (x : E) (m : ℝ) : 1 ≤ 1 + ‖x‖ ^ m := by
  have h := norm_rpow_nonneg (E := E) x m
  linarith

/-- `2 + ‖x‖` is nonnegative. -/
lemma two_plus_norm_nonneg (x : E) : 0 ≤ 2 + ‖x‖ := by
  have h := norm_nonneg x
  linarith

/-- `2 + ‖x‖` is positive. -/
lemma two_plus_norm_pos (x : E) : 0 < 2 + ‖x‖ := by
  have h := norm_nonneg x
  linarith

/-! ## Real power identities -/

/-- `z^m * z = z^(m+1)` for positive `z`. -/
lemma rpow_mul_self {z : ℝ} (hz_pos : 0 < z) (m : ℝ) :
    z ^ m * z = z ^ (m + 1) := by
  have h : z ^ m * z ^ (1 : ℝ) = z ^ (m + 1) := by
    rw [← Real.rpow_add hz_pos]
  simp only [Real.rpow_one] at h
  exact h

/-- `2 * 2^m = 2^(m+1)`. -/
lemma two_mul_two_rpow (m : ℝ) : 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

/-- `1 ≤ 2^m` for `m ≥ 0`. -/
lemma one_le_two_rpow (m : ℝ) (hm : 0 ≤ m) : 1 ≤ (2 : ℝ) ^ m :=
  Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hm

/-- `4 * 4^m = 4^(m+1)`. -/
lemma four_mul_four_rpow (m : ℝ) : 4 * (4 : ℝ) ^ m = (4 : ℝ) ^ (m + 1) := by
  have h4 : (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
  conv_lhs => arg 1; rw [h4]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4) (1 : ℝ) m]
  ring_nf

/-- `(1 + ‖x‖)^m * (1 + ‖x‖) = (1 + ‖x‖)^(m+1)`. -/
lemma one_plus_norm_rpow_mul (x : E) (m : ℝ) :
    (1 + ‖x‖) ^ m * (1 + ‖x‖) = (1 + ‖x‖) ^ (m + 1) := by
  have h_pos : 0 < 1 + ‖x‖ := one_plus_norm_pos x
  conv_lhs => arg 2; rw [← Real.rpow_one (1 + ‖x‖)]
  rw [← Real.rpow_add h_pos m 1, add_comm]

/-- Splitting: `(1 + ‖z‖)^m ≤ 2^m * (1 + ‖z‖^m)` for `m ≥ 0`. -/
lemma one_plus_norm_rpow_split (z : E) (m : ℝ)
    (hm : 0 ≤ m) : (1 + ‖z‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖z‖ ^ m) := by
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  by_cases hm_le_1 : m ≤ 1
  · have h1 : (1 + ‖z‖) ^ m ≤ 1 + ‖z‖ ^ m := by
      have : (1 + ‖z‖) ^ m ≤ 1 ^ m + ‖z‖ ^ m :=
        Real.rpow_add_le_add_rpow (by norm_num) hz_nn hm hm_le_1
      simp at this
      exact this
    have h_two : 1 ≤ (2 : ℝ) ^ m := one_le_two_rpow m hm
    nlinarith [Real.rpow_nonneg hz_nn m, h_two]
  · push Not at hm_le_1
    have h_max : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      by_cases hz1 : ‖z‖ ≤ 1
      · simp only [max_eq_left hz1]
        linarith
      · push Not at hz1
        simp only [max_eq_right (le_of_lt hz1)]
        linarith
    have h_max_pos : 0 < max 1 ‖z‖ := by positivity
    have h_two : 1 ≤ (2 : ℝ) ^ m := one_le_two_rpow m hm
    calc (1 + ‖z‖) ^ m ≤ (2 * max 1 ‖z‖) ^ m :=
          Real.rpow_le_rpow (by linarith) h_max hm
      _ = (2 : ℝ) ^ m * (max 1 ‖z‖) ^ m := by
          rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt h_max_pos)]
      _ ≤ (2 : ℝ) ^ m * (1 + ‖z‖ ^ m) := by
          have : (max 1 ‖z‖) ^ m ≤ 1 + ‖z‖ ^ m := by
            by_cases hz1 : ‖z‖ ≤ 1
            · simp only [max_eq_left hz1]
              have h1m : (1 : ℝ) ^ m = 1 := Real.one_rpow m
              linarith [Real.rpow_nonneg hz_nn m, h1m]
            · push Not at hz1
              simp only [max_eq_right (le_of_lt hz1)]
              linarith [Real.one_le_rpow (le_of_lt hz1) hm]
          nlinarith [Real.rpow_nonneg (le_of_lt h_max_pos) m, h_two]

/-! ## Scalar polynomial growth bounds -/

/-! ### Coefficient padding -/

/-- `1 + C * (1 + a) ≤ (1 + C) * (1 + a)` when `a ≥ 0`.
This is a common coefficient-padding step in polynomial growth bounds. -/
lemma one_plus_mul_le_mul_one_plus (C a : ℝ) (ha : 0 ≤ a) :
    1 + C * (1 + a) ≤ (1 + C) * (1 + a) := by
  have h : (1 + C) * (1 + a) - (1 + C * (1 + a)) = a := by ring
  linarith

/-- `a * y ≤ (a + 1) * y` when `0 ≤ y`. -/
lemma mul_le_add_one_mul (a y : ℝ) (hy : 0 ≤ y) : a * y ≤ (a + 1) * y := by
  have h : (a + 1) * y - a * y = y := by ring
  linarith

/-- Two-coefficient version of `mul_le_add_one_mul`. -/
lemma mul_mul_le_add_one_mul (a b y : ℝ) (hy : 0 ≤ y) :
    a * (b * y) ≤ (a * b + 1) * y := by
  have h : (a * b + 1) * y - a * (b * y) = y := by ring
  linarith

/-- `n ≤ (n + 1)²` for natural numbers, as a real-valued inequality. -/
lemma nat_le_succ_sq (n : ℕ) : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
  nlinarith [sq_nonneg (n : ℝ)]

/-- `n * √n ≤ (n + 1)²` for natural numbers, as a real-valued inequality. -/
lemma nat_mul_sqrt_le_succ_sq (n : ℕ) : (n : ℝ) * Real.sqrt n ≤ ((n : ℝ) + 1) ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (n : ℝ)]
      _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
  nlinarith

/-- `2 * a ≤ 4 * (a + 1)` when `a ≥ 0`. Used for coefficient padding. -/
lemma two_mul_le_four_mul_succ (a : ℝ) (ha : 0 ≤ a) : 2 * a ≤ 4 * (a + 1) := by
  linarith

/-- Combine two same-weight absolute-value bounds with the triangle inequality. -/
lemma abs_add_le_of_bounds {a b C₁ C₂ y : ℝ}
    (ha : |a| ≤ C₁ * y) (hb : |b| ≤ C₂ * y) :
    |a + b| ≤ (C₁ + C₂) * y := by
  calc
    |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ C₁ * y + C₂ * y := by linarith
    _ = (C₁ + C₂) * y := by ring

/-- If each `|a i| ≤ B` for `B ≥ 0`, then `√(∑ i, (a i)²) ≤ √n * B`. -/
lemma sqrt_sum_sq_le_sqrt_n_mul {n : ℕ} {a : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |a i| ≤ B) :
    Real.sqrt (∑ i : Fin n, (a i) ^ 2) ≤ Real.sqrt n * B := by
  have h_sum : ∑ i : Fin n, (a i) ^ 2 ≤ n * B ^ 2 := by
    calc
      ∑ i : Fin n, (a i) ^ 2 ≤ ∑ _i : Fin n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := h i
        have h_lower : -B ≤ |a i| := by linarith [abs_nonneg (a i), hB]
        have h_sq : |a i| ^ 2 ≤ B ^ 2 := sq_le_sq' h_lower hi
        simpa [sq_abs] using h_sq
      _ = n * B ^ 2 := by simp [Finset.sum_const]
  calc
    Real.sqrt (∑ i : Fin n, (a i) ^ 2) ≤ Real.sqrt (n * B ^ 2) :=
      Real.sqrt_le_sqrt h_sum
    _ = Real.sqrt n * |B| := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]
    _ = Real.sqrt n * B := by rw [abs_of_nonneg hB]

lemma one_add_norm_rpow_mul_one_add_norm_rpow_le {x : ℝ} (hx : 0 ≤ x) {m₁ m₂ : ℝ}
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    (1 + x ^ m₁) * (1 + x ^ m₂) ≤ 4 * (1 + x ^ (m₁ + m₂)) :=
  Gaussian.one_add_rpow_prod_le (t := x) (ht := hx) hm₁ hm₂

/-- Lift polynomial exponent: `1 + t^m ≤ 2 * (1 + t^(m+1))` for `t ≥ 0` and `m ≥ 0`. -/
lemma poly_lift_one_plus_rpow {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    1 + t ^ m ≤ 2 * (1 + t ^ (m + 1)) := by
  have := Gaussian.polyGrowth_lift_exponent
    (a := 1 + t ^ m) (C := 1) (t := t) (m₁ := m) (m := m + 1)
    (ha := by simp) (ht := ht) (hC := by norm_num) (hm₁ := hm) (_hm := by linarith)
    (hm₁_le := by linarith)
  simpa using this

/-- Bound `t * (1 + t^m) ≤ 4 * (1 + t^(m+1))` for `t ≥ 0` and `m ≥ 0`. -/
lemma mul_one_plus_rpow_le_four {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    t * (1 + t ^ m) ≤ 4 * (1 + t ^ (m + 1)) := by
  have ht_le : t ≤ 1 + t ^ (1 : ℝ) := by
    simp [Real.rpow_one]
  have hmul : t * (1 + t ^ m) ≤ (1 + t ^ (1 : ℝ)) * (1 + t ^ m) := by
    have hpos : 0 ≤ 1 + t ^ m := by positivity
    exact mul_le_mul_of_nonneg_right ht_le hpos
  have hprod : (1 + t ^ (1 : ℝ)) * (1 + t ^ m) ≤ 4 * (1 + t ^ ((1 : ℝ) + m)) := by
    simpa [add_comm] using
      one_add_norm_rpow_mul_one_add_norm_rpow_le (x := t) ht (m₁ := 1) (m₂ := m)
        (by norm_num) hm
  calc t * (1 + t ^ m)
      ≤ (1 + t ^ (1 : ℝ)) * (1 + t ^ m) := hmul
    _ ≤ 4 * (1 + t ^ ((1 : ℝ) + m)) := hprod
    _ = 4 * (1 + t ^ (m + 1)) := by ring_nf

/-- Lift `1 + t^(m+1)` to the common exponent `2m+1`. -/
lemma poly_lift_succ_to_two_mul_add_one {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    1 + t ^ (m + 1) ≤ 2 * (1 + t ^ (2 * m + 1)) := by
  have hm_succ : 0 ≤ m + 1 := by linarith
  have hM : 0 ≤ 2 * m + 1 := by nlinarith
  have hle : m + 1 ≤ 2 * m + 1 := by nlinarith
  have h :=
    Gaussian.polyGrowth_lift_exponent
      (a := 1 + t ^ (m + 1)) (C := 1) (t := t)
      (m₁ := m + 1) (m := 2 * m + 1)
      (by simp) ht (by norm_num) hm_succ hM hle
  simpa using h

end Gaussian.BobkovHelpers
