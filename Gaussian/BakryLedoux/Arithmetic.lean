import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real

/-!
# Elementary real inequalities for the Bakry–Ledoux development

Small polynomial and power inequalities used in the `Gaussian.BakryLedoux` files, each proved
once here (mostly by `nlinarith` or `linarith`) so that the larger proofs can cite them.

## Main results

### Square bounds
- `sq_add_one_ge_sq`: `(C + 1)^2 ≥ C^2` when `C ≥ 0`
- `sq_add_one_ge_self`: `(C + 1)^2 ≥ C` when `C ≥ 0`
- `sq_add_one_ge_one`: `(C + 1)^2 ≥ 1` when `C ≥ 0`
- `self_le_sq_add_one`: `C ≤ (C + 1)^2` when `C ≥ 0`
- `sq_le_sq_add_one`: `C^2 ≤ (C + 1)^2` when `C ≥ 0`

### Power bounds for x ≥ 1
- `self_le_sq_of_one_le`: `x ≤ x^2` when `x ≥ 1`
- `sq_le_pow_four_of_one_le`: `x^2 ≤ x^4` when `x ≥ 1`
- `pow_three_le_pow_four_of_one_le`: `x^3 ≤ x^4` when `x ≥ 1`
- `self_le_pow_four_of_one_le`: `x ≤ x^4` when `x ≥ 1`

### Natural number bounds
- `nat_pow_four_le_succ_pow_four`: `n^4 ≤ (n+1)^4`
- `two_mul_nat_pow_three_le_succ_pow_four`: `2*n^3 ≤ (n+1)^4`
- `sqrt_nat_le_nat`, `sq_sqrt_add_one_le`: `√n ≤ n` and `(√n + 1)² ≤ 3(n + 1)`

### Product coefficient bounds
For `Pbound = (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` with all `cᵢ > 0`:
- `one_le_Pbound`: `1 ≤ Pbound`
- `c₁_le_Pbound`, `c₂_le_Pbound`, `c₃_le_Pbound`
- `c₁_sq_le_Pbound`, `c₂_sq_le_Pbound`
- `c₁_mul_c₂_le_Pbound`, `c₁_mul_c₃_le_Pbound`

### Polynomial growth factors
- `rpow_growth_prod_le`: `(1 + a^m₁)(1 + a^m₂) ≤ 4(1 + a^(m₁ + m₂))`
- `rpow_growth_sq_le_two`: `(1 + a^m)² ≤ 2(1 + a^(2m))`, and its weaker form
  `rpow_growth_sq_le` with constant 4
- `rpow_growth_exp_mono`: `1 + a^e ≤ 2(1 + a^M)` when `0 ≤ e ≤ M`

The file ends with a list of one-line linear inequalities.
-/

namespace Gaussian.Arithmetic

open Real

/-! ## Square bounds: (C + 1)^2 vs C, C^2, 1 -/

/-- `(C + 1)^2 ≥ C^2` when `C ≥ 0`. -/
lemma sq_add_one_ge_sq {C : ℝ} (hC : 0 ≤ C) : (C + 1)^2 ≥ C^2 := by
  nlinarith [sq_nonneg C]

/-- `(C + 1)^2 ≥ C` when `C ≥ 0`. -/
lemma sq_add_one_ge_self {C : ℝ} (hC : 0 ≤ C) : (C + 1)^2 ≥ C := by
  nlinarith [sq_nonneg C]

/-- `(C + 1)^2 ≥ 1` when `C ≥ 0`. -/
lemma sq_add_one_ge_one {C : ℝ} (hC : 0 ≤ C) : (C + 1)^2 ≥ 1 := by
  nlinarith [sq_nonneg C]

/-- `C ≤ (C + 1)^2` when `C ≥ 0`. -/
lemma self_le_sq_add_one {C : ℝ} (hC : 0 ≤ C) : C ≤ (C + 1)^2 := by
  nlinarith [sq_nonneg C]

/-- `C^2 ≤ (C + 1)^2` when `C ≥ 0`. -/
lemma sq_le_sq_add_one {C : ℝ} (hC : 0 ≤ C) : C^2 ≤ (C + 1)^2 := by
  nlinarith [sq_nonneg C]

/-- `C ≤ (C + 1)^2` when `C > 0`. -/
lemma self_le_sq_add_one' {C : ℝ} (hC : 0 < C) : C ≤ (C + 1)^2 :=
  self_le_sq_add_one (le_of_lt hC)

/-- `C^2 ≤ (C + 1)^2` when `C > 0`. -/
lemma sq_le_sq_add_one' {C : ℝ} (hC : 0 < C) : C^2 ≤ (C + 1)^2 :=
  sq_le_sq_add_one (le_of_lt hC)

/-- `1 ≤ (C + 1)^2` when `C > 0`. -/
lemma one_le_sq_add_one' {C : ℝ} (hC : 0 < C) : 1 ≤ (C + 1)^2 :=
  sq_add_one_ge_one (le_of_lt hC)

/-! ## Power bounds for x ≥ 1 -/

/-- `x ≤ x^2` when `x ≥ 1`. -/
lemma self_le_sq_of_one_le {x : ℝ} (h : 1 ≤ x) : x ≤ x^2 := by
  nlinarith [sq_nonneg x]

/-- `x^2 ≤ x^4` when `x ≥ 1`. -/
lemma sq_le_pow_four_of_one_le {x : ℝ} (h : 1 ≤ x) : x^2 ≤ x^4 := by
  have h1 : x^2 ≤ x^2 * x^2 := by nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
  simp only [← pow_add] at h1
  exact h1

/-- `x^3 ≤ x^4` when `x ≥ 1`. -/
lemma pow_three_le_pow_four_of_one_le {x : ℝ} (h : 1 ≤ x) : x^3 ≤ x^4 := by
  have hx_nn : 0 ≤ x := by linarith
  have hx3_nn : 0 ≤ x^3 := by positivity
  have h1 : x^3 * 1 ≤ x^3 * x := mul_le_mul_of_nonneg_left h hx3_nn
  simp only [mul_one, ← pow_succ] at h1
  exact h1

/-- `x ≤ x^4` when `x ≥ 1`. -/
lemma self_le_pow_four_of_one_le {x : ℝ} (h : 1 ≤ x) : x ≤ x^4 := by
  have h1 : x ≤ x^2 := self_le_sq_of_one_le h
  have h2 : x^2 ≤ x^4 := sq_le_pow_four_of_one_le h
  linarith

/-! ## Natural number power bounds -/

/-- `n^4 ≤ (n+1)^4` for natural numbers. -/
lemma nat_pow_four_le_succ_pow_four (n : ℕ) : (n : ℝ)^4 ≤ ((n : ℝ) + 1)^4 := by
  have h : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) + 1)]

/-- `2*n^3 ≤ (n+1)^4` for natural numbers.
    Proof: (n+1)^4 = n^4 + 4n^3 + 6n^2 + 4n + 1 ≥ 4n^3 + 1 ≥ 2n^3 for n ≥ 0. -/
lemma two_mul_nat_pow_three_le_succ_pow_four (n : ℕ) : 2 * (n : ℝ)^3 ≤ ((n : ℝ) + 1)^4 := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ) + 1)]

/-- `√n ≤ n` for natural numbers. -/
lemma sqrt_nat_le_nat (n : ℕ) : sqrt n ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [sqrt_le_left (le_of_lt hn')]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- `√n ≤ n + 1` for natural numbers (trivially true for n = 0, otherwise √n ≤ n ≤ n + 1). -/
lemma sqrt_nat_le_add_one (n : ℕ) : sqrt n ≤ n + 1 := by
  calc sqrt n ≤ n := sqrt_nat_le_nat n
    _ ≤ n + 1 := by linarith

/-- `n + 2√n + 1 ≤ 3(n + 1)` for natural numbers.
    Proof: We need `2√n ≤ 2n + 2`. Since `√n ≤ n + 1` (by `sqrt_nat_le_add_one`),
    we have `2√n ≤ 2(n + 1) = 2n + 2`. -/
lemma sqrt_quadratic_bound (n : ℕ) : (n : ℝ) + 2 * sqrt n + 1 ≤ 3 * (n + 1) := by
  have hsqrt : sqrt n ≤ n + 1 := sqrt_nat_le_add_one n
  linarith

/-- `(√n + 1)² = n + 2√n + 1` for natural numbers. -/
lemma sq_sqrt_add_one (n : ℕ) : (sqrt n + 1) ^ 2 = (n : ℝ) + 2 * sqrt n + 1 := by
  have hsq : sqrt n ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  ring_nf
  linarith [hsq]

/-- `(√n + 1)² ≤ 3(n + 1)` for natural numbers. -/
lemma sq_sqrt_add_one_le (n : ℕ) : (sqrt n + 1) ^ 2 ≤ 3 * ((n : ℝ) + 1) := by
  rw [sq_sqrt_add_one]
  exact sqrt_quadratic_bound n

/-! ## Product coefficient bounds (Pbound)

For `Pbound = (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2`, we have various bounds. -/

/-- `1 ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma one_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    (1 : ℝ) ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : (1 : ℝ) ≤ (c₁ + 1)^2 := one_le_sq_add_one' hC₁
  have h2 : (1 : ℝ) ≤ (c₂ + 1)^2 := one_le_sq_add_one' hC₂
  have h3 : (1 : ℝ) ≤ (c₃ + 1)^2 := one_le_sq_add_one' hC₃
  have hp12 : (1 : ℝ) ≤ (c₁ + 1)^2 * (c₂ + 1)^2 := by
    nlinarith [sq_nonneg (c₁ + 1), sq_nonneg (c₂ + 1)]
  nlinarith [sq_nonneg (c₃ + 1)]

/-- `c₁ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₁_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₁ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : c₁ ≤ (c₁ + 1)^2 := self_le_sq_add_one' hC₁
  have h2 : (1 : ℝ) ≤ (c₂ + 1)^2 := one_le_sq_add_one' hC₂
  have h3 : (1 : ℝ) ≤ (c₃ + 1)^2 := one_le_sq_add_one' hC₃
  have hp23 : (1 : ℝ) ≤ (c₂ + 1)^2 * (c₃ + 1)^2 := by
    nlinarith [sq_nonneg (c₂ + 1), sq_nonneg (c₃ + 1)]
  nlinarith [sq_nonneg (c₁ + 1)]

/-- `c₂ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₂_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₂ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : (1 : ℝ) ≤ (c₁ + 1)^2 := one_le_sq_add_one' hC₁
  have h2 : c₂ ≤ (c₂ + 1)^2 := self_le_sq_add_one' hC₂
  have h3 : (1 : ℝ) ≤ (c₃ + 1)^2 := one_le_sq_add_one' hC₃
  have hp13 : (1 : ℝ) ≤ (c₁ + 1)^2 * (c₃ + 1)^2 := by
    nlinarith [sq_nonneg (c₁ + 1), sq_nonneg (c₃ + 1)]
  nlinarith [sq_nonneg (c₂ + 1)]

/-- `c₃ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₃_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₃ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : (1 : ℝ) ≤ (c₁ + 1)^2 := one_le_sq_add_one' hC₁
  have h2 : (1 : ℝ) ≤ (c₂ + 1)^2 := one_le_sq_add_one' hC₂
  have h3 : c₃ ≤ (c₃ + 1)^2 := self_le_sq_add_one' hC₃
  have hp12 : (1 : ℝ) ≤ (c₁ + 1)^2 * (c₂ + 1)^2 := by
    nlinarith [sq_nonneg (c₁ + 1), sq_nonneg (c₂ + 1)]
  nlinarith [sq_nonneg (c₃ + 1)]

/-- `c₁^2 ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₁_sq_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₁^2 ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : c₁^2 ≤ (c₁ + 1)^2 := sq_le_sq_add_one' hC₁
  have h2 : (1 : ℝ) ≤ (c₂ + 1)^2 := one_le_sq_add_one' hC₂
  have h3 : (1 : ℝ) ≤ (c₃ + 1)^2 := one_le_sq_add_one' hC₃
  have hp23 : (1 : ℝ) ≤ (c₂ + 1)^2 * (c₃ + 1)^2 := by
    nlinarith [sq_nonneg (c₂ + 1), sq_nonneg (c₃ + 1)]
  nlinarith [sq_nonneg (c₁ + 1), sq_nonneg c₁]

/-- `c₂^2 ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₂_sq_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₂^2 ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : (1 : ℝ) ≤ (c₁ + 1)^2 := one_le_sq_add_one' hC₁
  have h2 : c₂^2 ≤ (c₂ + 1)^2 := sq_le_sq_add_one' hC₂
  have h3 : (1 : ℝ) ≤ (c₃ + 1)^2 := one_le_sq_add_one' hC₃
  have hp13 : (1 : ℝ) ≤ (c₁ + 1)^2 * (c₃ + 1)^2 := by
    nlinarith [sq_nonneg (c₁ + 1), sq_nonneg (c₃ + 1)]
  nlinarith [sq_nonneg (c₂ + 1), sq_nonneg c₂]

/-- `c₁ * c₂ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₁_mul_c₂_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₁ * c₂ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : c₁ ≤ (c₁ + 1)^2 := self_le_sq_add_one' hC₁
  have h2 : c₂ ≤ (c₂ + 1)^2 := self_le_sq_add_one' hC₂
  have h3 : (1 : ℝ) ≤ (c₃ + 1)^2 := one_le_sq_add_one' hC₃
  have hc1_nn : 0 ≤ c₁ := le_of_lt hC₁
  have hc2p1_sq_nn : 0 ≤ (c₂ + 1)^2 := sq_nonneg _
  have hp12 : c₁ * c₂ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 := by
    calc c₁ * c₂ ≤ (c₁ + 1)^2 * c₂ := mul_le_mul_of_nonneg_right h1 (le_of_lt hC₂)
      _ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hp12_nn : 0 ≤ (c₁ + 1)^2 * (c₂ + 1)^2 := by positivity
  calc c₁ * c₂ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 := hp12
    _ = (c₁ + 1)^2 * (c₂ + 1)^2 * 1 := by ring
    _ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := mul_le_mul_of_nonneg_left h3 hp12_nn

/-- `c₁ * c₃ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2` when all cᵢ > 0. -/
lemma c₁_mul_c₃_le_Pbound {c₁ c₂ c₃ : ℝ} (hC₁ : 0 < c₁) (hC₂ : 0 < c₂) (hC₃ : 0 < c₃) :
    c₁ * c₃ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
  have h1 : c₁ ≤ (c₁ + 1)^2 := self_le_sq_add_one' hC₁
  have h2 : (1 : ℝ) ≤ (c₂ + 1)^2 := one_le_sq_add_one' hC₂
  have h3 : c₃ ≤ (c₃ + 1)^2 := self_le_sq_add_one' hC₃
  have hp13 : c₁ * c₃ ≤ (c₁ + 1)^2 * (c₃ + 1)^2 := by
    calc c₁ * c₃ ≤ (c₁ + 1)^2 * c₃ := mul_le_mul_of_nonneg_right h1 (le_of_lt hC₃)
      _ ≤ (c₁ + 1)^2 * (c₃ + 1)^2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hp13_nn : 0 ≤ (c₁ + 1)^2 * (c₃ + 1)^2 := by positivity
  calc c₁ * c₃ ≤ (c₁ + 1)^2 * (c₃ + 1)^2 := hp13
    _ ≤ (c₁ + 1)^2 * (c₂ + 1)^2 * (c₃ + 1)^2 := by
      have : (c₁ + 1)^2 * (c₃ + 1)^2 = (c₁ + 1)^2 * 1 * (c₃ + 1)^2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-! ## Miscellaneous arithmetic helpers -/

/-- `0 < 1 + x` when `x ≥ 0`. -/
lemma one_add_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x := by linarith

/-- Scaling lemma: `k * n^2 * x ≤ k * n^4 * x` when `n^2 ≤ n^4`. -/
lemma scale_sq_to_pow_four {k n x : ℝ} (hn2_le_n4 : n^2 ≤ n^4) (hx_nn : 0 ≤ x) (hk_nn : 0 ≤ k) :
    k * n^2 * x ≤ k * n^4 * x := by
  have h1 : n^2 * x ≤ n^4 * x := mul_le_mul_of_nonneg_right hn2_le_n4 hx_nn
  calc k * n^2 * x = k * (n^2 * x) := by ring
    _ ≤ k * (n^4 * x) := mul_le_mul_of_nonneg_left h1 hk_nn
    _ = k * n^4 * x := by ring

/-- `a + b + c ≤ d + e + f` when `a ≤ d`, `b ≤ e` and `c ≤ f`. -/
lemma three_terms_le {a b c d e f : ℝ} (h1 : a ≤ d) (h2 : b ≤ e) (h3 : c ≤ f) :
    a + b + c ≤ d + e + f := by linarith

lemma coef_160_le_256 : (160 : ℝ) ≤ 256 := by norm_num

lemma coef_192_le_256 : (192 : ℝ) ≤ 256 := by norm_num

/-- `160 p ≤ 256 p` when `p ≥ 0`. -/
lemma scale_160_to_256 {p : ℝ} (hp_nn : 0 ≤ p) : 160 * p ≤ 256 * p := by
  have : (160 : ℝ) ≤ 256 := by norm_num
  exact mul_le_mul_of_nonneg_right this hp_nn

/-- `128 n⁴ (C₂_sq + C₁C₃) ≤ 256 n⁴ Pbound` when `C₂_sq ≤ Pbound` and `C₁C₃ ≤ Pbound`. -/
lemma lhs_to_Pbound_bound' {n C₂_sq C₁C₃ Pbound : ℝ}
    (hC2sq_le : C₂_sq ≤ Pbound) (hC1C3_le : C₁C₃ ≤ Pbound) :
    128 * n^4 * (C₂_sq + C₁C₃) ≤ 256 * n^4 * Pbound := by
  have h_sum : C₂_sq + C₁C₃ ≤ 2 * Pbound := by linarith
  have h1 : 128 * n^4 * (C₂_sq + C₁C₃) ≤ 128 * n^4 * (2 * Pbound) :=
    mul_le_mul_of_nonneg_left h_sum (by positivity)
  calc 128 * n^4 * (C₂_sq + C₁C₃) ≤ 128 * n^4 * (2 * Pbound) := h1
    _ = 256 * n^4 * Pbound := by ring

/-- `64 n³ C₁ C₂ ≤ 64 n⁴ Pbound` when `C₁, C₂ > 0`, `C₁ C₂ ≤ Pbound` and `n³ ≤ n⁴`. -/
lemma n3_term_bound' {n C₁ C₂ Pbound : ℝ}
    (hC1_pos : 0 < C₁) (hC2_pos : 0 < C₂)
    (hC1C2_le : C₁ * C₂ ≤ Pbound) (hn3_le_n4 : n^3 ≤ n^4) :
    64 * n^3 * C₁ * C₂ ≤ 64 * n^4 * Pbound := by
  have hC1C2_nn : 0 ≤ C₁ * C₂ := mul_nonneg (le_of_lt hC1_pos) (le_of_lt hC2_pos)
  have step1 : 64 * n^3 * (C₁ * C₂) ≤ 64 * n^4 * (C₁ * C₂) := by
    calc 64 * n^3 * (C₁ * C₂) = 64 * (n^3 * (C₁ * C₂)) := by ring
      _ ≤ 64 * (n^4 * (C₁ * C₂)) := by
        apply mul_le_mul_of_nonneg_left
        exact mul_le_mul_of_nonneg_right hn3_le_n4 hC1C2_nn
        norm_num
      _ = 64 * n^4 * (C₁ * C₂) := by ring
  have step2 : 64 * n^4 * (C₁ * C₂) ≤ 64 * n^4 * Pbound :=
    mul_le_mul_of_nonneg_left hC1C2_le (by positivity)
  linarith

/-! ## Product-sum square bounds -/

/-- `(1 + t)² ≤ 4 * (1 + t²)` for `t ≥ 0`.
    Expanding: LHS = 1 + 2t + t², RHS = 4 + 4t².
    Need: 1 + 2t + t² ≤ 4 + 4t², i.e., 2t ≤ 3 + 3t², which holds since (1-t)² ≥ 0 gives t² + 1 ≥ 2t. -/
lemma one_add_sq_le_four_mul {t : ℝ} (_ht : 0 ≤ t) : (1 + t)^2 ≤ 4 * (1 + t^2) := by
  nlinarith [sq_nonneg t, sq_nonneg (1 - t)]

/-- `(1 + a*t)² ≤ (1 + a²)(1 + t)²` for `a, t ≥ 0`.
    Expanding: LHS = 1 + 2at + a²t², RHS = (1 + a²)(1 + 2t + t²)
    = 1 + a² + 2t + 2a²t + t² + a²t².
    Need: 2at ≤ a² + 2t + 2a²t + t² = (a-t)² + 2t(1+a²), which holds since (a-t)² ≥ 0. -/
lemma one_add_mul_sq_le {a t : ℝ} (_ha : 0 ≤ a) (ht : 0 ≤ t) :
    (1 + a * t)^2 ≤ (1 + a^2) * (1 + t)^2 := by
  nlinarith [sq_nonneg (a - t), sq_nonneg a, sq_nonneg t, sq_nonneg (a * t), ht]

/-! ## Polynomial growth product bounds

These lemmas handle products of `(1 + a^m)` terms that arise from polynomial growth bounds. -/

/-- Product of polynomial growth factors: `(1 + a^m1) * (1 + a^m2) ≤ 4 * (1 + a^(m1 + m2))`.
    For a ≤ 1: each factor ≤ 2, so product ≤ 4.
    For a > 1: use 1 + a^m ≤ 2 * a^m, then a^m1 * a^m2 = a^(m1+m2). -/
lemma rpow_growth_prod_le {a m1 m2 : ℝ} (ha : 0 ≤ a) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    (1 + a^m1) * (1 + a^m2) ≤ 4 * (1 + a^(m1 + m2)) := by
  by_cases ha1 : a ≤ 1
  · -- For a ≤ 1: each factor ≤ 2, so product ≤ 4 ≤ 4(1 + a^(m1+m2))
    have h1 : 1 + a^m1 ≤ 2 := by
      have : a^m1 ≤ 1 := Real.rpow_le_one ha ha1 hm1
      linarith
    have h2 : 1 + a^m2 ≤ 2 := by
      have : a^m2 ≤ 1 := Real.rpow_le_one ha ha1 hm2
      linarith
    have h_nonneg1 : 0 ≤ 1 + a^m1 := by linarith [Real.rpow_nonneg ha m1]
    have h_nonneg2 : 0 ≤ 1 + a^m2 := by linarith [Real.rpow_nonneg ha m2]
    calc (1 + a^m1) * (1 + a^m2) ≤ 2 * 2 := by nlinarith
      _ = 4 := by ring
      _ ≤ 4 * (1 + a^(m1 + m2)) := by linarith [Real.rpow_nonneg ha (m1 + m2)]
  · -- For a > 1: use 1 + a^m ≤ 2 * a^m for a ≥ 1
    push Not at ha1
    have ha1' : 1 ≤ a := le_of_lt ha1
    have ha_pos : 0 < a := by linarith
    have ham1 : 1 ≤ a^m1 := Real.one_le_rpow ha1' hm1
    have ham2 : 1 ≤ a^m2 := Real.one_le_rpow ha1' hm2
    calc (1 + a^m1) * (1 + a^m2) ≤ (2 * a^m1) * (2 * a^m2) := by nlinarith
      _ = 4 * (a^m1 * a^m2) := by ring
      _ = 4 * a^(m1 + m2) := by rw [← Real.rpow_add ha_pos]
      _ ≤ 4 * (1 + a^(m1 + m2)) := by linarith

/-- Tight square bound: `(1 + t^m)² ≤ 2 * (1 + t^(2m))` for t, m ≥ 0.
    Proof: (t^m - 1)² ≥ 0 gives 2t^m ≤ 1 + (t^m)², hence
    (1 + t^m)² = 1 + 2t^m + (t^m)² ≤ 2 + 2(t^m)² = 2(1 + t^(2m)). -/
lemma rpow_growth_sq_le_two {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    (1 + t^m)^2 ≤ 2 * (1 + t^(2*m)) := by
  have h_tm_nn : 0 ≤ t^m := Real.rpow_nonneg ht m
  have h_rpow_sq : (t^m)^2 = t^(2*m) := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      by_cases ht0 : t = 0
      · simp [ht0, Real.zero_rpow (ne_of_gt hm_pos),
            Real.zero_rpow (ne_of_gt (by linarith : (0:ℝ) < 2*m))]
      · rw [← Real.rpow_natCast (t^m) 2, ← Real.rpow_mul ht, mul_comm 2 m]; ring_nf
  have h_key : (t^m - 1)^2 ≥ 0 := sq_nonneg _
  have h_expand : (t^m - 1)^2 = (t^m)^2 - 2 * t^m + 1 := by ring
  have h_ineq : 2 * t^m ≤ 1 + (t^m)^2 := by linarith [h_key, h_expand]
  calc (1 + t^m)^2 = 1 + 2 * t^m + (t^m)^2 := by ring
    _ ≤ 1 + (1 + (t^m)^2) + (t^m)^2 := by linarith [h_ineq]
    _ = 2 + 2 * (t^m)^2 := by ring
    _ = 2 * (1 + (t^m)^2) := by ring
    _ = 2 * (1 + t^(2*m)) := by rw [h_rpow_sq]

/-- Square of a polynomial growth factor: `(1 + a^m)² ≤ 4 * (1 + a^(2*m))` for `a, m ≥ 0`. -/
lemma rpow_growth_sq_le {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    (1 + a^m)^2 ≤ 4 * (1 + a^(2*m)) := by
  by_cases ha1 : a ≤ 1
  · have h1 : 1 + a^m ≤ 2 := by
      have : a^m ≤ 1 := Real.rpow_le_one ha ha1 hm
      linarith
    have h0 : 0 ≤ a^m := Real.rpow_nonneg ha m
    calc (1 + a^m)^2 ≤ 2^2 := sq_le_sq' (by linarith) h1
      _ = 4 := by ring
      _ ≤ 4 * (1 + a^(2*m)) := by linarith [Real.rpow_nonneg ha (2*m)]
  · push Not at ha1
    have ha_pos : 0 < a := zero_lt_one.trans ha1
    have ham : 1 ≤ a^m := Real.one_le_rpow (le_of_lt ha1) hm
    calc (1 + a^m)^2 ≤ (2 * a^m)^2 := by nlinarith
      _ = 4 * (a^m)^2 := by ring
      _ = 4 * a^(2*m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha_pos)]; ring_nf
      _ ≤ 4 * (1 + a^(2*m)) := by linarith

/-- Exponent monotonicity for polynomial growth: `1 + a^e ≤ 2 * (1 + a^M)` when `a ≥ 0` and
`0 ≤ e ≤ M`. -/
lemma rpow_growth_exp_mono {a e M : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (heM : e ≤ M) :
    1 + a^e ≤ 2 * (1 + a^M) := by
  by_cases ha1 : a ≤ 1
  · have h1 : a^e ≤ 1 := Real.rpow_le_one ha ha1 he
    have h2 : 0 ≤ a^M := Real.rpow_nonneg ha M
    linarith
  · push Not at ha1
    have h1 : a^e ≤ a^M := Real.rpow_le_rpow_of_exponent_le (le_of_lt ha1) heM
    have h2 : 0 ≤ a^M := Real.rpow_nonneg ha M
    linarith

/-- `1 + a * b ≤ (1 + a) * (1 + b)` when `a, b ≥ 0`.
    Proof: expand RHS to `1 + a + b + ab ≥ 1 + ab` since `a, b ≥ 0`. -/
lemma one_add_mul_le_one_add_mul_one_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + a * b ≤ (1 + a) * (1 + b) := by
  have expand : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
  linarith

/-- `a * b ≤ (a + 1) * b` when `b ≥ 0`. -/
lemma mul_le_add_one_mul {a b : ℝ} (hb : 0 ≤ b) :
    a * b ≤ (a + 1) * b := by nlinarith

/-- `1 + 2 * x ≤ 3 * (1 + x)` when `x ≥ 0`.
    Expands to: `1 + 2x ≤ 3 + 3x`, i.e., `0 ≤ 2 + x`, always true when `x ≥ 0`. -/
lemma one_add_two_mul_le_three_mul_one_add {x : ℝ} (hx : 0 ≤ x) :
    1 + 2 * x ≤ 3 * (1 + x) := by linarith

/-- `a + b * y ≤ (a + b + 1) * y` when `a ≥ 0`, `y ≥ 1`.
    This arises from polynomial growth bounds.
    Proof: Need `a ≤ (a + b + 1)*y - b*y = a*y + y`, i.e., `a*(1-y) ≤ y`.
    Since `y ≥ 1`, we have `1-y ≤ 0` and `a ≥ 0`, so `a*(1-y) ≤ 0 ≤ y`. -/
lemma poly_growth_factor_bound {a b y : ℝ} (ha : 0 ≤ a) (hy : 1 ≤ y) :
    a + b * y ≤ (a + b + 1) * y := by nlinarith

/-- `1 ≤ 1 + x` when `x ≥ 0`. -/
lemma one_le_one_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ 1 + x := by linarith

/-- `1 + a + b ≤ 3` when `a ≤ 1` and `b ≤ 1`. -/
lemma one_add_add_le_three {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : 1 + a + b ≤ 3 := by linarith

/-- `x + y ≤ 1 + x + y`. -/
lemma add_le_one_add_add (x y : ℝ) : x + y ≤ 1 + x + y := by linarith

/-- `0 ≤ m + 1` when `m ≥ 0`. -/
lemma add_one_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ m + 1 := by linarith

/-- `1 ≤ m + 1` when `m ≥ 0`. -/
lemma one_le_add_one {m : ℝ} (hm : 0 ≤ m) : 1 ≤ m + 1 := by linarith

/-- `a + b ≤ a + c` when `b ≤ c`. -/
lemma add_le_add_of_le_right {a b c : ℝ} (h : b ≤ c) : a + b ≤ a + c := by linarith

/-- `a + C * x ≤ a + C * y` when `x ≤ y` and `C ≥ 0`. -/
lemma add_mul_le_add_mul {a C x y : ℝ} (hxy : x ≤ y) (hC : 0 ≤ C) : a + C * x ≤ a + C * y := by
  have h := mul_le_mul_of_nonneg_left hxy hC
  linarith

/-- `m + 1 ≠ 0` when `m ≥ 0`. -/
lemma add_one_ne_zero {m : ℝ} (hm : 0 ≤ m) : m + 1 ≠ 0 := by linarith

/-- `a ≤ a + b + 1` when `b ≥ 0`. -/
lemma self_le_add_add_one {a b : ℝ} (hb : 0 ≤ b) : a ≤ a + b + 1 := by linarith

/-- `b ≤ 1` when `a + b = 1` and `a ≥ 0`. -/
lemma le_one_of_add_eq_one {a b : ℝ} (hab : a + b = 1) (ha : 0 ≤ a) : b ≤ 1 := by linarith

/-- `1 + x ≤ 1 + y` when `x ≤ y`. -/
lemma one_add_le_one_add {x y : ℝ} (hxy : x ≤ y) : 1 + x ≤ 1 + y := by linarith

/-- `x ≤ 3 * y` when `x ≤ 3` and `1 ≤ y`. -/
lemma le_three_mul_of_le_three {x y : ℝ} (hx : x ≤ 3) (hy : 1 ≤ y) : x ≤ 3 * y := by linarith

/-- `1 + a + b ≤ 1 + b + b` when `a ≤ b`. -/
lemma one_add_add_le_one_add_add {a b : ℝ} (hab : a ≤ b) : 1 + a + b ≤ 1 + b + b := by linarith

/-- `-a ≤ b` when `a ≥ 0` and `b ≥ 0`. -/
lemma neg_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : -a ≤ b := by linarith

end Gaussian.Arithmetic
