import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Gaussian.Calculus.Arithmetic
import Gaussian.Integrability.PolynomialProduct
/-!
# Elementary bounds for Bakry–Ledoux growth estimates

Real-variable inequalities used when combining polynomial growth bounds in the
Bakry–Ledoux semigroup argument:

* `poly_growth_exponent_mono`, `poly_growth_exponent_mono_half`: for `0 ≤ a` and
  `0 ≤ k ≤ m`, `1 + a^k ≤ 2 * (1 + a^m)`.
* `rho_div_sigma_abs_bound`, `rho_div_sigma_bound_of_mem_Ioo`: `|ρ / σ| ≤ 1 / σ` for
  `0 < σ` and `|ρ| ≤ 1`, and its specialization to `σ = √(1 - ρ²)`.
* `two_var_growth_combine`, `two_var_growth_product`: combining `(1 + a^m)` and `(1 + b^n)`
  into a single bound in `a` and `b`. The product bound lifts both exponents to `max m n`
  and then applies `polyGrowthProductSameExponentBound` from
  `Gaussian.Integrability.PolynomialProduct`; its constant `16` is `2 * 2 * 4`.
* positivity of `1 + a^m` and `1 + a^m + b^n`, and the comparison of four exponents with
  their maximum.
-/

namespace Gaussian.BakryLedouxHelpers

open Real

noncomputable section

/-! ## Exponent monotonicity bounds -/

/-- `1 + a^k ≤ 2 (1 + a^m)` for `a ≥ 0` and `0 ≤ k ≤ m`.

This is used when replacing several polynomial growth exponents by their maximum.
-/
lemma poly_growth_exponent_mono (a k m : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) (hkm : k ≤ m) (_hm : 0 ≤ m) :
    (1 + a ^ k) ≤ 2 * (1 + a ^ m) := by
  by_cases ha1 : a ≤ 1
  · -- For a ≤ 1: a^k ≤ 1, so 1 + a^k ≤ 2 ≤ 2 * (1 + a^m)
    have hak : a ^ k ≤ 1 := Real.rpow_le_one ha ha1 hk
    have ham_nn : 0 ≤ a ^ m := Real.rpow_nonneg ha m
    linarith
  · -- For a > 1: a^k ≤ a^m since k ≤ m.
    push Not at ha1
    have hexp : a ^ k ≤ a ^ m := Real.rpow_le_rpow_of_exponent_le (le_of_lt ha1) hkm
    have ham_nn : 0 ≤ a ^ m := Real.rpow_nonneg ha m
    linarith

/-- `1 + a^k ≤ 2 (1 + a^(m/2))` for `a ≥ 0` and `0 ≤ k ≤ m/2`. -/
lemma poly_growth_exponent_mono_half (a k m : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) (hkm : k ≤ m / 2)
    (_hm : 0 ≤ m) :
    (1 + a ^ k) ≤ 2 * (1 + a ^ (m / 2)) := by
  apply poly_growth_exponent_mono a k (m / 2) ha hk hkm (by linarith)

/-! ## Correlation coefficient bounds -/

/-- `|ρ / σ| ≤ 1 / σ` for `σ > 0` and `|ρ| ≤ 1`. -/
lemma rho_div_sigma_abs_bound (ρ σ : ℝ) (hσ : 0 < σ) (hρ : |ρ| ≤ 1) :
    |ρ / σ| ≤ 1 / σ := by
  rw [abs_div, abs_of_pos hσ]
  apply div_le_div_of_nonneg_right hρ (le_of_lt hσ)

/-- `|ρ / σ| ≤ 1 / σ` when `0 < ρ < 1` and `σ = √(1 - ρ²)`. -/
lemma rho_div_sigma_bound_of_mem_Ioo (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let σ := Real.sqrt (1 - ρ ^ 2)
    |ρ / σ| ≤ 1 / σ := by
  intro σ
  have hσ_pos : 0 < σ := sigma_pos_of_mem_Ioo ρ hρ
  rw [abs_div, abs_of_pos hσ_pos, abs_of_pos hρ.1]
  apply div_le_div_of_nonneg_right (le_of_lt hρ.2) (le_of_lt hσ_pos)

/-! ## Two-variable growth combinations -/

/-- For combining polynomial growth in two variables:
    `(1 + a^m) + (1 + b^m) ≤ 2 * (1 + a^m + b^m)` -/
lemma two_var_growth_combine (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hm : 0 ≤ m) :
    (1 + a ^ m) + (1 + b ^ m) ≤ 2 * (1 + a ^ m + b ^ m) := by
  linarith [Real.rpow_nonneg ha m, Real.rpow_nonneg hb m]

/-- Upper bound: `(1 + a^m) * (1 + b^n) ≤ 16 * (1 + a^(2*max m n) + b^(2*max m n))`.

The constant 16 is 2 * 2 (lifting to the common exponent) times 4 (product bound).
For tighter constants in specific cases, use `polyGrowthProductSameExponentBound` directly. -/
lemma two_var_growth_product (a b m n : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (1 + a ^ m) * (1 + b ^ n) ≤ 16 * (1 + a ^ (2 * max m n) + b ^ (2 * max m n)) := by
  let k := max m n
  have hk : 0 ≤ k := le_max_of_le_left hm
  -- First lift to common exponent k
  have ham : (1 + a ^ m) ≤ 2 * (1 + a ^ k) := poly_growth_exponent_mono a m k ha hm (le_max_left _ _) hk
  have hbn : (1 + b ^ n) ≤ 2 * (1 + b ^ k) := poly_growth_exponent_mono b n k hb hn (le_max_right _ _) hk
  -- Then apply product bound
  have hprod := polyGrowthProductSameExponentBound a b k ha hb hk
  calc (1 + a ^ m) * (1 + b ^ n)
    _ ≤ (2 * (1 + a ^ k)) * (2 * (1 + b ^ k)) := by
        apply mul_le_mul ham hbn
        · linarith [Real.rpow_nonneg hb n]
        · linarith [Real.rpow_nonneg ha m]
    _ = 4 * ((1 + a ^ k) * (1 + b ^ k)) := by ring
    _ ≤ 4 * (4 * (1 + a ^ (2 * k) + b ^ (2 * k))) := by
        apply mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)
    _ = 16 * (1 + a ^ (2 * k) + b ^ (2 * k)) := by ring
    _ = 16 * (1 + a ^ (2 * max m n) + b ^ (2 * max m n)) := by simp [k]

/-! ## Positivity of `rpow` expressions -/

/-- `0 ≤ a^m` for `a ≥ 0`. -/
lemma rpow_nonneg' (a m : ℝ) (ha : 0 ≤ a) : 0 ≤ a ^ m := Real.rpow_nonneg ha m

/-- `0 ≤ 1 + a^m` for `a ≥ 0`. -/
lemma one_add_rpow_nonneg (a m : ℝ) (ha : 0 ≤ a) : 0 ≤ 1 + a ^ m := by
  linarith [Real.rpow_nonneg ha m]

/-- `0 ≤ 1 + a^m + b^n` for `a, b ≥ 0`. -/
lemma one_add_two_rpow_nonneg (a b m n : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 1 + a ^ m + b ^ n := by
  linarith [Real.rpow_nonneg ha m, Real.rpow_nonneg hb n]

/-! ## Maximum of four exponents -/

/-- `0 ≤ max (max m₁ m₂) (max m₃ m₄)` for nonnegative exponents. -/
lemma max4_nonneg (m₁ m₂ m₃ m₄ : ℝ) (h₁ : 0 ≤ m₁) (_h₂ : 0 ≤ m₂) (_h₃ : 0 ≤ m₃) (_h₄ : 0 ≤ m₄) :
    0 ≤ max (max m₁ m₂) (max m₃ m₄) := by
  apply le_max_of_le_left
  apply le_max_of_le_left h₁

/-- `m₁ ≤ max (max m₁ m₂) (max m₃ m₄)`; `m2_le_max4`, `m3_le_max4`, `m4_le_max4` are the analogues
for the other three exponents. -/
lemma m1_le_max4 (m₁ m₂ m₃ m₄ : ℝ) : m₁ ≤ max (max m₁ m₂) (max m₃ m₄) :=
  le_trans (le_max_left m₁ m₂) (le_max_left _ _)

lemma m2_le_max4 (m₁ m₂ m₃ m₄ : ℝ) : m₂ ≤ max (max m₁ m₂) (max m₃ m₄) :=
  le_trans (le_max_right m₁ m₂) (le_max_left _ _)

lemma m3_le_max4 (m₁ m₂ m₃ m₄ : ℝ) : m₃ ≤ max (max m₁ m₂) (max m₃ m₄) :=
  le_trans (le_max_left m₃ m₄) (le_max_right _ _)

lemma m4_le_max4 (m₁ m₂ m₃ m₄ : ℝ) : m₄ ≤ max (max m₁ m₂) (max m₃ m₄) :=
  le_trans (le_max_right m₃ m₄) (le_max_right _ _)

end

end Gaussian.BakryLedouxHelpers
