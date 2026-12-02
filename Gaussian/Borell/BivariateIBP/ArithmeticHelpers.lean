import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-!
# Arithmetic and norm bounds for the bivariate integration by parts

Inequalities about the constants `|ρ| + |σ| + 1`, norms of affine combinations `ρx + σz`, and
polynomial-growth envelopes `1 + ‖x‖^m`, used in the growth and integrability estimates for
`F(x, ρx + σz)`. Each is isolated as a lemma to keep `linarith`/`nlinarith` calls small.
-/

lemma K0_nonneg (ρ σ : ℝ) : 0 ≤ |ρ| + |σ| + 1 := by
  nlinarith [abs_nonneg ρ, abs_nonneg σ]

lemma K0_pos (ρ σ : ℝ) : 0 < |ρ| + |σ| + 1 := by
  nlinarith [abs_nonneg ρ, abs_nonneg σ]

lemma K_pos (ρ σ : ℝ) (z : Fin n → ℝ) : 0 < |ρ| + |σ| * ‖z‖ + 1 := by
  nlinarith [abs_nonneg ρ, abs_nonneg σ, norm_nonneg z]

lemma affine_K_nonneg (ρ σ : ℝ) (z : Fin n → ℝ) : 0 ≤ |ρ| + |σ| * ‖z‖ + 1 :=
  le_of_lt (K_pos ρ σ z)

lemma one_add_abs_nonneg (ρ : ℝ) : 0 ≤ 1 + |ρ| := by
  linarith [abs_nonneg ρ]

lemma one_add_abs_pos (ρ : ℝ) : 0 < 1 + |ρ| := by
  linarith [abs_nonneg ρ]

lemma rpow_K0_nonneg (ρ σ m : ℝ) : 0 ≤ (|ρ| + |σ| + 1) ^ m :=
  Real.rpow_nonneg (K0_nonneg ρ σ) m

lemma rpow_K_nonneg (ρ σ m : ℝ) (z : Fin n → ℝ) : 0 ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m :=
  Real.rpow_nonneg (affine_K_nonneg ρ σ z) m

lemma rpow_two_nonneg (m : ℝ) : 0 ≤ (2 : ℝ) ^ m :=
  Real.rpow_nonneg (by norm_num) m

lemma mul_rpow_nonneg (ρ σ m : ℝ) : 0 ≤ (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m :=
  mul_nonneg (rpow_two_nonneg m) (rpow_K0_nonneg ρ σ m)

lemma one_add_mul_rpow_nonneg (ρ σ m : ℝ) : 0 ≤ 1 + (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m := by
  linarith [mul_rpow_nonneg ρ σ m]

lemma K_bound_le_K0_mul (ρ σ : ℝ) (z : Fin n → ℝ) (hz : ‖z‖ ≤ 1) :
    |ρ| + |σ| * ‖z‖ + 1 ≤ |ρ| + |σ| + 1 := by
  have h1 : |σ| * ‖z‖ ≤ |σ| * 1 := by nlinarith [hz, abs_nonneg σ]
  nlinarith

lemma K_bound_le_K0_mul' (ρ σ : ℝ) (z : Fin n → ℝ) (hz : 1 ≤ ‖z‖) :
    |ρ| + |σ| * ‖z‖ + 1 ≤ (|ρ| + |σ| + 1) * ‖z‖ := by
  have hρ : |ρ| ≤ |ρ| * ‖z‖ := by nlinarith [hz, abs_nonneg ρ]
  nlinarith [hρ, abs_nonneg σ]

lemma abs_mul_le (ρ : ℝ) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) : |ρ| * ‖x‖ ≤ |ρ| := by
  nlinarith [abs_nonneg ρ, norm_nonneg x]

lemma x_bound_le_two (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) : ‖x‖ + 1 ≤ 2 := by linarith

lemma x_bound_le_two_mul (x : Fin n → ℝ) (hx : 1 ≤ ‖x‖) : ‖x‖ + 1 ≤ 2 * ‖x‖ := by
  nlinarith [hx]

lemma extra_nonneg (ρ σ : ℝ) (x z : Fin n → ℝ) :
    0 ≤ (|σ| * ‖z‖) * ‖x‖ + ‖x‖ + |ρ| + 1 := by
  have h1 : 0 ≤ (|σ| * ‖z‖) * ‖x‖ := by positivity
  have h2 : 0 ≤ ‖x‖ := norm_nonneg x
  have h3 : 0 ≤ |ρ| := abs_nonneg ρ
  nlinarith

/-- `a + |ρ| b ≤ (1 + |ρ|)(a + b)` for nonnegative `a`, `b`. -/
lemma add_abs_mul_bound (ρ : ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + |ρ| * b ≤ (1 + |ρ|) * (a + b) := by
  have h := abs_nonneg ρ
  nlinarith

/-- `x ≤ k x` for `1 ≤ k` and `0 ≤ x`. -/
lemma le_mul_of_one_le_of_nonneg' (k x : ℝ) (hk : 1 ≤ k) (hx : 0 ≤ x) : x ≤ k * x := by
  nlinarith

/-- `‖x‖ (1 + ‖x‖^m) ≤ 2 (1 + ‖x‖^{m+1})` for `m ≥ 0`. -/
lemma x_mul_one_add_rpow_bound (m : ℝ) (hm : 0 ≤ m) (x : Fin n → ℝ) :
    ‖x‖ * (1 + ‖x‖ ^ m) ≤ 2 * (1 + ‖x‖ ^ (m + 1)) := by
  have hxnn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpow_eq : ‖x‖ * ‖x‖ ^ m = ‖x‖ ^ (m + 1) := by
    have h := Real.rpow_add_of_nonneg hxnn hm (by norm_num : 0 ≤ (1 : ℝ))
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using h.symm
  have hrewrite : ‖x‖ * (1 + ‖x‖ ^ m) = ‖x‖ + ‖x‖ ^ (m + 1) := by simp [mul_add, hpow_eq]
  have hm1_nn : 0 ≤ m + 1 := by linarith
  by_cases hx : ‖x‖ ≤ 1
  · have hpow : ‖x‖ ^ (m + 1) ≤ 1 := Real.rpow_le_one hxnn hx hm1_nn
    have h1 : ‖x‖ + ‖x‖ ^ (m + 1) ≤ 2 := by linarith [hpow, hx]
    have hxpow : 0 ≤ ‖x‖ ^ (m + 1) := Real.rpow_nonneg hxnn (m + 1)
    calc ‖x‖ * (1 + ‖x‖ ^ m) = ‖x‖ + ‖x‖ ^ (m + 1) := hrewrite
      _ ≤ 2 := h1
      _ ≤ 2 * (1 + ‖x‖ ^ (m + 1)) := by linarith [hxpow]
  · push Not at hx
    have hx1 : 1 ≤ ‖x‖ := le_of_lt hx
    have hle : ‖x‖ ≤ ‖x‖ ^ (m + 1) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 : ℝ) ≤ m + 1)
      simpa [Real.rpow_one] using h
    have hxpow : 0 ≤ ‖x‖ ^ (m + 1) := Real.rpow_nonneg hxnn (m + 1)
    calc ‖x‖ * (1 + ‖x‖ ^ m) = ‖x‖ + ‖x‖ ^ (m + 1) := hrewrite
      _ ≤ 2 * ‖x‖ ^ (m + 1) := by linarith [hle]
      _ ≤ 2 * (1 + ‖x‖ ^ (m + 1)) := by linarith [hxpow]

lemma K_mul_bound (ρ σ : ℝ) (x z : Fin n → ℝ) :
    |ρ| * ‖x‖ + |σ| * ‖z‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1) := by
  have h := extra_nonneg ρ σ x z
  linarith [h]

/-- `‖ρx + σz‖ ≤ |ρ| ‖x‖ + |σ| ‖z‖`. -/
lemma y_smul_norm_bound (ρ σ : ℝ) (x z : Fin n → ℝ) :
    ‖ρ • x + σ • z‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ :=
  calc ‖ρ • x + σ • z‖
      ≤ ‖ρ • x‖ + ‖σ • z‖ := norm_add_le _ _
    _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp only [norm_smul, Real.norm_eq_abs]

/-- `‖fun j => ρ * x j + σ * z j‖ ≤ |ρ| ‖x‖ + |σ| ‖z‖`, the pointwise form of
`y_smul_norm_bound`. -/
lemma y_pointwise_norm_bound (ρ σ : ℝ) (x z : Fin n → ℝ) :
    ‖fun j => ρ * x j + σ * z j‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by
  have h_eq : (fun j => ρ * x j + σ * z j) = ρ • x + σ • z := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h_eq]
  exact y_smul_norm_bound ρ σ x z

lemma rpow_K_mul_bound (ρ σ m : ℝ) (hm : 0 ≤ m) (z : Fin n → ℝ) :
    (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m ≤
    (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m * (1 + ‖z‖ ^ m) := by
  by_cases hz : ‖z‖ ≤ 1
  · have hK_le := K_bound_le_K0_mul ρ σ z hz
    have hKpow : (|ρ| + |σ| * ‖z‖ + 1) ^ m ≤ (|ρ| + |σ| + 1) ^ m :=
      Real.rpow_le_rpow (affine_K_nonneg ρ σ z) hK_le hm
    have h2nn := rpow_two_nonneg m
    have hK0nn := rpow_K0_nonneg ρ σ m
    have hzpow : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
    calc (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m
        ≤ (|ρ| + |σ| + 1) ^ m * (2 : ℝ) ^ m := by nlinarith [hKpow, h2nn]
      _ = (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m := by ring
      _ ≤ (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m * (1 + ‖z‖ ^ m) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  · have hz1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
    have hK_le := K_bound_le_K0_mul' ρ σ z hz1
    have hKpow : (|ρ| + |σ| * ‖z‖ + 1) ^ m ≤ ((|ρ| + |σ| + 1) * ‖z‖) ^ m :=
      Real.rpow_le_rpow (affine_K_nonneg ρ σ z) hK_le hm
    have hKpow' : ((|ρ| + |σ| + 1) * ‖z‖) ^ m = (|ρ| + |σ| + 1) ^ m * ‖z‖ ^ m := by
      rw [Real.mul_rpow (K0_nonneg ρ σ) (norm_nonneg z)]
    have h2nn := rpow_two_nonneg m
    have hK0nn := rpow_K0_nonneg ρ σ m
    have hzpow : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
    calc (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m
        ≤ ((|ρ| + |σ| + 1) * ‖z‖) ^ m * (2 : ℝ) ^ m := by nlinarith [hKpow, h2nn]
      _ = (|ρ| + |σ| + 1) ^ m * ‖z‖ ^ m * (2 : ℝ) ^ m := by rw [hKpow']
      _ = (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m * ‖z‖ ^ m := by ring
      _ ≤ (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m * (1 + ‖z‖ ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

/-- `(‖x‖ + 1)^m ≤ 2^m (1 + ‖x‖^m)` for `m ≥ 0`. -/
lemma add_one_rpow_bound (m : ℝ) (hm : 0 ≤ m) (x : Fin n → ℝ) :
    (‖x‖ + 1) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
  by_cases hx : ‖x‖ ≤ 1
  · have h1 := x_bound_le_two x hx
    have hpow : (‖x‖ + 1) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith [norm_nonneg x]) h1 hm
    have hxpow : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
    calc (‖x‖ + 1) ^ m ≤ (2 : ℝ) ^ m := hpow
      _ ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := le_mul_of_one_le_right (rpow_two_nonneg m) (by linarith)
  · have hx1 : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
    have h1 := x_bound_le_two_mul x hx1
    have hpow : (‖x‖ + 1) ^ m ≤ (2 * ‖x‖) ^ m :=
      Real.rpow_le_rpow (by linarith [norm_nonneg x]) h1 hm
    have hpow' : (2 * ‖x‖) ^ m = (2 : ℝ) ^ m * ‖x‖ ^ m := Real.mul_rpow (by norm_num) (norm_nonneg x)
    have hxpow : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
    calc (‖x‖ + 1) ^ m ≤ (2 * ‖x‖) ^ m := hpow
      _ = (2 : ℝ) ^ m * ‖x‖ ^ m := hpow'
      _ ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (rpow_two_nonneg m); linarith

/-- With `y = ρx + σz` (pointwise), `‖y‖^m ≤ K(z)^m 2^m (1 + ‖x‖^m)` for `m ≥ 0`, where
`K(z) = |ρ| + |σ| ‖z‖ + 1`. -/
lemma y_rpow_factored_bound (ρ σ m : ℝ) (hm : 0 ≤ m) (x z : Fin n → ℝ) :
    let y := fun j => ρ * x j + σ * z j
    ‖y‖ ^ m ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
  intro y
  have h_y_norm := y_pointwise_norm_bound ρ σ x z
  have h_y_le : ‖y‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1) :=
    le_trans h_y_norm (K_mul_bound ρ σ x z)
  have h_y_pow : ‖y‖ ^ m ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m * (‖x‖ + 1) ^ m := by
    have h' : ‖y‖ ^ m ≤ ((|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1)) ^ m :=
      Real.rpow_le_rpow (norm_nonneg _) h_y_le hm
    have h'' : ((|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1)) ^ m =
        (|ρ| + |σ| * ‖z‖ + 1) ^ m * (‖x‖ + 1) ^ m :=
      Real.mul_rpow (affine_K_nonneg ρ σ z) (by positivity)
    exact h'.trans_eq h''
  have h_add_one := add_one_rpow_bound m hm x
  calc ‖y‖ ^ m ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m * (‖x‖ + 1) ^ m := h_y_pow
    _ ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m * ((2 : ℝ) ^ m * (1 + ‖x‖ ^ m)) := by
        apply mul_le_mul_of_nonneg_left h_add_one (rpow_K_nonneg ρ σ m z)
    _ = (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by ring

/-- `1 + K(z)^m 2^m ≤ (1 + 2^m K₀^m)(1 + ‖z‖^m)` for `m ≥ 0`, where `K(z) = |ρ| + |σ| ‖z‖ + 1`
and `K₀ = |ρ| + |σ| + 1`. -/
lemma one_add_K_rpow_bound (ρ σ m : ℝ) (hm : 0 ≤ m) (z : Fin n → ℝ) :
    1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m ≤
    (1 + (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m) * (1 + ‖z‖ ^ m) := by
  have hKz := rpow_K_mul_bound ρ σ m hm z
  have hzpow : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
  calc 1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m * (2 : ℝ) ^ m
      ≤ 1 + (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m * (1 + ‖z‖ ^ m) := by linarith [hKz]
    _ ≤ (1 + ‖z‖ ^ m) + (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m * (1 + ‖z‖ ^ m) := by linarith
    _ = (1 + (2 : ℝ) ^ m * (|ρ| + |σ| + 1) ^ m) * (1 + ‖z‖ ^ m) := by ring

/-- If `X ≤ a + |ρ| b`, `a + b ≤ C`, `|ρ| ≤ 1`, `0 ≤ b` and `0 < C`, then `X ≤ (1 + |ρ|) C`. -/
lemma gradient_chain_bound (ρ : ℝ) (hρ : |ρ| ≤ 1) (C : ℝ) (hC : 0 < C)
    (a b X : ℝ) (hb : 0 ≤ b)
    (h_tri : X ≤ a + |ρ| * b)
    (h_bound : a + b ≤ C) :
    X ≤ (1 + |ρ|) * C := by
  have hab : a + |ρ| * b ≤ a + b := by
    have : |ρ| * b ≤ b := mul_le_of_le_one_left hb hρ
    linarith
  have hX : X ≤ C := le_trans (le_trans h_tri hab) h_bound
  calc X ≤ C := hX
    _ ≤ (1 + |ρ|) * C := le_mul_of_one_le_left (le_of_lt hC) (by linarith [abs_nonneg ρ])

/-! ## Positivity of the polynomial growth constant

The constant `K := 1 + 2^m ‖x‖^m + 2^m` appears in the polynomial growth bounds along the
Ornstein–Uhlenbeck path.
-/

/-- `0 < 1 + 2^m ‖x‖^m + 2^m` (stated with the hypothesis `m ≥ 0`). -/
lemma poly_growth_const_K_pos (x : Fin n → ℝ) (m : ℝ) (_hm : 0 ≤ m) :
    0 < 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m := by
  have h2m : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
  have hx : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
  linarith [mul_nonneg h2m hx]

/-- Nonnegative version of `poly_growth_const_K_pos`. -/
lemma poly_growth_const_K_nonneg (x : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    0 ≤ 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m :=
  le_of_lt (poly_growth_const_K_pos x m hm)

/-! ## Interval membership under `s ↦ t - s` -/

/-- If s ∈ (0, t) then t - s ∈ (0, t). -/
lemma Ioo_sub_mem_Ioo {t s : ℝ} (hs : s ∈ Set.Ioo 0 t) : t - s ∈ Set.Ioo 0 t := by
  constructor <;> linarith [hs.1, hs.2]

/-- If s ∈ [0, t] then t - s ∈ [0, t]. -/
lemma Icc_sub_mem_Icc {t s : ℝ} (hs : s ∈ Set.Icc 0 t) : t - s ∈ Set.Icc 0 t := by
  constructor <;> linarith [hs.1, hs.2]

/-! ## Positivity of `1 + ‖z‖^m` -/

/-- `0 ≤ 1 + ‖z‖^m` (stated with the hypothesis `m ≥ 0`). -/
lemma one_add_norm_rpow_nonneg (z : Fin n → ℝ) (m : ℝ) (_hm : 0 ≤ m) :
    0 ≤ 1 + ‖z‖ ^ m := by
  have : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
  linarith

/-- `0 < 1 + ‖z‖^m` (stated with the hypothesis `m ≥ 0`). -/
lemma one_add_norm_rpow_pos (z : Fin n → ℝ) (m : ℝ) (_hm : 0 ≤ m) :
    0 < 1 + ‖z‖ ^ m := by
  have : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
  linarith

/-! ## Positivity of the fderiv growth constant -/

/-- `0 < 1 + n |σ| C K` when `C ≥ 0` and `K ≥ 0`. -/
lemma fderiv_growth_const_pos' (n : ℕ) (σ C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 < 1 + (n : ℝ) * |σ| * C * K := by
  have : 0 ≤ (n : ℝ) * |σ| * C * K := by positivity
  linarith

/-- `0 ≤ 1 + n |σ| C K` when `C ≥ 0` and `K ≥ 0`. -/
lemma fderiv_growth_const_nonneg (n : ℕ) (σ C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ 1 + (n : ℝ) * |σ| * C * K :=
  le_of_lt (fderiv_growth_const_pos' n σ C K hC hK)

/-- If `a ≤ n σ C K · zpow` with `zpow ≥ 0`, then `a ≤ (1 + n σ C K) · zpow`. -/
lemma fderiv_bound_upgrade (n : ℕ) (σ C K zpow a : ℝ)
    (ha : a ≤ (n : ℝ) * σ * C * K * zpow) (hzpow : 0 ≤ zpow) :
    a ≤ (1 + (n : ℝ) * σ * C * K) * zpow := by
  nlinarith

end Gaussian
