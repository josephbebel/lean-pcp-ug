import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Elementary inequalities for Gaussian integration by parts

Elementary real inequalities used by the Gaussian integration-by-parts proofs under polynomial
growth, stated as separate lemmas so that each `linarith`/`nlinarith` call is elaborated on its
own. -/

namespace Gaussian
open Real in
/-- For `n ≥ 1` and `S ≥ 0`: `2 + S ≤ (1 + n) * (1 + S)`. -/
lemma two_add_le_one_add_n_mul_one_add {n : ℕ} (hn : 1 ≤ n) (S : ℝ) (hS : 0 ≤ S) :
    2 + S ≤ (1 + n) * (1 + S) := by
  have hn' : (2 : ℝ) ≤ 1 + n := by exact_mod_cast Nat.add_comm 1 n ▸ Nat.add_le_add_right hn 1
  nlinarith [hS]

/-- For `n ≥ 0` and `S ≥ 0`: `1 + n + S ≤ (n + 1) * (1 + S)`. -/
lemma one_add_n_add_le_n_add_one_mul {n : ℕ} (S : ℝ) (hS : 0 ≤ S) :
    1 + (n : ℝ) + S ≤ ((n : ℝ) + 1) * (1 + S) := by
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [hn_nn, hS]

/-- For `0 < C`: `0 ≤ C`. -/
lemma _root_.nonneg_of_pos {C : ℝ} (hC : 0 < C) : 0 ≤ C := le_of_lt hC

/-- `0 ≤ 2^m` for every real `m`. -/
lemma two_rpow_nonneg (m : ℝ) : 0 ≤ (2 : ℝ)^m := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m

/-- `1 ≤ 1 + 2^m` for every real `m`. -/
lemma one_le_one_add_two_rpow (m : ℝ) : 1 ≤ 1 + (2 : ℝ)^m := by
  linarith [two_rpow_nonneg m]

/-- `0 ≤ 1 + 2^m` for every real `m`. -/
lemma one_add_two_rpow_nonneg (m : ℝ) : 0 ≤ 1 + (2 : ℝ)^m := by
  linarith [two_rpow_nonneg m]

/-- For `|t| ≤ 1` and `0 ≤ m`: `|t| * |t|^m ≤ |t|`. -/
lemma abs_mul_abs_rpow_le_abs {t m : ℝ} (ht : |t| ≤ 1) (hm_nn : 0 ≤ m) :
    |t| * |t|^m ≤ |t| := by
  have ht_nn : 0 ≤ |t| := abs_nonneg t
  have ht_rpow_nn : 0 ≤ |t|^m := Real.rpow_nonneg ht_nn m
  have h1 : |t|^m ≤ 1 := Real.rpow_le_one ht_nn ht hm_nn
  nlinarith [ht_nn, h1, ht_rpow_nn]

/-- For `0 < |t|`: `|t| * |t|^m = |t|^(1 + m)`. -/
lemma abs_mul_abs_rpow_eq {t m : ℝ} (ht_pos : 0 < |t|) : |t| * |t|^m = |t|^(1 + m) := by
  have := Real.rpow_add ht_pos 1 m
  simp only [Real.rpow_one] at this
  linarith

/-- Ceiling bound: `(⌈m⌉₊ : ℝ) + 1 > m`. -/
lemma ceil_add_one_gt (m : ℝ) : (Nat.ceil m : ℝ) + 1 > m := by
  have h1 : (Nat.ceil m : ℝ) ≥ m := Nat.le_ceil m
  linarith

/-- `2^m * a ≤ (1 + 2^m) * a` for `a ≥ 0`. -/
lemma two_rpow_mul_le_one_add_two_rpow_mul {m a : ℝ} (ha : 0 ≤ a) :
    (2 : ℝ)^m * a ≤ (1 + (2 : ℝ)^m) * a := by
  have h2m := two_rpow_nonneg m
  nlinarith [mul_nonneg h2m ha]

/-- `0 ≤ C * (1 + 2^m) * (1 + w)` when `C ≥ 0` and `w ≥ 0`. -/
lemma poly_K_nonneg {C m w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) :
    0 ≤ C * (1 + (2 : ℝ)^m) * (1 + w) := by
  have h2m := two_rpow_nonneg m
  apply mul_nonneg (mul_nonneg hC _) _
  · linarith
  · linarith

/-- `0 ≤ C * 2 * (1 + 2^m) * (1 + w)` when `C ≥ 0` and `w ≥ 0`. -/
lemma K2_nonneg {C m w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) :
    0 ≤ C * 2 * (1 + (2 : ℝ)^m) * (1 + w) := by
  have h2m := two_rpow_nonneg m
  apply mul_nonneg (mul_nonneg (mul_nonneg hC (by norm_num)) _) _
  · linarith
  · linarith

/-- Product bound: `C * 2^m * a * b ≤ C * (1 + 2^m) * a * b` for nonnegative terms. -/
lemma _root_.C_two_rpow_mul_le {C m a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C * (2 : ℝ)^m * a * b ≤ C * (1 + (2 : ℝ)^m) * a * b := by
  have h2m := two_rpow_nonneg m
  have h1p2m : 0 ≤ 1 + (2 : ℝ)^m := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith [mul_nonneg hC (mul_nonneg h2m hab), mul_nonneg hC (mul_nonneg h1p2m hab)]

/-- The step bound `1 + x ≤ 2 * (1 + y)` when `x ≤ 1 + y` and `y ≥ 0`. -/
lemma one_add_le_two_mul_one_add {x y : ℝ} (h : x ≤ 1 + y) (hy : 0 ≤ y) : 1 + x ≤ 2 * (1 + y) := by
  linarith

/-- Bound for gradient integrability: given `S ≤ n + T` and `0 ≤ T`,
    `C * (1 + S) ≤ C * (n+1) * (1 + T)`. -/
lemma C_one_add_le_C_n_add_one_mul {C : ℝ} {n : ℕ} {S T : ℝ}
    (hC : 0 ≤ C) (hS_bound : S ≤ (n : ℝ) + T) (hT : 0 ≤ T) :
    C * (1 + S) ≤ C * ((n : ℝ) + 1) * (1 + T) := by
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 1 + S ≤ 1 + n + T := by linarith
  have h2 : 1 + (n : ℝ) + T ≤ ((n : ℝ) + 1) * (1 + T) := one_add_n_add_le_n_add_one_mul T hT
  nlinarith [hC, h1, h2]

/-- `0 ≤ C * (1 + 2^m) * w * t` when `C, w, t ≥ 0`. -/
lemma inner_gradient_nonneg {C m w t : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    0 ≤ C * (1 + (2 : ℝ)^m) * w * t := by
  have h2m := two_rpow_nonneg m
  have h1p2m : 0 ≤ 1 + (2 : ℝ)^m := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg hC h1p2m) hw) ht

/-- `K * (1 + x) ≤ K * 2 * (1 + y)` when `K ≥ 0` and `1 + x ≤ 2 * (1 + y)` (here `x` is
`t_rpow` and `y` is `t_pow`). -/
lemma final_gradient_bound' {K t_rpow t_pow : ℝ}
    (hK : 0 ≤ K) (ht_rpow : 0 ≤ t_rpow) (h_step : 1 + t_rpow ≤ 2 * (1 + t_pow)) :
    K * (1 + t_rpow) ≤ K * 2 * (1 + t_pow) := by
  have h1 : 0 ≤ 1 + t_rpow := by linarith
  nlinarith [mul_nonneg hK h1]

/-- For `0 ≤ m`, we have `-1 < m`. -/
lemma neg_one_lt_of_nonneg {m : ℝ} (hm : 0 ≤ m) : (-1 : ℝ) < m := by linarith

/-- For `0 ≤ m`, we have `-1 < 1 + m`. -/
lemma neg_one_lt_one_add {m : ℝ} (hm : 0 ≤ m) : (-1 : ℝ) < 1 + m := by linarith

/-- For `0 ≤ m`, we have `-1 < 2 + m`. -/
lemma neg_one_lt_two_add {m : ℝ} (hm : 0 ≤ m) : (-1 : ℝ) < 2 + m := by linarith

/-- `|z| ≤ 1 + |z|` for any real `z`. -/
lemma abs_le_one_add_abs (z : ℝ) : |z| ≤ 1 + |z| := by linarith [abs_nonneg z]

/-- `0 ≤ |z|^m` for every real `m`. -/
lemma rpow_abs_nonneg (z m : ℝ) : 0 ≤ |z|^m := Real.rpow_nonneg (abs_nonneg z) m

/-- `0 ≤ ‖z‖^m` for every real `m`. -/
lemma rpow_norm_nonneg {n : Type*} [NormedAddCommGroup n] (z : n) (m : ℝ) :
    0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m

/-- `0 ≤ 1 + |z|^m` for every real `m`. -/
lemma one_add_rpow_abs_nonneg (z m : ℝ) : 0 ≤ 1 + |z|^m := by
  have := rpow_abs_nonneg z m; linarith

/-- `C * (1 + a) ≤ 2 * C * (1 + a)` when `C > 0` and `a ≥ 0`. -/
lemma C_mul_le_two_C_mul {C a : ℝ} (hC_pos : 0 < C) (ha : 0 ≤ a) :
    C * (1 + a) ≤ 2 * C * (1 + a) := by nlinarith

/-- `2 * C₀ * (1 + a) ≤ 2 * (C₀ + C₁) * (1 + a)` when `C₁ ≥ 0` and `a ≥ 0`. -/
lemma two_C_mul_le_two_sum_C_mul {C₀ C₁ a : ℝ} (hC₁ : 0 ≤ C₁) (ha : 0 ≤ a) :
    2 * C₀ * (1 + a) ≤ 2 * (C₀ + C₁) * (1 + a) := by nlinarith

/-- `C * 2 ≤ (C + C) * 2` when `C > 0`. -/
lemma C_mul_two_le_double_C_two {C : ℝ} (hC_pos : 0 < C) :
    C * 2 ≤ (C + C) * 2 := by nlinarith

/-- `C * (1 + x_m) ≤ (C + C) * (1 + x_2)` when `C > 0`, `x_m ≤ x_2` and `0 ≤ x_2`. -/
lemma C_one_add_rpow_le_double_C_one_add_sq {C : ℝ} {x_m x_2 : ℝ}
    (hC_pos : 0 < C) (hm2 : x_m ≤ x_2) (hx2_nn : 0 ≤ x_2) :
    C * (1 + x_m) ≤ (C + C) * (1 + x_2) := by nlinarith

/-- `C * 2^m * t * w ≤ C * (1 + 2^m) * w * t` for `C, t, w ≥ 0`. -/
lemma C_two_rpow_prod_le {C m t w : ℝ} (hC : 0 ≤ C) (h2m : 0 ≤ (2:ℝ)^m) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t := by
  have h1p2m : 0 ≤ 1 + (2 : ℝ)^m := by linarith
  have heq : C * (2:ℝ)^m * t * w = C * (2:ℝ)^m * w * t := by ring
  rw [heq]
  have h1 : (2:ℝ)^m ≤ 1 + (2:ℝ)^m := by linarith
  calc C * (2:ℝ)^m * w * t ≤ C * (1 + (2:ℝ)^m) * w * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 hC) hw) ht

/-- `S ≤ (n + 1) * S` for `S ≥ 0` and `n : ℕ`. -/
lemma _root_.sum_le_n_add_one_mul_sum {n : ℕ} {S : ℝ} (hS : 0 ≤ S) : S ≤ ((n : ℝ) + 1) * S := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- `0 ≤ 1 + a^m` when `0 ≤ a^m`. -/
lemma one_add_rpow_nonneg' {a m : ℝ} (ha : 0 ≤ a^m) : 0 ≤ 1 + a^m := by linarith

/-- `b = a` from `a - b = 0`. -/
lemma integral_eq_of_sub_eq_zero {a b : ℝ} (h : a - b = 0) : b = a := by linarith

/-- `C₀ * (1 + a) ≤ C₀ * (2 * (1 + b))` when `1 + a ≤ 2 * (1 + b)` and `C₀ > 0`. -/
lemma C_mul_one_add_le_C_mul_two {C₀ a b : ℝ} (hC₀_pos : 0 < C₀)
    (h : 1 + a ≤ 2 * (1 + b)) : C₀ * (1 + a) ≤ C₀ * (2 * (1 + b)) := by nlinarith

/-- `2 * C₀ * (1 + a) ≤ 2 * (C₀ + C₁) * (1 + a)` when `C₁ > 0` and `a ≥ 0`. -/
lemma two_C₀_le_two_sum {C₀ C₁ a : ℝ} (hC₁_pos : 0 < C₁) (ha : 0 ≤ a) :
    2 * C₀ * (1 + a) ≤ 2 * (C₀ + C₁) * (1 + a) := by nlinarith

/-- `2 * C₁ * (1 + a) ≤ 2 * (C₀ + C₁) * (1 + a)` when `C₀ > 0` and `a ≥ 0`. -/
lemma two_C₁_le_two_sum {C₀ C₁ a : ℝ} (hC₀_pos : 0 < C₀) (ha : 0 ≤ a) :
    2 * C₁ * (1 + a) ≤ 2 * (C₀ + C₁) * (1 + a) := by nlinarith

/-- `C * (1 + 1) ≤ bound` when `C * 2 ≤ bound`. Used in the `m ≤ 2` case. -/
lemma C_mul_two_le_bound {C bound : ℝ} (h : C * 2 ≤ bound) :
    C * (1 + 1) ≤ bound := by linarith

/-- `C * 2 ≤ (C + C) * (1 + x²)` when `C > 0` and `0 ≤ x²`. -/
lemma C_two_le_double_C_one_add_sq {C x_sq : ℝ} (hC_pos : 0 < C)
    (hx_nn : 0 ≤ x_sq) : C * 2 ≤ (C + C) * (1 + x_sq) := by nlinarith

/-- `C * (1 + a) ≤ (C + C) * (1 + a)` when `C > 0` and `a ≥ 0`. -/
lemma _root_.C_le_double_C {C a : ℝ} (hC_pos : 0 < C) (ha : 0 ≤ a) :
    C * (1 + a) ≤ (C + C) * (1 + a) := by nlinarith

/-- `1 + a ≤ 2 + S` when `a ≤ 1 + S`. -/
lemma one_add_norm_le {norm_final S : ℝ} (h : norm_final ≤ 1 + S) :
    1 + norm_final ≤ 2 + S := by linarith

/-- `C * a * b ≤ C * c * b` when `a ≤ c`, `C ≥ 0` and `b ≥ 0`. -/
lemma C_mul_le_C_mul {C a b c : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (h : a ≤ c) :
    C * a * b ≤ C * c * b := by
  apply mul_le_mul_of_nonneg_right _ hb
  exact mul_le_mul_of_nonneg_left h hC

/-- `|t|^k ≤ |t| + |t|^k` for any `k`. -/
lemma pow_le_abs_add_pow {t : ℝ} {k : ℕ} : |t|^k ≤ |t| + |t|^k := by
  linarith [abs_nonneg t]

/-- `1 + m ≤ k` when `k = ⌈m⌉₊ + 1`. -/
lemma _root_.one_add_m_le_ceil_add_one {m : ℝ} {k : ℕ} (hk : k = Nat.ceil m + 1) :
    1 + m ≤ (k : ℝ) := by
  simp only [hk, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil m]

/-- `C * (a + b) ≤ C * (a + c)` when `b ≤ c` and `C ≥ 0`. -/
lemma C_mul_add_le {C a b c : ℝ} (hC : 0 ≤ C) (h : b ≤ c) :
    C * (a + b) ≤ C * (a + c) := by nlinarith

/-- Expansion bound for the `t * g (update ·)` estimates: with `C, ht, htk, hw ≥ 0` and
`h2m ≤ h1p2m`, replacing `h2m` by `h1p2m` in the cross terms and adding the nonnegative term
`C * h1p2m * hw * htk` gives an upper bound. -/
lemma t_g_update_nlinarith {C h1p2m h2m ht htk hw : ℝ}
    (hC : 0 ≤ C) (h1p2m_nn : 0 ≤ h1p2m)
    (ht_nn : 0 ≤ ht) (htk_nn : 0 ≤ htk) (hw_nn : 0 ≤ hw)
    (h2m_le : h2m ≤ h1p2m) :
    C * (h1p2m * ht + h2m * ht * hw + h2m * htk) ≤
    C * h1p2m * ht + C * h1p2m * htk + C * h1p2m * hw * ht + C * h1p2m * hw * htk := by
  have h1 : C * h2m * ht * hw ≤ C * h1p2m * ht * hw := by
    have hthw : 0 ≤ ht * hw := mul_nonneg ht_nn hw_nn
    have heq1 : C * h2m * ht * hw = C * h2m * (ht * hw) := by ring
    have heq2 : C * h1p2m * ht * hw = C * h1p2m * (ht * hw) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_le hC) hthw
  have h2 : C * h2m * htk ≤ C * h1p2m * htk :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_le hC) htk_nn
  have h3 : 0 ≤ C * h1p2m * hw * htk := mul_nonneg (mul_nonneg (mul_nonneg hC h1p2m_nn) hw_nn) htk_nn
  have hLHS : C * (h1p2m * ht + h2m * ht * hw + h2m * htk) =
      C * h1p2m * ht + C * h2m * ht * hw + C * h2m * htk := by ring
  rw [hLHS]
  linarith

/-- `1 ≤ n` implies `1 ≤ (n : ℝ)`. -/
lemma one_le_cast {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ n := by exact_mod_cast hn

/-- `S ≤ 1 + S` for any `S`. -/
lemma le_one_add_self (S : ℝ) : S ≤ 1 + S := by linarith

/-- `1 + n + S ≤ (n + 1) * (1 + S)` for `n : ℕ` and `S ≥ 0`. -/
lemma one_n_S_le_prod {n : ℕ} {S : ℝ} (hS : 0 ≤ S) :
    1 + (n : ℝ) + S ≤ ((n : ℝ) + 1) * (1 + S) := by
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [hn_nn, hS]

/-- `C * (1 + n + S) ≤ C * (n + 1) * (1 + S)` for `n : ℕ`, `S ≥ 0` and `C ≥ 0`. -/
lemma C_one_n_S_le_C_prod {C : ℝ} {n : ℕ} {S : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) :
    C * (1 + (n : ℝ) + S) ≤ C * ((n : ℝ) + 1) * (1 + S) := by
  have h : 1 + (n : ℝ) + S ≤ ((n : ℝ) + 1) * (1 + S) := one_n_S_le_prod (n := n) hS
  nlinarith [hC, h]

/-- `1 + h2m * (a + b) ≤ (1 + h2m) * (1 + a + b)` for `h2m, a, b ≥ 0` (used with `h2m = 2^m`). -/
lemma one_add_two_rpow_mul_le {h2m a b : ℝ} (h2m_nn : 0 ≤ h2m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + h2m * (a + b) ≤ (1 + h2m) * (1 + a + b) := by nlinarith

/-- `1 + a + b ≤ (1 + a) * (1 + b)` for `a, b ≥ 0`. -/
lemma one_add_add_le_one_prod {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + a + b ≤ (1 + a) * (1 + b) := by nlinarith [mul_nonneg ha hb]

/-- `1 + a ≤ 2 * (1 + b)` when `a ≤ 1 + b` and `b ≥ 0`. -/
lemma one_add_le_two_one_add {a b : ℝ} (h : a ≤ 1 + b) (hb : 0 ≤ b) : 1 + a ≤ 2 * (1 + b) := by linarith

/-- `C * (1 + h2m * (a + b)) ≤ C * (1 + h2m) * (1 + a) * (1 + b)` for `C, h2m, a, b ≥ 0`
(used with `h2m = 2^m`). -/
lemma C_section_growth {C h2m a b : ℝ} (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C * (1 + h2m * (a + b)) ≤ C * (1 + h2m) * (1 + a) * (1 + b) := by
  have h1 : 1 + h2m * (a + b) ≤ (1 + h2m) * (1 + a + b) := one_add_two_rpow_mul_le h2m_nn ha hb
  have h2 : (1 + h2m) * (1 + a + b) ≤ (1 + h2m) * (1 + a) * (1 + b) := by
    have h3 : 1 + a + b ≤ (1 + a) * (1 + b) := one_add_add_le_one_prod ha hb
    nlinarith [h2m_nn]
  nlinarith [hC, h1, h2]

/-- `C * h1p2m * (1 + a) * (1 + b) ≤ C * h1p2m * (1 + a) * (2 * (1 + c))` when
`1 + b ≤ 2 * (1 + c)` and `C, h1p2m, a ≥ 0` (used with `h1p2m = 1 + 2^m`). -/
lemma C_section_step3 {C h1p2m a b c : ℝ} (hC : 0 ≤ C) (h1p2m_nn : 0 ≤ h1p2m)
    (ha : 0 ≤ a) (hstep : 1 + b ≤ 2 * (1 + c)) :
    C * h1p2m * (1 + a) * (1 + b) ≤ C * h1p2m * (1 + a) * (2 * (1 + c)) := by
  nlinarith [mul_nonneg hC (mul_nonneg h1p2m_nn (by linarith : 0 ≤ 1 + a))]

/-- `x + y ≤ 2 * C * (1 + B)` when `x ≤ C * (1 + B)` and `y ≤ C * (1 + B)` (applied to
`|g_z t|` and `|deriv g_z t|`). -/
lemma sum_bounds_le_two {gz dg C bound : ℝ} (hgz : gz ≤ C * (1 + bound))
    (hdg : dg ≤ C * (1 + bound)) : gz + dg ≤ 2 * C * (1 + bound) := by linarith

/-- `1 ≤ h2m + h2m * a * b` when `1 ≤ h2m` and `a, b ≥ 0` (used with `h2m = 2^m`). -/
lemma one_le_two_rpow_add_prod {h2m a b : ℝ} (h2m_ge_1 : 1 ≤ h2m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 ≤ h2m + h2m * a * b := by
  have h_prod_nn : 0 ≤ a * b := mul_nonneg ha hb
  linarith [mul_nonneg (by linarith : 0 ≤ h2m) h_prod_nn]

/-- `1 + h2m * a + h2m * b ≤ h2m + h2m * a + h2m * b + h2m * a * b` when `1 ≤ h2m` and
`a, b ≥ 0` (used with `h2m = 2^m`). -/
lemma section_key_ineq {h2m a b : ℝ} (h2m_ge_1 : 1 ≤ h2m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + h2m * a + h2m * b ≤ h2m + h2m * a + h2m * b + h2m * a * b := by
  have h1 := one_le_two_rpow_add_prod h2m_ge_1 ha hb
  linarith

/-- `2 * C * bound ≤ 2 * C * h2m * (1 + a) * (1 + b) * exp_val` when
`bound ≤ h2m * (1 + a) * (1 + b)`, `1 ≤ exp_val` and `C, h2m, a, b ≥ 0` (used with `h2m = 2^m`
and `exp_val` an exponential weight). -/
lemma two_C_bound_le_prod {C h2m a b bound exp_val : ℝ}
    (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : bound ≤ h2m * (1 + a) * (1 + b)) (h_exp : 1 ≤ exp_val) :
    2 * C * bound ≤ 2 * C * h2m * (1 + a) * (1 + b) * exp_val := by
  have h1 : 2 * C * bound ≤ 2 * C * (h2m * (1 + a) * (1 + b)) := by nlinarith
  have h2 : 0 ≤ 2 * C * h2m * (1 + a) * (1 + b) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) h2m_nn) (by linarith))
    linarith
  nlinarith [h1, h2, h_exp]

/-- `0 ≤ 2 * C * h2m * (1 + a) * (1 + b)` for `C, h2m, a, b ≥ 0`. -/
lemma two_C_2m_prod_nonneg {C h2m a b : ℝ} (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ 2 * C * h2m * (1 + a) * (1 + b) := by
  apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) h2m_nn) (by linarith))
  linarith

/-- `a * (1 + b) ≤ a * (1 + b) * E` when `a, b ≥ 0` and `E ≥ 1`. -/
lemma mul_exp_ge_self {a b exp_val : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h_exp : 1 ≤ exp_val) :
    a * (1 + b) ≤ a * (1 + b) * exp_val := by
  have h1 : 0 ≤ a * (1 + b) := mul_nonneg ha (by linarith)
  nlinarith [mul_nonneg h1 (by linarith : 0 ≤ exp_val - 1)]
end Gaussian
