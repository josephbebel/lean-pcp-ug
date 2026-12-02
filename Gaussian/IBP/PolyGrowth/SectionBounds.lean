import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Algebra.Order.Chebyshev
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Integrability.QuarterExp
import Gaussian.Linear.Resample
import Gaussian.Calculus.Arithmetic
import ForMathlib.Analysis.FunctionUpdateNorm
import Gaussian.IBP.PolyGrowth.Helpers
import Gaussian.IBP.PolyGrowth.IntegrabilityHelpers
import Gaussian.IBP.PolyGrowth.BoundHelpers
import Gaussian.IBP.PolyGrowth.Arithmetic

/-!
# Section bounds for polynomial-growth Gaussian integration by parts

Real inequalities and calculation chains bounding the one-dimensional sections
`t ↦ g (update w i t)` of a polynomially growing `g`, and the integrands `g φ` and `(g φ)'`
against the Gaussian density `φ`. They supply the growth and integrability hypotheses in
`gaussianIBP_1d_poly` and `gaussianIBP_poly`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ## Bounds on `|t| * |t|^m` by `|t| + |t|^k` -/

/-- When `|t| ≤ 1` and `m ≥ 0`: `|t| * |t|^m ≤ |t|`. -/
lemma abs_mul_rpow_le_abs_small {t m : ℝ} (ht : |t| ≤ 1) (hm : 0 ≤ m) : |t| * |t|^m ≤ |t| :=
  abs_mul_abs_rpow_le_abs ht hm

/-- `|t| ≤ |t| + |t|^k` for every `k : ℕ`. -/
lemma abs_le_abs_add_pow {t : ℝ} {k : ℕ} : |t| ≤ |t| + |t|^k := by
  linarith [pow_nonneg (abs_nonneg t) k]

/-- `1 + m ≤ k` when `k = ⌈m⌉₊ + 1`. -/
lemma one_add_m_le_ceil_add_one (m : ℝ) (k : ℕ) (hk : k = Nat.ceil m + 1) :
    1 + m ≤ (k : ℝ) := by simp only [hk, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil m]

/-- `|t|^e ≤ |t|^(k : ℝ)` implies `|t|^e ≤ |t| + |t|^k`. -/
lemma rpow_le_add_of_le_pow {t : ℝ} {k : ℕ} {e : ℝ} (h : |t|^e ≤ |t|^(k : ℝ)) :
    |t|^e ≤ |t| + |t|^k := by
  have := Real.rpow_natCast |t| k
  linarith [abs_nonneg t]

/-! ## Expansion of the section bound for `t * g (update w i t)` -/

/-- `1 + w ≤ 1 + 2^m * (w + t)` when `w, t ≥ 0` and `2^m ≥ 1`. -/
lemma one_add_w_le_one_add_two_rpow_sum {w t m : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (h2m : 1 ≤ (2:ℝ)^m) :
    1 + w ≤ 1 + (2:ℝ)^m * (w + t) := by nlinarith

/-- `C * 2^m * t * w ≤ C * (1 + 2^m) * w * t` for `C, t, w ≥ 0`. -/
lemma C_two_rpow_mul_le {C t w m : ℝ} (hC : 0 ≤ C) (h1p2m : 0 ≤ 1 + (2:ℝ)^m) (h2m : 0 ≤ (2:ℝ)^m)
    (hw : 0 ≤ w) (ht : 0 ≤ t) :
    C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t := by
  have := mul_nonneg (mul_nonneg hC h1p2m) (mul_nonneg hw ht)
  nlinarith [mul_nonneg hC (mul_nonneg h2m (mul_nonneg ht hw))]

/-- `C * 2^m * tk ≤ C * (1 + 2^m) * tk` for `C, tk ≥ 0`. -/
lemma C_two_rpow_pow_le {C m : ℝ} {tk : ℝ} (hC : 0 ≤ C) (h1p2m : 0 ≤ 1 + (2:ℝ)^m)
    (htk : 0 ≤ tk) : C * (2:ℝ)^m * tk ≤ C * (1 + (2:ℝ)^m) * tk := by
  have := mul_nonneg hC (mul_nonneg h1p2m htk)
  have h2 : C * (1 + (2:ℝ)^m) * tk = C * (2:ℝ)^m * tk + C * tk := by ring
  linarith [mul_nonneg hC htk]

/-- `C (1 + 2^m) t + C 2^m t w + C 2^m tk ≤ C (1 + 2^m)(1 + w)(t + tk)` for `C, t, tk, w ≥ 0`. -/
lemma section_expansion_final {C t tk w m : ℝ} (hC : 0 ≤ C) (h1p2m : 0 ≤ 1 + (2:ℝ)^m)
    (ht : 0 ≤ t) (htk : 0 ≤ tk) (hw : 0 ≤ w) :
    C * (1 + (2:ℝ)^m) * t + C * (2:ℝ)^m * t * w + C * (2:ℝ)^m * tk ≤
    C * (1 + (2:ℝ)^m) * (1 + w) * (t + tk) := by
  have hexp : C * (1 + (2:ℝ)^m) * (1 + w) * (t + tk) =
      C * (1 + (2:ℝ)^m) * t + C * (1 + (2:ℝ)^m) * tk +
      C * (1 + (2:ℝ)^m) * w * t + C * (1 + (2:ℝ)^m) * w * tk := by ring
  rw [hexp]
  have h1 : C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t := by
    have hx : C * (1 + (2:ℝ)^m) * w * t = C * (2:ℝ)^m * t * w + C * w * t := by ring
    linarith [mul_nonneg hC (mul_nonneg hw ht)]
  have h2 : C * (2:ℝ)^m * tk ≤ C * (1 + (2:ℝ)^m) * tk := by
    have hx : C * (1 + (2:ℝ)^m) * tk = C * (2:ℝ)^m * tk + C * tk := by ring
    linarith [mul_nonneg hC htk]
  linarith [mul_nonneg hC (mul_nonneg h1p2m (mul_nonneg hw htk))]

/-! ## Bounds for the right-hand side of the Fubini step -/

/-- `x ≤ n + S` when `x ≤ 1 + S` and `n ≥ 1` (used with `x = ‖z‖^m`, `S = ∑ j, |z j|^k`). -/
lemma rpow_le_n_add_sum_of_le_one_add {z_rpow n sum : ℝ} (h1 : z_rpow ≤ 1 + sum) (hn : 1 ≤ n) :
    z_rpow ≤ n + sum := by linarith

/-- `C * (1 + x) ≤ C * (1 + n + S)` when `x ≤ n + S` and `C ≥ 0`. -/
lemma C_one_add_le_C_one_add_n_sum {C z_rpow n sum : ℝ} (hC : 0 ≤ C) (h : z_rpow ≤ n + sum) :
    C * (1 + z_rpow) ≤ C * (1 + n + sum) := by nlinarith

/-- `S ≤ (n + 1) * S` when `n, S ≥ 0`. -/
lemma sum_le_n_add_one_mul_sum {n sum : ℝ} (hn : 0 ≤ n) (hsum : 0 ≤ sum) :
    sum ≤ (n + 1) * sum := by nlinarith

/-- `1 + n + S ≤ (n + 1) * (1 + S)` when `n, S ≥ 0`. -/
lemma one_add_n_add_sum_le {n sum : ℝ} (hn : 0 ≤ n) (hsum : 0 ≤ sum) :
    1 + n + sum ≤ (n + 1) * (1 + sum) := by
  have h2 : (n + 1) * (1 + sum) = (n + 1) + (n + 1) * sum := by ring
  have h3 : sum ≤ (n + 1) * sum := sum_le_n_add_one_mul_sum hn hsum
  linarith

/-- `C * (1 + n + S) ≤ C * (n + 1) * (1 + S)` when `C, n, S ≥ 0`. -/
lemma C_one_add_n_sum_le_C_n_add_one_mul {C n sum : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n) (hsum : 0 ≤ sum) :
    C * (1 + n + sum) ≤ C * (n + 1) * (1 + sum) := by
  have h := one_add_n_add_sum_le hn hsum
  nlinarith

/-! ## Bounds for the gradient sections -/

/-- `1 + a ≤ 1 + 2^m * (b + a)` when `a ≤ 2^m * (b + a)`. -/
lemma one_add_le_one_add_two_rpow_mul {a b m : ℝ} (h_up : a ≤ (2:ℝ)^m * (b + a)) :
    1 + a ≤ 1 + (2:ℝ)^m * (b + a) := by linarith

/-- `1 + 2^m * (a + b) ≤ (1 + 2^m) * (1 + a + b)` when `a, b ≥ 0`. -/
lemma step1_expansion {a b m : ℝ} (h2m : 0 ≤ (2:ℝ)^m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + (2:ℝ)^m * (a + b) ≤ (1 + (2:ℝ)^m) * (1 + a + b) := by
  have hexp1 : (1 + (2:ℝ)^m) * (1 + a + b) = 1 + a + b + (2:ℝ)^m + (2:ℝ)^m * a + (2:ℝ)^m * b := by ring
  rw [hexp1]; nlinarith

/-- `1 + a + b ≤ (1 + a) * (1 + b)` when `a, b ≥ 0`. -/
lemma step2_expansion {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 + a + b ≤ (1 + a) * (1 + b) := by
  have hexp2 : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
  rw [hexp2]; nlinarith

/-- `1 + am ≤ 2 * (1 + ak)` when `am ≤ 1 + ak` and `ak ≥ 0` (used with `am = |t|^m`,
`ak = |t|^k`). -/
lemma step3_one_add_am_le_two {am ak : ℝ} (h : am ≤ 1 + ak) (hak : 0 ≤ ak) :
    1 + am ≤ 2 * (1 + ak) := by linarith

/-! ## Bounds for the one-dimensional sections in `gaussianIBP_poly` -/

/-- `C * (1 + u) ≤ C * (1 + 2^m * (a + b))` when `u ≤ 2^m * (a + b)` and `C ≥ 0` (used with
`u = ‖update z i t‖^m`). -/
lemma C_update_bound {C up_rpow a b m : ℝ} (hC : 0 ≤ C) (h : up_rpow ≤ (2:ℝ)^m * (a + b)) :
    C * (1 + up_rpow) ≤ C * (1 + (2:ℝ)^m * (a + b)) := by nlinarith

/-- `x + y ≤ 2 * C * (1 + 2^m * (a + b))` when both `x` and `y` are at most
`C * (1 + 2^m * (a + b))` (used with `x = |g z|`, `y = |deriv g z|`). -/
lemma sum_bound_double {g_bd dg_bd C a b m : ℝ} (hg : g_bd ≤ C * (1 + (2:ℝ)^m * (a + b)))
    (hdg : dg_bd ≤ C * (1 + (2:ℝ)^m * (a + b))) :
    g_bd + dg_bd ≤ 2 * C * (1 + (2:ℝ)^m * (a + b)) := by linarith

/-- `1 + 2^m * a + 2^m * b ≤ 2^m + 2^m * a + 2^m * b + 2^m * a * b` when `2^m ≥ 1` and
`a * b ≥ 0`. -/
lemma key_ineq_section {a b m : ℝ} (h2m_ge_1 : 1 ≤ (2:ℝ)^m) (h_prod : 0 ≤ a * b) (h2m : 0 ≤ (2:ℝ)^m) :
    1 + (2:ℝ)^m * a + (2:ℝ)^m * b ≤
    (2:ℝ)^m + (2:ℝ)^m * a + (2:ℝ)^m * b + (2:ℝ)^m * a * b := by
  have h1 : 1 ≤ (2:ℝ)^m + (2:ℝ)^m * a * b := by
    calc 1 ≤ (2:ℝ)^m := h2m_ge_1
      _ ≤ (2:ℝ)^m + (2:ℝ)^m * a * b := by linarith [mul_nonneg h2m h_prod]
  linarith

/-- `2 * C * (1 + 2^m * a + 2^m * b) ≤ 2 * C * (2^m * (1 + a) * (1 + b))`, given `C ≥ 0` and the
inequality of `key_ineq_section`. -/
lemma double_C_bound_le_expand {C a b m : ℝ} (hC : 0 ≤ C)
    (h_key : 1 + (2:ℝ)^m * a + (2:ℝ)^m * b ≤ (2:ℝ)^m + (2:ℝ)^m * a + (2:ℝ)^m * b + (2:ℝ)^m * a * b) :
    2 * C * (1 + (2:ℝ)^m * a + (2:ℝ)^m * b) ≤
    2 * C * ((2:ℝ)^m + (2:ℝ)^m * a + (2:ℝ)^m * b + (2:ℝ)^m * a * b) := by nlinarith

/-- `a ≤ a * E` when `a ≥ 0` and `E ≥ 1` (used with `E = exp(t²/4)`). -/
lemma mul_exp_bound {a exp_val : ℝ} (ha : 0 ≤ a) (hexp : 1 ≤ exp_val) : a ≤ a * exp_val := by
  nlinarith

/-- `1 + u ≤ 1 + 2^m * (w + t)` from `u ≤ 2^m * (w + t)`. -/
lemma one_add_up_le_one_add_two_rpow {up w t m : ℝ} (h : up ≤ (2:ℝ)^m * (w + t)) :
    1 + up ≤ 1 + (2:ℝ)^m * (w + t) := by linarith

/-- `C * 2^m * t * w ≤ C * (1 + 2^m) * w * t` for `C, t, w ≥ 0`. -/
lemma C_two_rpow_t_w_le {C t w m : ℝ} (hC : 0 ≤ C) (h2m : 0 ≤ (2:ℝ)^m)
    (ht : 0 ≤ t) (hw : 0 ≤ w) :
    C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t := by
  have h1p2m : 0 ≤ 1 + (2:ℝ)^m := by linarith
  have hx : C * (1 + (2:ℝ)^m) * w * t = C * (2:ℝ)^m * t * w + C * w * t := by ring
  linarith [mul_nonneg hC (mul_nonneg hw ht)]

/-- `C * 2^m * tk ≤ C * (1 + 2^m) * tk` for `C, tk ≥ 0`. -/
lemma C_two_rpow_tk_le {C tk m : ℝ} (hC : 0 ≤ C) (_h2m : 0 ≤ (2:ℝ)^m) (htk : 0 ≤ tk) :
    C * (2:ℝ)^m * tk ≤ C * (1 + (2:ℝ)^m) * tk := by
  have hx : C * (1 + (2:ℝ)^m) * tk = C * (2:ℝ)^m * tk + C * tk := by ring
  linarith [mul_nonneg hC htk]

/-- `C (1 + 2^m) t + C 2^m t w + C 2^m tk` is at most
`C (1 + 2^m) t + C (1 + 2^m) tk + C (1 + 2^m) w t + C (1 + 2^m) w tk`, given the two termwise
bounds `h1`, `h2` and `C, tk, w ≥ 0`. -/
lemma C_final_combine {C t tk w m : ℝ} (hC : 0 ≤ C) (h1p2m : 0 ≤ 1 + (2:ℝ)^m)
    (_ht : 0 ≤ t) (htk : 0 ≤ tk) (hw : 0 ≤ w)
    (h1 : C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t)
    (h2 : C * (2:ℝ)^m * tk ≤ C * (1 + (2:ℝ)^m) * tk) :
    C * (1 + (2:ℝ)^m) * t + C * (2:ℝ)^m * t * w + C * (2:ℝ)^m * tk ≤
    C * (1 + (2:ℝ)^m) * t + C * (1 + (2:ℝ)^m) * tk +
    C * (1 + (2:ℝ)^m) * w * t + C * (1 + (2:ℝ)^m) * w * tk := by
  have h3 : 0 ≤ C * (1 + (2:ℝ)^m) * w * tk := mul_nonneg (mul_nonneg (mul_nonneg hC h1p2m) hw) htk
  linarith

/-- `1 + x ≤ 1 + y` when `x ≤ y`. -/
lemma one_add_le_one_add_of_le {x y : ℝ} (h : x ≤ y) : 1 + x ≤ 1 + y := by linarith

/-- `S ≤ (n + 1) * S` when `n, S ≥ 0`. -/
lemma sum_le_mul_sum {n sum : ℝ} (hn : 0 ≤ n) (hsum : 0 ≤ sum) : sum ≤ (n + 1) * sum := by
  nlinarith

/-- `1 + n + S ≤ (n + 1) * (1 + S)` when `n, S ≥ 0`. -/
lemma one_n_sum_le_mul {n sum : ℝ} (hn : 0 ≤ n) (hsum : 0 ≤ sum) :
    1 + n + sum ≤ (n + 1) * (1 + sum) := by
  have hexp : (n + 1) * (1 + sum) = (n + 1) + (n + 1) * sum := by ring
  rw [hexp]
  have h : sum ≤ (n + 1) * sum := sum_le_mul_sum hn hsum
  linarith

/-- `C * (1 + n + S) ≤ C * (n + 1) * (1 + S)` when `C, n, S ≥ 0`. -/
lemma C_mul_one_n_sum_le {C n sum : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n) (hsum : 0 ≤ sum) :
    C * (1 + n + sum) ≤ C * (n + 1) * (1 + sum) := by
  have h := one_n_sum_le_mul hn hsum
  nlinarith

/-- `1 + x ≤ 1 + 2^m * (y + x)` when `x, y ≥ 0` and `2^m ≥ 1`. -/
lemma one_add_x_le_one_add_two_rpow_y_x {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h2m : 1 ≤ (2:ℝ)^m) :
    1 + x ≤ 1 + (2:ℝ)^m * (y + x) := by
  have h2m_nn : 0 ≤ (2:ℝ)^m := le_trans (by norm_num : (0:ℝ) ≤ 1) h2m
  have h : x ≤ (2:ℝ)^m * x := by nlinarith
  nlinarith [mul_nonneg h2m_nn hy]

/-- `1 + up ≤ 1 + 2^m * (a + b)` from `up ≤ 2^m * (a + b)`. -/
lemma nlinarith_up_rpow_bound {up a b m : ℝ} (h : up ≤ (2:ℝ)^m * (a + b)) :
    1 + up ≤ 1 + (2:ℝ)^m * (a + b) := by nlinarith

/-- `C * 2^m * t * w ≤ C * (1 + 2^m) * w * t` for `C, t, w ≥ 0`. -/
lemma C_two_rpow_t_w_le' {C t w m : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t := by
  have hx : C * (1 + (2:ℝ)^m) * w * t = C * (2:ℝ)^m * t * w + C * w * t := by ring
  linarith [mul_nonneg hC (mul_nonneg hw ht)]

/-- `C * 2^m * tk ≤ C * (1 + 2^m) * tk` for `C, tk ≥ 0`. -/
lemma C_two_rpow_tk_le' {C tk m : ℝ} (hC : 0 ≤ C) (htk : 0 ≤ tk) :
    C * (2:ℝ)^m * tk ≤ C * (1 + (2:ℝ)^m) * tk := by
  have hx : C * (1 + (2:ℝ)^m) * tk = C * (2:ℝ)^m * tk + C * tk := by ring
  linarith [mul_nonneg hC htk]

/-- The same inequality as `C_final_combine`, without the hypothesis `0 ≤ t`. -/
lemma final_calc_combine {C t tk w m : ℝ} (hC : 0 ≤ C) (h1p2m : 0 ≤ 1 + (2:ℝ)^m)
    (htk : 0 ≤ tk) (hw : 0 ≤ w)
    (h1 : C * (2:ℝ)^m * t * w ≤ C * (1 + (2:ℝ)^m) * w * t)
    (h2 : C * (2:ℝ)^m * tk ≤ C * (1 + (2:ℝ)^m) * tk) :
    C * (1 + (2:ℝ)^m) * t + C * (2:ℝ)^m * t * w + C * (2:ℝ)^m * tk ≤
    C * (1 + (2:ℝ)^m) * t + C * (1 + (2:ℝ)^m) * tk +
    C * (1 + (2:ℝ)^m) * w * t + C * (1 + (2:ℝ)^m) * w * tk := by
  have h3 : 0 ≤ C * (1 + (2:ℝ)^m) * w * tk := mul_nonneg (mul_nonneg (mul_nonneg hC h1p2m) hw) htk
  linarith

/-- `0 ≤ 2 + S` when `S ≥ 0`. -/
lemma two_add_sum_nonneg {sum : ℝ} (hsum : 0 ≤ sum) : 0 ≤ 2 + sum := by linarith

/-- `1 + x ≤ 1 + (1 + y)` when `x ≤ 1 + y`. -/
lemma one_add_le_one_add_one_add {x y : ℝ} (h : x ≤ 1 + y) : 1 + x ≤ 1 + (1 + y) := by linarith

/-- `‖g z * φ z‖ ≤ C * (1 + |z|^m) * exp(-z²/4)`, from `|g z| ≤ C (1 + |z|^m) exp(z²/4)` and
the bound `|φ z| ≤ (2π)^{-1/2} exp(-z²/2)` on the standard Gaussian density. Used for the
integrability of `g φ`. -/
lemma g_mul_phi_norm_bound {C m z g_val φ_val : ℝ}
    (hC_nn : 0 ≤ C)
    (hφ_bound : |φ_val| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
    (h_g_bound : |g_val| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4))
    (h_inv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1)
    (h_exp_mul : Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2 / 2)) = Real.exp (-(1 / 4) * z ^ 2)) :
    ‖g_val * φ_val‖ ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
  have hA : 0 ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) := by
    have h1 : 0 ≤ (1 + |z| ^ m) := by
      have : 0 ≤ |z| ^ m := Real.rpow_nonneg (abs_nonneg z) m
      linarith
    apply mul_nonneg (mul_nonneg hC_nn h1) (Real.exp_pos _).le
  have hB : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
  calc ‖g_val * φ_val‖
      = |g_val * φ_val| := by simp [Real.norm_eq_abs]
    _ = |g_val| * |φ_val| := by rw [abs_mul]
    _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by gcongr
    _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 2)) := by
        calc (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)))
            = (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) *
              (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by ring
          _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * 1 * Real.exp (-(z ^ 2 / 2)) := by
              apply mul_le_mul_of_nonneg_right
              apply mul_le_mul_of_nonneg_left h_inv_le_one hA
              exact hB
          _ = (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 2)) := by ring
    _ = C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by rw [← h_exp_mul]; ring

/-- `‖g' φ + g φ'‖ ≤ 4C (1 + |z|²)(1 + |z|^m) exp(-z²/4)`, from the bounds
`|g' φ| ≤ C (1 + |z|^m) exp(-z²/4)` and `|g φ'| ≤ |z| C (1 + |z|^m) exp(-z²/4)`. Used for the
integrability of `(g φ)'`. -/
lemma deriv_g_phi_norm_bound {C m z : ℝ} (dg_phi g_dphi : ℝ)
    (hC_nn : 0 ≤ C) (hm_pos : 0 ≤ 1 + |z| ^ m)
    (h_term1 : |dg_phi| ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2))
    (h_term2 : |g_dphi| ≤ |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) :
    ‖dg_phi + g_dphi‖ ≤ 4 * C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
  have hA : 0 ≤ C * (1 + |z| ^ m) := mul_nonneg hC_nn hm_pos
  have h_1z_bound : 1 + |z| ≤ 2 * (1 + |z| ^ 2) := one_add_abs_le_two_mul_one_add_sq z
  have h2 : 0 ≤ 1 + |z| ^ 2 := one_add_sq_nonneg' |z|
  have h_prod_nonneg : 0 ≤ C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hC_nn h2) hm_pos) (Real.exp_pos _).le
  calc ‖dg_phi + g_dphi‖
      = |dg_phi + g_dphi| := by simp [Real.norm_eq_abs]
    _ ≤ |dg_phi| + |g_dphi| := abs_add_le _ _
    _ ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) +
        |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := add_le_add h_term1 h_term2
    _ = C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) * (1 + |z|) := by ring
    _ ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) * (2 * (1 + |z| ^ 2)) := by
        have h_base : 0 ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) :=
          mul_nonneg hA (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h_1z_bound h_base
    _ = 2 * C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by ring
    _ ≤ 4 * C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
        calc 2 * C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)
            = 2 * (C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) := by ring
          _ ≤ 4 * (C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ h_prod_nonneg; norm_num
          _ = 4 * C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by ring

/-- Growth bound for the sections in `gaussianIBP_poly`: if `|g| + |g'| ≤ 2C (1 + 2^m (w + t))`
with `C, w, t ≥ 0`, `m ≥ 0` and `exp(tsq/4) ≥ 1`, then
`|g| + |g'| ≤ 2C 2^m (1 + w)(1 + t) exp(tsq/4)`. -/
lemma section_ibp_calc_chain {C m w t g_sum tsq : ℝ}
    (hC_nn : 0 ≤ C) (hm_nn : 0 ≤ m)
    (hw_nn : 0 ≤ w) (ht_nn : 0 ≤ t)
    (h_sum : g_sum ≤ 2 * C * (1 + (2:ℝ)^m * (w + t)))
    (h_exp_ge_one : Real.exp (tsq / 4) ≥ 1) :
    g_sum ≤ 2 * C * (2:ℝ)^m * (1 + w) * (1 + t) * Real.exp (tsq / 4) := by
  have h2m_nn : 0 ≤ (2 : ℝ)^m := two_rpow_nonneg m
  have h2m_ge_1 : (2 : ℝ)^m ≥ 1 := Real.one_le_rpow (by norm_num) hm_nn
  have h_prod_nn : 0 ≤ w * t := mul_nonneg hw_nn ht_nn
  have h_key : 1 + (2 : ℝ)^m * w + (2 : ℝ)^m * t ≤
      (2 : ℝ)^m + (2 : ℝ)^m * w + (2 : ℝ)^m * t + (2 : ℝ)^m * w * t :=
    key_ineq_section h2m_ge_1 h_prod_nn h2m_nn
  have h_expand : (2 : ℝ)^m * (1 + w) * (1 + t) =
      (2 : ℝ)^m + (2 : ℝ)^m * w + (2 : ℝ)^m * t + (2 : ℝ)^m * w * t := by ring
  have h1w : 0 ≤ 1 + w := by linarith
  have h1t : 0 ≤ 1 + t := by linarith
  calc g_sum
      ≤ 2 * C * (1 + (2:ℝ)^m * (w + t)) := h_sum
    _ = 2 * C * (1 + (2:ℝ)^m * w + (2:ℝ)^m * t) := by ring
    _ ≤ 2 * C * ((2:ℝ)^m + (2:ℝ)^m * w + (2:ℝ)^m * t + (2:ℝ)^m * w * t) :=
        double_C_bound_le_expand hC_nn h_key
    _ = 2 * C * ((2:ℝ)^m * (1 + w) * (1 + t)) := by rw [h_expand]
    _ = 2 * C * (2:ℝ)^m * (1 + w) * (1 + t) := by ring
    _ ≤ 2 * C * (2:ℝ)^m * (1 + w) * (1 + t) * Real.exp (tsq / 4) := by
        have h1 : 2 * C * (2:ℝ)^m * (1 + w) * (1 + t) ≥ 0 := by positivity
        exact mul_exp_bound h1 h_exp_ge_one

/-- Bound for the integrand `t * g (update w i t)`: from `g ≤ C (1 + u)`,
`u ≤ 2^m (‖w‖^m + |t|^m)` and `|t| |t|^m ≤ |t| + |t|^k`, it follows that
`|t| g ≤ K (|t| + |t|^k)` with `K = C (1 + 2^m)(1 + ‖w‖^m)` (here `|t|`, `‖w‖^m`, `|t|^m`,
`|t|^k` are the variables `t_abs`, `w_rpow`, `t_rpow`, `t_pow`). -/
lemma t_mul_g_update_bound {C m t_abs g_val up_rpow w_rpow t_rpow t_pow : ℝ}
    (hC_nn : 0 ≤ C) (h2m_nn : 0 ≤ (2:ℝ)^m)
    (ht_nn : 0 ≤ t_abs) (hw_rpow_nn : 0 ≤ w_rpow)
    (_ht_rpow_nn : 0 ≤ t_rpow) (htk_nn : 0 ≤ t_pow)
    (h_gz : g_val ≤ C * (1 + up_rpow))
    (h_up_rpow : up_rpow ≤ (2:ℝ)^m * (w_rpow + t_rpow))
    (ht_pow_bound : t_abs * t_rpow ≤ t_abs + t_pow) :
    t_abs * g_val ≤ C * (1 + (2:ℝ)^m) * (1 + w_rpow) * (t_abs + t_pow) := by
  have h1p2m_nn : 0 ≤ 1 + (2 : ℝ)^m := one_add_two_rpow_nonneg m
  calc t_abs * g_val
      ≤ t_abs * (C * (1 + up_rpow)) := by
        apply mul_le_mul_of_nonneg_left h_gz ht_nn
    _ ≤ t_abs * (C * (1 + (2 : ℝ)^m * (w_rpow + t_rpow))) := by
        apply mul_le_mul_of_nonneg_left _ ht_nn
        apply mul_le_mul_of_nonneg_left _ hC_nn
        exact one_add_up_le_one_add_two_rpow h_up_rpow
    _ = C * (t_abs + (2 : ℝ)^m * t_abs * w_rpow + (2 : ℝ)^m * t_abs * t_rpow) := by ring
    _ ≤ C * (t_abs + (2 : ℝ)^m * t_abs * w_rpow + (2 : ℝ)^m * t_abs + (2 : ℝ)^m * t_pow) := by
        apply mul_le_mul_of_nonneg_left _ hC_nn
        have hbound : (2 : ℝ)^m * (t_abs * t_rpow) ≤ (2 : ℝ)^m * (t_abs + t_pow) :=
          mul_le_mul_of_nonneg_left ht_pow_bound h2m_nn
        linarith [mul_nonneg h2m_nn ht_nn, mul_nonneg h2m_nn htk_nn, mul_nonneg h2m_nn hw_rpow_nn]
    _ = C * ((1 + (2 : ℝ)^m) * t_abs + (2 : ℝ)^m * t_abs * w_rpow + (2 : ℝ)^m * t_pow) := by ring
    _ ≤ C * (1 + (2 : ℝ)^m) * (1 + w_rpow) * (t_abs + t_pow) := by
        have hexp_lhs : C * ((1 + (2 : ℝ)^m) * t_abs + (2 : ℝ)^m * t_abs * w_rpow + (2 : ℝ)^m * t_pow) =
            C * (1 + (2 : ℝ)^m) * t_abs + C * (2 : ℝ)^m * t_abs * w_rpow + C * (2 : ℝ)^m * t_pow := by ring
        have hexp_rhs : C * (1 + (2 : ℝ)^m) * (1 + w_rpow) * (t_abs + t_pow) =
            C * (1 + (2 : ℝ)^m) * t_abs + C * (1 + (2 : ℝ)^m) * t_pow +
            C * (1 + (2 : ℝ)^m) * w_rpow * t_abs + C * (1 + (2 : ℝ)^m) * w_rpow * t_pow := by ring
        rw [hexp_lhs, hexp_rhs]
        have h1 : C * (2 : ℝ)^m * t_abs * w_rpow ≤ C * (1 + (2 : ℝ)^m) * w_rpow * t_abs := by
          have h := C_two_rpow_t_w_le' hC_nn ht_nn hw_rpow_nn (m := m)
          linarith
        have h2 : C * (2 : ℝ)^m * t_pow ≤ C * (1 + (2 : ℝ)^m) * t_pow :=
          C_two_rpow_tk_le' hC_nn htk_nn
        exact final_calc_combine hC_nn h1p2m_nn htk_nn hw_rpow_nn h1 h2

/-- Upgrade a bound `‖f z‖ ≤ C * (1 + a')` to `‖f z‖ ≤ 2 * (C + C') * (1 + a)` when
`1 + a' ≤ 2 * (1 + a)` (as for `a' = ‖z‖^m'`, `a = ‖z‖^m` with `m' ≤ m`). -/
lemma bound_upgrade_to_sum {C C' f_norm z_norm_rpow z_norm_rpow' : ℝ}
    (hC : 0 < C) (hC' : 0 < C')
    (hf : f_norm ≤ C * (1 + z_norm_rpow'))
    (hdb : 1 + z_norm_rpow' ≤ 2 * (1 + z_norm_rpow))
    (hx_nn : 0 ≤ 1 + z_norm_rpow) :
    f_norm ≤ 2 * (C + C') * (1 + z_norm_rpow) := by
  calc f_norm ≤ C * (1 + z_norm_rpow') := hf
    _ ≤ C * (2 * (1 + z_norm_rpow)) := C_mul_le_C_mul_of_le hC hdb
    _ = 2 * C * (1 + z_norm_rpow) := by ring
    _ ≤ 2 * (C + C') * (1 + z_norm_rpow) := two_C₀_mul_le_two_sum_mul hC' hx_nn

/-- The variant of `bound_upgrade_to_sum` whose input bound uses the constant `C'`. -/
lemma bound_upgrade_to_sum' {C C' f_norm z_norm_rpow z_norm_rpow' : ℝ}
    (hC : 0 < C) (hC' : 0 < C')
    (hf : f_norm ≤ C' * (1 + z_norm_rpow'))
    (hdb : 1 + z_norm_rpow' ≤ 2 * (1 + z_norm_rpow))
    (hx_nn : 0 ≤ 1 + z_norm_rpow) :
    f_norm ≤ 2 * (C + C') * (1 + z_norm_rpow) := by
  calc f_norm ≤ C' * (1 + z_norm_rpow') := hf
    _ ≤ C' * (2 * (1 + z_norm_rpow)) := C_mul_le_C_mul_of_le hC' hdb
    _ = 2 * C' * (1 + z_norm_rpow) := by ring
    _ ≤ 2 * (C + C') * (1 + z_norm_rpow) := two_C₁_mul_le_two_sum_mul hC hx_nn

/-- `|t| * |t|^m ≤ |t| + |t|^k` when `m ≥ 0` and `1 + m ≤ k`. -/
lemma abs_mul_abs_rpow_le_abs_add_pow {t m : ℝ} {k : ℕ} (hm : 0 ≤ m) (hk : 1 + m ≤ k) :
    |t| * |t|^m ≤ |t| + |t|^k := by
  by_cases ht : |t| ≤ 1
  · -- When `|t| ≤ 1`: `|t| * |t|^m ≤ |t| ≤ |t| + |t|^k`
    have h2 : |t| * |t|^m ≤ |t| := abs_mul_abs_rpow_le_abs ht hm
    linarith [pow_nonneg (abs_nonneg t) k]
  · -- When `|t| > 1`: `|t| * |t|^m = |t|^(1+m) ≤ |t|^k ≤ |t| + |t|^k`
    push Not at ht
    have ht_pos : 0 < |t| := lt_trans (by norm_num : (0 : ℝ) < 1) ht
    have h1 : |t| * |t|^m = |t|^(1 + m) := abs_mul_abs_rpow_eq ht_pos
    have h2 : |t|^(1 + m) ≤ |t|^(k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le hk
    rw [Real.rpow_natCast] at h2
    linarith [abs_nonneg t]



end Gaussian
