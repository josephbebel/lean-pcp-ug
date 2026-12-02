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

/-!
# Arithmetic and density bounds for polynomial-growth Gaussian IBP

Elementary real inequalities used in the polynomial-growth Gaussian integration-by-parts
proofs, together with bounds on the standard Gaussian density and the integrability of
`|x|^s * exp(-b x²)` on `ℝ` (`integrable_abs_rpow_mul_exp_neg_mul_sq`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ### Gaussian density bounds -/

/-- Exponential identity: `exp(z²/4) * exp(-z²/2) = exp(-z²/4)`. -/
lemma exp_quarter_mul_exp_neg_half (z : ℝ) :
    Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2 / 2)) = Real.exp (-(1 / 4) * z ^ 2) := by
  rw [← Real.exp_add]; ring_nf

/-- Bound on the standard Gaussian PDF: `|φ(z)| ≤ (√(2π))⁻¹ * exp(-z²/2)`, which holds with
equality since the PDF is nonnegative. -/
lemma abs_gaussianPDFReal_le (z : ℝ) :
    |ProbabilityTheory.gaussianPDFReal 0 1 z| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
  rw [abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one, mul_one, neg_div]
  exact le_rfl

/-- `|x|^s * exp(-b*x^2)` is integrable on `ℝ` for `b > 0` and `-1 < s`. -/
lemma integrable_abs_rpow_mul_exp_neg_mul_sq {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) := by
  -- Split into negative and positive halves.
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  -- Positive side
  have h_pos : IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb hs
  have h_pos' :
      IntegrableOn (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
    refine h_pos.congr ?_
    have : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    filter_upwards [ae_restrict_mem this] with x hx
    have hx' : 0 < x := hx
    simp [abs_of_pos hx']
  refine ⟨?_, h_pos'⟩
  -- Negative side via `x ↦ -x`
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_sq, Set.neg_preimage, Set.neg_Iio, neg_zero, abs_neg]
  exact h_pos'

/-! ### Elementary real inequalities -/

/-- Extract bound on |deriv g z| from sum bound on |g z| + |deriv g z|. -/
lemma deriv_bound_of_sum_bound {g : ℝ → ℝ} {z bound : ℝ}
    (h : |g z| + |deriv g z| ≤ bound) : |deriv g z| ≤ bound := by
  linarith [abs_nonneg (g z)]

/-- Extract bound on |g z| from sum bound on |g z| + |deriv g z|. -/
lemma g_bound_of_sum_bound {g : ℝ → ℝ} {z bound : ℝ}
    (h : |g z| + |deriv g z| ≤ bound) : |g z| ≤ bound := by
  linarith [abs_nonneg (deriv g z)]

/-- 1 + m ≠ 0 when m ≥ 0. -/
lemma one_add_ne_zero_of_nonneg {m : ℝ} (hm : 0 ≤ m) : (1 : ℝ) + m ≠ 0 := by linarith

/-- 2 + m ≠ 0 when m ≥ 0. -/
lemma two_add_ne_zero_of_nonneg {m : ℝ} (hm : 0 ≤ m) : (2 : ℝ) + m ≠ 0 := by linarith

/-- 0 ≤ 1 + x² for any x. -/
lemma one_add_sq_nonneg' (x : ℝ) : 0 ≤ 1 + x^2 := by linarith [sq_nonneg x]

/-- When |z| ≤ 1, we have 1 + |z| ≤ 2. -/
lemma one_add_abs_le_two {z : ℝ} (hz : |z| ≤ 1) : 1 + |z| ≤ 2 := by linarith

/-- When |z| > 1, we have 1 + |z| ≤ 2 * |z|. -/
lemma one_add_abs_le_two_mul_abs {z : ℝ} (hz : 1 < |z|) : 1 + |z| ≤ 2 * |z| := by linarith

/-- When |z| ≥ 1, we have 2 * |z| ≤ 2 * |z|². -/
lemma two_mul_abs_le_two_mul_sq {z : ℝ} (hz : 1 ≤ |z|) : 2 * |z| ≤ 2 * |z|^2 := by
  have h : |z| ≤ |z|^2 := by nlinarith [sq_nonneg |z|]
  linarith

/-- Bound (1 + |z|) * (1 + |z|²) by 4 when |z| ≤ 1. -/
lemma poly_bound_small {z : ℝ} (hz : |z| ≤ 1) (hzm : |z|^2 ≤ 1) :
    (1 + |z|) * (1 + |z|^2) ≤ 4 := by nlinarith [abs_nonneg z, sq_nonneg |z|]

/-- Bound `(1 + |z|) * (1 + |z|²)` by `4 * |z|³` when `|z| > 1`, using `1 + |z| ≤ 2|z|` and
`1 + |z|² ≤ 2|z|²`. -/
lemma poly_bound_large {z : ℝ} (hz : 1 < |z|) :
    (1 + |z|) * (1 + |z|^2) ≤ 4 * |z|^3 := by
  have hz_nn : 0 ≤ |z| := abs_nonneg z
  have h1 : 1 + |z| ≤ 2 * |z| := by linarith
  have h2 : |z|^2 ≥ |z| := by nlinarith
  have h3 : 1 + |z|^2 ≤ 2 * |z|^2 := by linarith [h2]
  calc (1 + |z|) * (1 + |z|^2)
      ≤ (2 * |z|) * (2 * |z|^2) := by nlinarith [sq_nonneg |z|]
    _ = 4 * |z|^3 := by ring

/-- C * (1 + a) ≤ C * (1 + b) when a ≤ b and C > 0. -/
lemma C_one_add_mono {C a b : ℝ} (hC : 0 < C) (hab : a ≤ b) :
    C * (1 + a) ≤ C * (1 + b) := by nlinarith

/-- `C * (1 + a) ≤ (C + C) * (1 + a)` when `C > 0` and `a ≥ 0`. -/
lemma C_le_double_C {C a : ℝ} (hC : 0 < C) (ha : 0 ≤ a) :
    C * (1 + a) ≤ (C + C) * (1 + a) := by nlinarith

/-- C₀ * 2 * x ≤ 2 * (C₀ + C₁) * x when C₁ > 0 and x ≥ 0. -/
lemma C_two_le_two_sum {C₀ C₁ x : ℝ} (hC₁ : 0 < C₁) (hx : 0 ≤ x) :
    C₀ * 2 * x ≤ 2 * (C₀ + C₁) * x := by nlinarith

/-- 2 * C₁ * x ≤ 2 * (C₀ + C₁) * x when C₀ > 0 and x ≥ 0. -/
lemma two_C_le_two_sum {C₀ C₁ x : ℝ} (hC₀ : 0 < C₀) (hx : 0 ≤ x) :
    2 * C₁ * x ≤ 2 * (C₀ + C₁) * x := by nlinarith

/-- 0 < 2 * (C₀ + C₁) when C₀ > 0 and C₁ > 0. -/
lemma two_sum_pos {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) : 0 < 2 * (C₀ + C₁) := by linarith

/-- `1 + a ≤ 2 * (1 + b)` when `a ≤ 1` and `0 ≤ b`. -/
lemma one_add_rpow_le_two_one_add {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) :
    1 + a ≤ 2 * (1 + b) := by linarith

/-- `1 + a ≤ 2 * (1 + b)` when `a ≤ b` and `0 ≤ b`. -/
lemma one_add_le_two_one_add_of_le {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) :
    1 + a ≤ 2 * (1 + b) := by linarith

/-- 0 ≤ 1 + S when S ≥ 0. -/
lemma one_add_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ 1 + S := by linarith

/-- S ≤ n + T implies 1 + S ≤ 1 + n + T. -/
lemma one_add_le_of_le {S T : ℝ} {n : ℕ} (h : S ≤ n + T) : 1 + S ≤ 1 + n + T := by linarith

/-- `a ≤ n + S` when `a ≤ 1 + S` and `1 ≤ n`. -/
lemma norm_rpow_le_n_add_sum {a : ℝ} {n : ℕ} {S : ℝ} (h : a ≤ 1 + S) (hn : 1 ≤ (n : ℝ)) :
    a ≤ n + S := by linarith

/-- 0 < 2^m for any m. -/
lemma two_rpow_pos (m : ℝ) : 0 < (2 : ℝ)^m := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) m

/-- `0 < 1 + a` when `0 ≤ a`. -/
lemma one_add_rpow_pos {a : ℝ} (ha : 0 ≤ a) : 0 < 1 + a := by linarith

/-- Product nonnegativity helper. -/
lemma mul4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := by
  apply mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd

/-- (⌈m⌉ + 1 : ℕ) > m as reals, used for exponent bounds. -/
lemma ceil_add_one_gt' (m : ℝ) : (Nat.ceil m + 1 : ℕ) > m := by
  have h : (Nat.ceil m : ℝ) ≥ m := Nat.le_ceil m
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

/-- 1 + m ≤ ⌈m⌉ + 1 for the exponent bound. -/
lemma one_add_le_ceil_add_one (m : ℝ) : 1 + m ≤ (Nat.ceil m : ℝ) + 1 := by
  have h : m ≤ Nat.ceil m := Nat.le_ceil m
  linarith

/-- a ≤ b + c when a ≤ b and c ≥ 0. -/
lemma le_add_of_le_of_nonneg {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a ≤ b + c := by linarith

/-- |t|^exp ≤ |t| + |t|^k when |t|^exp ≤ |t|^k. -/
lemma rpow_le_add_pow_large {t : ℝ} {k : ℕ} {exp : ℝ}
    (h : |t|^exp ≤ |t|^(k : ℝ)) (hrw : |t|^(k : ℝ) = |t|^k) :
    |t|^exp ≤ |t| + |t|^k := by
  rw [hrw] at h; linarith [abs_nonneg t]

/-- `C * (1 + a) ≤ C * (1 + b)` when `a ≤ b` and `0 ≤ C`. -/
lemma update_rpow_bound_helper {C up_rpow sum_rpow : ℝ}
    (hC : 0 ≤ C) (h_le : up_rpow ≤ sum_rpow) :
    C * (1 + up_rpow) ≤ C * (1 + sum_rpow) := by
  apply mul_le_mul_of_nonneg_left _ hC
  linarith

/-- `1 + h * (a + b) ≤ (1 + h) * (1 + a + b)` when `h, a, b ≥ 0`. -/
lemma step1_bound {h2m a b : ℝ} (h2m_nn : 0 ≤ h2m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + h2m * (a + b) ≤ (1 + h2m) * (1 + a + b) := by nlinarith

/-- `(1 + c) * (1 + a + b) ≤ (1 + c) * (1 + a) * (1 + b)` when `a, b, c ≥ 0`. -/
lemma step2_bound {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + c) * (1 + a + b) ≤ (1 + c) * (1 + a) * (1 + b) := by
  have h1 : (1 + c) * (1 + a) * (1 + b) = (1 + c) * (1 + a + b + a * b) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1 + c)
  linarith [mul_nonneg ha hb]

/-- `1 + a ≤ 2 * (1 + b)` when `a ≤ b` and `0 ≤ b`. -/
lemma step3_bound {t_rpow t_pow : ℝ} (h : t_rpow ≤ t_pow) (ht : 0 ≤ t_pow) :
    1 + t_rpow ≤ 2 * (1 + t_pow) := by linarith

/-- Multiplying `1 + t ≤ s` by the nonnegative factor `C (1 + h) (1 + w)`. -/
lemma K2_bound {C h2m hw ht hstep : ℝ}
    (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m) (hw_nn : 0 ≤ hw)
    (hstep3 : 1 + ht ≤ hstep) :
    C * (1 + h2m) * (1 + hw) * (1 + ht) ≤ C * (1 + h2m) * (1 + hw) * hstep := by
  apply mul_le_mul_of_nonneg_left hstep3
  exact mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)

/-- `h + h * x ≤ (1 + h) * (1 + x)` when `x ≥ 0`. -/
lemma two_rpow_prod_bound' {h2m ab : ℝ} (hab : 0 ≤ ab) :
    h2m + h2m * ab ≤ (1 + h2m) * (1 + ab) := by
  have h1 : (1 + h2m) * (1 + ab) = 1 + ab + h2m + h2m * ab := by ring
  linarith

/-- A bound `C (1 + h (w + t)) ≤ C (1 + h)(1 + w)(1 + t)` persists after multiplying the
right side by a factor `≥ 1`. -/
lemma final_growth_bound'' {C h2m w t exp_val : ℝ}
    (hC : 0 ≤ C) (h2m_nn : 0 ≤ h2m) (hw : 0 ≤ w) (ht_nn : 0 ≤ t)
    (h_key : C * (1 + h2m * (w + t)) ≤ C * (1 + h2m) * (1 + w) * (1 + t))
    (h_exp : 1 ≤ exp_val) :
    C * (1 + h2m * (w + t)) ≤ C * (1 + h2m) * (1 + w) * (1 + t) * exp_val := by
  have h1 : C * (1 + h2m) * (1 + w) * (1 + t) ≥ 0 := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)) (by linarith)
  nlinarith

/-- C * a ≤ C * b when a ≤ b and C > 0. -/
lemma C_mul_le_C_mul_of_le {C a b : ℝ} (hC : 0 < C) (h : a ≤ b) : C * a ≤ C * b := by nlinarith

/-- 2 * C₀ * x ≤ 2 * (C₀ + C₁) * x when C₁ > 0 and x ≥ 0. -/
lemma two_C₀_mul_le_two_sum_mul {C₀ C₁ x : ℝ} (hC₁ : 0 < C₁) (hx : 0 ≤ x) :
    2 * C₀ * x ≤ 2 * (C₀ + C₁) * x := by nlinarith

/-- 2 * C₁ * x ≤ 2 * (C₀ + C₁) * x when C₀ > 0 and x ≥ 0. -/
lemma two_C₁_mul_le_two_sum_mul {C₀ C₁ x : ℝ} (hC₀ : 0 < C₀) (hx : 0 ≤ x) :
    2 * C₁ * x ≤ 2 * (C₀ + C₁) * x := by nlinarith

/-! ## Inequalities for the quadratic growth bound in `Gaussian.IBP.PolyGrowth.Coordinate` -/

/-- C * (1 + a) ≤ C * 2 when a ≤ 1 and C > 0. -/
lemma C_one_add_le_C_two {C a : ℝ} (hC : 0 < C) (ha : a ≤ 1) : C * (1 + a) ≤ C * 2 := by nlinarith

/-- C * 2 ≤ (C + C) * (1 + b²) when b² ≤ 1 and C ≥ 0. -/
lemma C_two_le_doubleC_one_add_sq {C b : ℝ} (hC : 0 ≤ C) (_hb2 : b^2 ≤ 1) :
    C * 2 ≤ (C + C) * (1 + b^2) := by
  have h1 : 0 ≤ b^2 := sq_nonneg b
  have h2 : (C + C) * (1 + b^2) = C * 2 + C * 2 * b^2 := by ring
  linarith [mul_nonneg (by linarith : 0 ≤ C * 2) h1]

/-- C * (1 + a) ≤ C * (1 + b) when a ≤ b and C > 0. -/
lemma C_one_add_le_C_one_add {C a b : ℝ} (hC : 0 < C) (h : a ≤ b) : C * (1 + a) ≤ C * (1 + b) := by
  nlinarith

/-- C * (1 + a) ≤ (C + C) * (1 + a) when C ≥ 0 and a ≥ 0. -/
lemma C_one_add_le_doubleC_one_add {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) :
    C * (1 + a) ≤ (C + C) * (1 + a) := by
  have h : (C + C) * (1 + a) = C * (1 + a) + C * (1 + a) := by ring
  linarith [mul_nonneg hC (by linarith : 0 ≤ 1 + a)]

/-! ## Shifted linear inequalities -/

/-- `1 + a ≤ 2 + b` when `a ≤ 1 + b`. -/
lemma one_add_le_two_add {a b : ℝ} (h : a ≤ 1 + b) : 1 + a ≤ 2 + b := by linarith

/-- `1 + a ≤ 1 + S` when `a ≤ S`. -/
lemma one_add_le_one_add_sum {a S : ℝ} (h : a ≤ S) : 1 + a ≤ 1 + S := by linarith


end Gaussian
