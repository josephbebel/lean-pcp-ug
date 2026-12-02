import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Gaussian.Integrability.QuarterExp
import Gaussian.Calculus.Arithmetic
import Gaussian.IBP.PolyGrowth.Helpers

/-! # Integrable dominating functions for one-dimensional Gaussian integration by parts

Integrability on `ℝ` of functions of the form `(1 + |z|^m) * exp(-z²/4)` and their products
with `1 + |z|` and `1 + |z|²`. These are the dominating functions in Gaussian integration by
parts with polynomial growth.
-/

open _root_.MeasureTheory ProbabilityTheory Real

namespace Gaussian

/-- `1 + m ≠ 0` when `m ≥ 0`. -/
lemma one_add_ne_zero_of_nonneg' {m : ℝ} (hm : 0 ≤ m) : (1 : ℝ) + m ≠ 0 := by linarith

/-- `2 + m ≠ 0` when `m ≥ 0`. -/
lemma two_add_ne_zero_of_nonneg' {m : ℝ} (hm : 0 ≤ m) : (2 : ℝ) + m ≠ 0 := by linarith

/-- `|x|^s * exp(-b*x^2)` is integrable on `ℝ` for `b > 0` and `-1 < s`. -/
lemma integrable_abs_rpow_mul_exp_neg_mul_sq' {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s * exp (-b * x ^ 2)) := by
  -- Split into negative and positive halves.
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  -- Positive side
  have h_pos : IntegrableOn (fun x : ℝ => x ^ s * exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb hs
  have h_pos' :
      IntegrableOn (fun x : ℝ => |x| ^ s * exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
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

/-- `(1 + |z|^m) * exp(-z²/4)` is integrable for any `m ≥ 0`. -/
lemma integrable_one_add_abs_rpow_mul_exp_neg_quarter_sq (m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ => (1 + |z|^m) * exp (-(1/4) * z^2)) := by
  have h_exp : Integrable (fun z : ℝ => exp (-(1/4) * z^2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (1/4))
  have h_poly : Integrable (fun z : ℝ => |z|^m * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4))
      (neg_one_lt_of_nonneg hm)
    simpa [mul_assoc] using h
  have h_eq : (fun z : ℝ => (1 + |z|^m) * exp (-(1/4) * z^2)) =
      (fun z => exp (-(1/4) * z^2) + |z|^m * exp (-(1/4) * z^2)) := by
    funext z; ring
  rw [h_eq]
  exact h_exp.add h_poly

/-- `C * (1 + |z|^m) * exp(-z²/4)` is integrable for any constant `C` and `m ≥ 0`. -/
lemma integrable_const_mul_one_add_abs_rpow_mul_exp (C m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ => C * (1 + |z|^m) * exp (-(1/4) * z^2)) := by
  have h := (integrable_one_add_abs_rpow_mul_exp_neg_quarter_sq m hm).const_mul C
  convert h using 1
  funext z; ring

/-- `(1 + |z|) * (1 + |z|^m) * exp(-z²/4)` is integrable for `m ≥ 0`.
    This arises from `z * g(z) * φ(z)` in IBP. -/
lemma integrable_one_add_abs_mul_one_add_abs_rpow_mul_exp (m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ => (1 + |z|) * (1 + |z|^m) * exp (-(1/4) * z^2)) := by
  have h_exp : Integrable (fun z : ℝ => exp (-(1/4) * z^2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (1/4))
  have h_poly1 : Integrable (fun z : ℝ => |z| * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4)) (by norm_num : (-1 : ℝ) < 1)
    simpa [mul_assoc] using h
  have h_poly_m : Integrable (fun z : ℝ => |z|^m * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4))
      (neg_one_lt_of_nonneg hm)
    simpa [mul_assoc] using h
  have h_poly_1m : Integrable (fun z : ℝ => |z|^(1 + m) * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4))
      (neg_one_lt_one_add hm)
    simpa [mul_assoc] using h
  -- (1 + |z|) * (1 + |z|^m) = 1 + |z| + |z|^m + |z|^(1+m)
  have h_expand : (fun z : ℝ => (1 + |z|) * (1 + |z|^m) * exp (-(1/4) * z^2)) =
      (fun z => exp (-(1/4) * z^2) + |z| * exp (-(1/4) * z^2) +
                |z|^m * exp (-(1/4) * z^2) + |z|^(1 + m) * exp (-(1/4) * z^2)) := by
    funext z
    have h : |z| * |z|^m = |z|^(1 + m) := by
      by_cases hz : z = 0
      · simp [hz]; by_cases hm0 : m = 0
        · simp [hm0]
        · rw [zero_rpow (one_add_ne_zero_of_nonneg' hm)]
      · have hz' : 0 < |z| := abs_pos.mpr hz
        calc |z| * |z|^m = |z|^(1 : ℝ) * |z|^m := by rw [rpow_one]
          _ = |z|^(1 + m) := by rw [rpow_add hz']
    ring_nf; rw [h]; ring
  rw [h_expand]
  exact ((h_exp.add h_poly1).add h_poly_m).add h_poly_1m

/-- `C * (1 + |z|) * (1 + |z|^m) * exp(-z²/4)` is integrable. -/
lemma integrable_const_mul_one_add_abs_mul_one_add_abs_rpow_mul_exp (C m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ => C * (1 + |z|) * (1 + |z|^m) * exp (-(1/4) * z^2)) := by
  have h := (integrable_one_add_abs_mul_one_add_abs_rpow_mul_exp m hm).const_mul C
  convert h using 1
  funext z; ring

/-- `(1 + |z|²) * (1 + |z|^m) * exp(-z²/4)` is integrable for `m ≥ 0`.
    This arises from bounding the derivative of `g * φ` in IBP. -/
lemma integrable_one_add_sq_mul_one_add_rpow_mul_exp (m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ => (1 + |z|^2) * (1 + |z|^m) * exp (-(1/4) * z^2)) := by
  have h_exp : Integrable (fun z : ℝ => exp (-(1/4) * z^2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (1/4))
  have h_poly_m : Integrable (fun z : ℝ => |z|^m * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4))
      (neg_one_lt_of_nonneg hm)
    simpa [mul_assoc] using h
  have h_poly_2 : Integrable (fun z : ℝ => |z|^2 * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4)) (by norm_num : (-1 : ℝ) < 2)
    simpa [mul_assoc] using h
  have h_poly_2m : Integrable (fun z : ℝ => |z|^(2 + m) * exp (-(1/4) * z^2)) := by
    have h := integrable_abs_rpow_mul_exp_neg_mul_sq' (by norm_num : (0 : ℝ) < (1/4))
      (neg_one_lt_two_add hm)
    simpa [mul_assoc] using h
  -- (1 + |z|^2) * (1 + |z|^m) = 1 + |z|^m + |z|^2 + |z|^(2+m)
  have h_expand : (fun z : ℝ => (1 + |z|^2) * (1 + |z|^m) * exp (-(1/4) * z^2)) =
      (fun z => exp (-(1/4) * z^2) + |z|^m * exp (-(1/4) * z^2) +
                |z|^2 * exp (-(1/4) * z^2) + |z|^(2 + m) * exp (-(1/4) * z^2)) := by
    funext z
    have h : |z|^2 * |z|^m = |z|^(2 + m) := by
      by_cases hz : z = 0
      · simp only [hz, abs_zero]
        by_cases hm0 : m = 0
        · simp [hm0]
        · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
          simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul]
          rw [zero_rpow (two_add_ne_zero_of_nonneg' hm)]
      · have hz' : 0 < |z| := abs_pos.mpr hz
        rw [← rpow_natCast, ← rpow_add hz']
        ring_nf
    ring_nf; rw [h]; ring
  rw [h_expand]
  exact ((h_exp.add h_poly_m).add h_poly_2).add h_poly_2m

/-- `C * (1 + |z|²) * (1 + |z|^m) * exp(-z²/4)` is integrable. -/
lemma integrable_const_mul_one_add_sq_mul_one_add_rpow_mul_exp (C m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : ℝ => C * (1 + |z|^2) * (1 + |z|^m) * exp (-(1/4) * z^2)) := by
  have h := (integrable_one_add_sq_mul_one_add_rpow_mul_exp m hm).const_mul C
  convert h using 1
  funext z; ring

end Gaussian
