import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Third absolute moment of the standard Gaussian

`∫ z, |z|^3 ∂(gaussianReal 0 1) = 4 / √(2 * π)`
(`GaussianMoment.integral_abs_pow_three_gaussianReal_zero_one`). The proof reduces to the half-line
integral `∫_0^∞ z³ e^{-z²/2} dz = 2`, computed with the Gamma-function formula for
`∫_0^∞ x^q e^{-b x^p} dx`. Third absolute moments of this kind bound the error terms of Lindeberg
replacement arguments for invariance principles.
-/

namespace ForMathlib

open scoped BigOperators Real Topology

open MeasureTheory Set Filter ProbabilityTheory

noncomputable section

namespace GaussianMoment

lemma integrableOn_exp_neg_mul_Ioi (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => rexp (-(a * x))) (Ioi (0 : ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (c := (0 : ℝ)) (by linarith)
  simpa [neg_mul] using h

lemma integrableOn_mul_exp_neg_mul_Ioi (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x * rexp (-b * x)) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x _hx
  simp [Real.rpow_one]

/-- `∫_0^∞ x e^{-b x} dx = 1 / b²` for `b > 0`. -/
lemma integral_Ioi_mul_exp_neg_mul (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ in Ioi (0 : ℝ), x * rexp (-b * x)) = b⁻¹ ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (1 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb
  have hGamma : Real.Gamma (2 : ℝ) = 1 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  have hb_nonneg : 0 ≤ b := le_of_lt hb
  calc
    (∫ x : ℝ in Ioi (0 : ℝ), x * rexp (-b * x))
        = ∫ x : ℝ in Ioi (0 : ℝ), x ^ (1 : ℝ) * rexp (-b * x ^ (1 : ℝ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro x _hx
          simp [Real.rpow_one]
    _ = b⁻¹ ^ 2 := by
          rw [h]
          rw [show (-(1 + 1) / (1 : ℝ)) = -(2 : ℝ) by norm_num]
          rw [Real.rpow_neg hb_nonneg (2 : ℝ), Real.rpow_two]
          norm_num [hGamma, pow_two]

/-- `∫_0^∞ x³ e^{-b x²} dx = 1 / (2b²)` for `b > 0`. -/
lemma integral_Ioi_pow_three_mul_exp_neg_mul_sq (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ in Ioi (0 : ℝ), x ^ 3 * rexp (-(b * x ^ 2))) = (2 * b ^ 2)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (3 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb
  have hGamma : Real.Gamma (2 : ℝ) = 1 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  have hb_nonneg : 0 ≤ b := le_of_lt hb
  calc
    (∫ x : ℝ in Ioi (0 : ℝ), x ^ 3 * rexp (-(b * x ^ 2)))
        = ∫ x : ℝ in Ioi (0 : ℝ), x ^ (3 : ℝ) * rexp (-b * x ^ (2 : ℝ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro x _hx
          simp
    _ = (2 * b ^ 2)⁻¹ := by
          rw [h]
          rw [show (-(3 + 1) / (2 : ℝ)) = -(2 : ℝ) by norm_num]
          rw [Real.rpow_neg hb_nonneg (2 : ℝ), Real.rpow_two]
          norm_num [hGamma]

/-- The third absolute moment of the standard Gaussian: `E|Z|³ = 4 / √(2π)`. -/
lemma integral_abs_pow_three_gaussianReal_zero_one :
    (∫ z : ℝ, |z| ^ 3 ∂(gaussianReal 0 (1 : NNReal))) = 4 / Real.sqrt (2 * π) := by
  have hv : (1 : NNReal) ≠ 0 := by simp
  -- change measure to density
  have hdens :
      (∫ z : ℝ, |z| ^ 3 ∂(gaussianReal 0 (1 : NNReal))) =
        ∫ z : ℝ, |z| ^ 3 * gaussianPDFReal (0 : ℝ) (1 : NNReal) z := by
    -- `integral_gaussianReal_eq_integral_smul` gives `gaussianPDFReal * |z|^3`.
    simp [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := (0 : ℝ)) (v := (1 : NNReal))
      (f := fun z : ℝ => (|z| ^ 3 : ℝ)) hv, smul_eq_mul, mul_comm]
  have hpdf : gaussianPDFReal (0 : ℝ) (1 : NNReal) =
      fun z : ℝ => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
    ext z
    simp [ProbabilityTheory.gaussianPDFReal, pow_two, sub_eq_add_neg,
      mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
  have hsplit :
      (∫ z : ℝ, |z| ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2))) =
        2 * ∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2)) := by
    have := (integral_comp_abs (f := fun x : ℝ =>
      x ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2))))
    simpa [abs_pow, pow_mul, mul_assoc, mul_left_comm, mul_comm] using this
  have hIoi :
      (∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2))) =
        (Real.sqrt (2 * π))⁻¹ * 2 := by
    have hconst :
        (∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2)))
          =
        ∫ z : ℝ in Ioi (0 : ℝ), (Real.sqrt (2 * π))⁻¹ *
          (z ^ 3 * Real.exp (-(z ^ 2) / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro z _hz
      ring
    have hb : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have h := integral_Ioi_pow_three_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) hb
    have hraw' :
        (∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * Real.exp (-((1 / 2 : ℝ) * z ^ 2))) = 2 := by
      norm_num at h
      exact h
    have hraw :
        (∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * Real.exp (-(z ^ 2) / 2)) = 2 := by
      calc
        (∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * Real.exp (-(z ^ 2) / 2))
            = ∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * Real.exp (-((1 / 2 : ℝ) * z ^ 2)) := by
              refine setIntegral_congr_fun measurableSet_Ioi ?_
              intro z _hz
              ring_nf
        _ = 2 := hraw'
    calc
      (∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2)))
          = ∫ z : ℝ in Ioi (0 : ℝ), (Real.sqrt (2 * π))⁻¹ *
              (z ^ 3 * Real.exp (-(z ^ 2) / 2)) := hconst
      _ = (Real.sqrt (2 * π))⁻¹ *
            ∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * Real.exp (-(z ^ 2) / 2) := by
              rw [integral_const_mul]
      _ = (Real.sqrt (2 * π))⁻¹ * 2 := by
              rw [hraw]
  calc
    (∫ z : ℝ, |z| ^ 3 ∂(gaussianReal 0 (1 : NNReal)))
        = ∫ z : ℝ, |z| ^ 3 * gaussianPDFReal (0 : ℝ) (1 : NNReal) z := by
          rw [hdens]
    _ = ∫ z : ℝ, |z| ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2)) := by
          rw [hpdf]
    _ = 2 * ∫ z : ℝ in Ioi (0 : ℝ), z ^ 3 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2)) := by
          rw [hsplit]
    _ = 2 * ((Real.sqrt (2 * π))⁻¹ * 2) := by
          rw [hIoi]
    _ = 4 / Real.sqrt (2 * π) := by
          ring_nf

end GaussianMoment

end

end ForMathlib
