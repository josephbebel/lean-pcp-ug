import Gaussian.Borell.Crossing
import Gaussian.RobustBorell.DerivativeBound.Constants
import Gaussian.RobustBorell.DerivativeBound.CorrelationCoefficients
import Gaussian.Borell.RtPath.FormulaHelpers
import Gaussian.Calculus.Arithmetic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Gaussian.OU.Differentiation.Block
import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds
import Gaussian.IBP.PolyGrowth.OneDim
import Gaussian.IBP.PolyGrowth.Coordinate
import Gaussian.IBP.PolyGrowth.OUPaths
import Gaussian.OU.PolynomialGrowth.PathBounds
import Gaussian.OU.PolynomialGrowth.PathDerivatives
import Gaussian.OU.PolynomialGrowth.BorellJ
import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl
import Gaussian.Borell.RtPath.Envelope
import Gaussian.Borell.RtPath.IntegrandBound
import Gaussian.Borell.RtPath.IntegralDeriv
import Gaussian.Borell.BivariateIBP.Generator
import Gaussian.Borell.BivariateIBP.Decomposition
import Gaussian.Borell.BivariateIBP.Conditional
import Gaussian.Borell.BivariateIBP.DensityIdentity
import Gaussian.Borell.BivariateIBP.Identity
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.BivariateIBP.Differentiability
import Gaussian.Borell.RtDeriv.Differentiability
import Gaussian.Borell.RtDeriv.SwapBase
import Gaussian.Borell.RtDeriv.Term1
import Gaussian.Borell.RtDeriv.Term2
import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds
import Gaussian.Borell.RtDeriv.CombinedIBP
import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
import Gaussian.Borell.RtDeriv.Integrability
import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.FStructural
import Gaussian.Borell.GradientBounds.FPoly
import Gaussian.Borell.GradientBounds.FContinuity
import Gaussian.Borell.GradientBounds.Vt
import Gaussian.Borell.GradientBounds.GStructural
import Gaussian.Borell.GradientBounds.GPoly
import Gaussian.Borell.GradientBounds.GContinuity
import Gaussian.Borell.RtDeriv.IBPIdentity
import Gaussian.Borell.RtDeriv.Formula
import Gaussian.Borell.RtPath.BoundaryValues
import Gaussian.NoiseOp.Limits
import Gaussian.Bivariate.Decomposition
import Gaussian.RobustBorell.Vt.SharpLipschitz
import Gaussian.RobustBorell.ReverseHolder.DerivativeBound
import Gaussian.RobustBorell.Vt.WeightMoment
import Gaussian.OU.Regularization.Main
open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Algebraic expansion of the squared L² error of a centered linear approximation.

Under the stated integrability hypotheses, expand the square and integrate each
term. The identity retains the linear moment and cross term; it does not identify
the error with a Hermite coefficient tail. -/
lemma linear_approx_error_expansion
    {n : ℕ} (u : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ)
    (h_u : MeasureTheory.Integrable u
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (h_u2 : MeasureTheory.Integrable (fun x => (u x)^2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (h_L : MeasureTheory.Integrable (fun x => ∑ i, x i * a i)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (h_L2 : MeasureTheory.Integrable (fun x => (∑ i, x i * a i)^2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (h_uL : MeasureTheory.Integrable (fun x => u x * ∑ i, x i * a i)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    expectedValue (fun x => (u x - ∑ i, x i * a i - expectedValue u)^2) =
    expectedValue (fun x => (u x)^2) - (expectedValue u)^2 +
    expectedValue (fun x => (∑ i, x i * a i)^2) -
    2 * expectedValue (fun x => u x * ∑ i, x i * a i) +
    2 * expectedValue u * expectedValue (fun x => ∑ i, x i * a i) := by
  classical
  unfold expectedValue gaussianMean _root_.gaussianMean
  set μ := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  haveI : MeasureTheory.IsProbabilityMeasure μ :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have h_u' : MeasureTheory.Integrable u μ := by simpa [μ] using h_u
  have h_u2' : MeasureTheory.Integrable (fun x => (u x)^2) μ := by simpa [μ] using h_u2
  have h_L' : MeasureTheory.Integrable (fun x => ∑ i, x i * a i) μ := by simpa [μ] using h_L
  have h_L2' : MeasureTheory.Integrable (fun x => (∑ i, x i * a i)^2) μ := by
    simpa [μ] using h_L2
  have h_uL' : MeasureTheory.Integrable (fun x => u x * ∑ i, x i * a i) μ := by
    simpa [μ] using h_uL
  let m : ℝ := ∫ x, u x ∂μ
  have hm : m = ∫ x, u x ∂μ := rfl
  -- Expand the square and use linearity of the integral.
  have h_expand : ∀ x, (u x - ∑ i, x i * a i - m)^2 =
      (u x)^2 + (∑ i, x i * a i)^2 + m^2
      - 2 * u x * (∑ i, x i * a i)
      - 2 * (m * u x)
      + 2 * (m * (∑ i, x i * a i)) := by
    intro x; ring
  rw [show (∫ x, u x ∂μ) = m by exact hm.symm]
  simp_rw [h_expand]
  have h_uL2 : MeasureTheory.Integrable (fun x => 2 * u x * ∑ i, x i * a i) μ := by
    simp only [mul_assoc]
    exact h_uL'.smul (2 : ℝ)
  have h_Lu2 : MeasureTheory.Integrable (fun x => 2 * (m * u x)) μ := by
    convert (h_u'.smul (2 * m)) using 1
    ext x
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h_LL2 : MeasureTheory.Integrable (fun x => 2 * (m * ∑ i, x i * a i)) μ := by
    convert (h_L'.smul (2 * m)) using 1
    ext x
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h_const : MeasureTheory.Integrable (fun _ : Fin n → ℝ => m^2) μ :=
    MeasureTheory.integrable_const _
  have h_base :
      ∫ x, (u x)^2 + (∑ i, x i * a i)^2 + m^2 ∂μ =
        ∫ x, (u x)^2 ∂μ + ∫ x, (∑ i, x i * a i)^2 ∂μ + m^2 := by
    have h_sum : MeasureTheory.Integrable (fun x => (u x)^2 + (∑ i, x i * a i)^2) μ :=
      h_u2'.add h_L2'
    calc
      ∫ x, (u x)^2 + (∑ i, x i * a i)^2 + m^2 ∂μ =
          ∫ x, (u x)^2 + (∑ i, x i * a i)^2 ∂μ + ∫ x, m^2 ∂μ := by
        simp [MeasureTheory.integral_add h_sum h_const]
      _ = ∫ x, (u x)^2 ∂μ + ∫ x, (∑ i, x i * a i)^2 ∂μ + m^2 := by
        simp [MeasureTheory.integral_add h_u2' h_L2', MeasureTheory.integral_const]
  have h_uL_int :
      ∫ x, 2 * u x * ∑ i, x i * a i ∂μ =
        2 * ∫ x, u x * ∑ i, x i * a i ∂μ := by
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := μ) (r := (2 : ℝ))
        (f := fun x => u x * ∑ i, x i * a i))
  have h_Lu_int :
      ∫ x, 2 * (m * u x) ∂μ = 2 * m * ∫ x, u x ∂μ := by
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := μ) (r := (2 * m)) (f := fun x => u x))
  have h_LL_int :
      ∫ x, 2 * (m * ∑ i, x i * a i) ∂μ =
        2 * m * ∫ x, ∑ i, x i * a i ∂μ := by
    simpa [mul_assoc] using
      (MeasureTheory.integral_const_mul (μ := μ) (r := (2 * m))
        (f := fun x => ∑ i, x i * a i))
  have h_sum2 : MeasureTheory.Integrable (fun x =>
      (u x)^2 + (∑ i, x i * a i)^2 + m^2) μ := (h_u2'.add h_L2').add h_const
  have h_sum3 : MeasureTheory.Integrable (fun x =>
      (u x)^2 + (∑ i, x i * a i)^2 + m^2 -
        2 * u x * ∑ i, x i * a i) μ := h_sum2.sub h_uL2
  have h_sum4 : MeasureTheory.Integrable (fun x =>
      (u x)^2 + (∑ i, x i * a i)^2 + m^2 -
        2 * u x * ∑ i, x i * a i - 2 * (m * u x)) μ := h_sum3.sub h_Lu2
  calc
    ∫ x, (u x)^2 + (∑ i, x i * a i)^2 + m^2 -
          2 * u x * ∑ i, x i * a i - 2 * (m * u x) +
          2 * (m * ∑ i, x i * a i) ∂μ
        = (∫ x, (u x)^2 + (∑ i, x i * a i)^2 + m^2 -
              2 * u x * ∑ i, x i * a i - 2 * (m * u x) ∂μ) +
            ∫ x, 2 * (m * ∑ i, x i * a i) ∂μ := by
          simpa using
            (MeasureTheory.integral_add (μ := μ)
              (f := fun x =>
                (u x)^2 + (∑ i, x i * a i)^2 + m^2 -
                  2 * u x * ∑ i, x i * a i - 2 * (m * u x))
              (g := fun x => 2 * (m * ∑ i, x i * a i)) h_sum4 h_LL2)
    _ = (∫ x, (u x)^2 + (∑ i, x i * a i)^2 + m^2 -
            2 * u x * ∑ i, x i * a i ∂μ) -
          ∫ x, 2 * (m * u x) ∂μ + ∫ x, 2 * (m * ∑ i, x i * a i) ∂μ := by
        simp [MeasureTheory.integral_sub h_sum3 h_Lu2]
    _ = (∫ x, (u x)^2 + (∑ i, x i * a i)^2 + m^2 ∂μ) -
          ∫ x, 2 * u x * ∑ i, x i * a i ∂μ -
          ∫ x, 2 * (m * u x) ∂μ + ∫ x, 2 * (m * ∑ i, x i * a i) ∂μ := by
        simp [MeasureTheory.integral_sub h_sum2 h_uL2]
    _ = (∫ x, (u x)^2 ∂μ + ∫ x, (∑ i, x i * a i)^2 ∂μ + m^2) -
          (2 * ∫ x, u x * ∑ i, x i * a i ∂μ) -
          (2 * m) * ∫ x, u x ∂μ + (2 * m) * ∫ x, ∑ i, x i * a i ∂μ := by
        simp [h_base, h_uL_int, h_Lu_int, h_LL_int]
    _ = (∫ x, (u x)^2 ∂μ - m^2 + ∫ x, (∑ i, x i * a i)^2 ∂μ) -
          (2 * ∫ x, u x * ∑ i, x i * a i ∂μ) +
          (2 * m) * ∫ x, ∑ i, x i * a i ∂μ := by
        ring



end Gaussian
