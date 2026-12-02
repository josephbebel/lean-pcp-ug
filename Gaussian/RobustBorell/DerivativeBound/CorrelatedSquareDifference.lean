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

/-- **Correlated Gaussian expectation of a squared difference.**

For bounded measurable `b, c` and `0 < ρ < 1`, expand
`E_ρ[(b(X) - c(Y))²] = E[b²] + E[c²] - 2·E_ρ[b(X)c(Y)]`.
Boundedness supplies integrability, and the standard Gaussian marginals identify
the two square terms. This is an expectation decomposition, without a Hermite-series
expansion of the mixed term. -/
lemma correlated_expectation_squared_diff
    {n : ℕ} (b c : (Fin n → ℝ) → ℝ) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bdd : ∃ M : ℝ, ∀ x, |b x| ≤ M) (hc_bdd : ∃ M : ℝ, ∀ x, |c x| ≤ M) :
    gaussianExpectation ρ (fun x y => (b x - c y)^2) =
    expectedValue (fun x => (b x)^2) + expectedValue (fun x => (c x)^2) -
    2 * gaussianExpectation ρ (fun x y => b x * c y) := by
  /-
  **Proof Strategy**:
  1. Expand (b(x) - c(y))² = b(x)² + c(y)² - 2·b(x)·c(y) algebraically
  2. Use linearity of integration to split the integral
  3. Use marginal properties: E_ρ[f(X)] = E[f] for functions of X alone

  The key measure-theoretic facts needed:
  - Linearity: ∫ (f + g) = ∫ f + ∫ g
  - Marginals: The bivariate Gaussian (X,Y) has standard Gaussian marginals
  -/
  unfold gaussianExpectation expectedValue gaussianMean _root_.gaussianMean
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  -- Expand the squared difference
  have h_expand : ∀ x y, (b x - c y)^2 = (b x)^2 + (c y)^2 - 2 * b x * c y := by
    intro x y; ring
  simp_rw [h_expand]
  -- Measurability of projections
  have hX_meas : Measurable X :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hY_meas : Measurable Y :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  -- Integrability via boundedness (probability measure)
  have hb2_meas : Measurable (fun x => (b x)^2) := by
    simpa using (hb_meas.pow_const (2 : ℕ))
  have hc2_meas : Measurable (fun x => (c x)^2) := by
    simpa using (hc_meas.pow_const (2 : ℕ))
  have h_b_int : MeasureTheory.Integrable (fun x => (b x)^2) γn := by
    obtain ⟨Mb, hMb⟩ := hb_bdd
    have h_bound : ∀ᵐ x ∂γn, ‖(b x)^2‖ ≤ Mb^2 := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hb := hMb x
      have hb_nonneg : 0 ≤ |b x| := abs_nonneg _
      have hMb_nonneg : 0 ≤ Mb := le_trans hb_nonneg hb
      have h_sq : |b x|^2 ≤ Mb^2 := by
        have h_mul := mul_le_mul hb hb hb_nonneg hMb_nonneg
        simpa [pow_two] using h_mul
      simpa [Real.norm_eq_abs, abs_pow] using h_sq
    exact MeasureTheory.Integrable.of_bound hb2_meas.aestronglyMeasurable (Mb^2) h_bound
  have h_c_int : MeasureTheory.Integrable (fun x => (c x)^2) γn := by
    obtain ⟨Mc, hMc⟩ := hc_bdd
    have h_bound : ∀ᵐ x ∂γn, ‖(c x)^2‖ ≤ Mc^2 := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hc := hMc x
      have hc_nonneg : 0 ≤ |c x| := abs_nonneg _
      have hMc_nonneg : 0 ≤ Mc := le_trans hc_nonneg hc
      have h_sq : |c x|^2 ≤ Mc^2 := by
        have h_mul := mul_le_mul hc hc hc_nonneg hMc_nonneg
        simpa [pow_two] using h_mul
      simpa [Real.norm_eq_abs, abs_pow] using h_sq
    exact MeasureTheory.Integrable.of_bound hc2_meas.aestronglyMeasurable (Mc^2) h_bound
  have h_bc_int : MeasureTheory.Integrable (fun xy => b (X xy) * c (Y xy)) μn := by
    obtain ⟨Mb, hMb⟩ := hb_bdd
    obtain ⟨Mc, hMc⟩ := hc_bdd
    have h_bound : ∀ᵐ xy ∂μn, ‖b (X xy) * c (Y xy)‖ ≤ Mb * Mc := by
      refine Filter.Eventually.of_forall ?_
      intro xy
      have hb := hMb (X xy)
      have hc := hMc (Y xy)
      have hMb_nonneg : 0 ≤ Mb := le_trans (abs_nonneg _) hb
      have h_mul : |b (X xy)| * |c (Y xy)| ≤ Mb * Mc :=
        mul_le_mul hb hc (abs_nonneg _) hMb_nonneg
      simpa [Real.norm_eq_abs, abs_mul] using h_mul
    exact MeasureTheory.Integrable.of_bound
      ((hb_meas.comp hX_meas).aestronglyMeasurable.mul (hc_meas.comp hY_meas).aestronglyMeasurable)
      (Mb * Mc) h_bound
  have h_bX_int : MeasureTheory.Integrable (fun xy => (b (X xy))^2) μn := by
    -- Transfer integrability from γn via the X-marginal
    have := integrable_comp_X_of_integrable (ρ := ρ) h_b_int
    simpa [Function.comp, X] using this
  have h_cY_int : MeasureTheory.Integrable (fun xy => (c (Y xy))^2) μn := by
    have := integrable_comp_Y_of_integrable (ρ := ρ) hρ h_c_int
    simpa [Function.comp, Y] using this
  -- Split the integral using linearity
  have h_split :
      ∫ xy, (b (X xy))^2 + (c (Y xy))^2 - 2 * b (X xy) * c (Y xy) ∂μn =
        ∫ xy, (b (X xy))^2 ∂μn +
          ∫ xy, (c (Y xy))^2 ∂μn -
          2 * ∫ xy, b (X xy) * c (Y xy) ∂μn := by
    have h_sum_int : MeasureTheory.Integrable (fun xy => (b (X xy))^2 + (c (Y xy))^2) μn :=
      h_bX_int.add h_cY_int
    have h_two_int : MeasureTheory.Integrable (fun xy => 2 * b (X xy) * c (Y xy)) μn := by
      simp only [mul_assoc]
      exact h_bc_int.smul (2 : ℝ)
    have h_two :
        ∫ xy, 2 * b (X xy) * c (Y xy) ∂μn =
          2 * ∫ xy, b (X xy) * c (Y xy) ∂μn := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μn) (r := (2 : ℝ))
          (f := fun xy => b (X xy) * c (Y xy)))
    calc
      ∫ xy, (b (X xy))^2 + (c (Y xy))^2 - 2 * b (X xy) * c (Y xy) ∂μn
          = ∫ xy, (b (X xy))^2 + (c (Y xy))^2 ∂μn -
              ∫ xy, 2 * b (X xy) * c (Y xy) ∂μn := by
              simp [MeasureTheory.integral_sub h_sum_int h_two_int]
      _ = ∫ xy, (b (X xy))^2 ∂μn + ∫ xy, (c (Y xy))^2 ∂μn -
            2 * ∫ xy, b (X xy) * c (Y xy) ∂μn := by
        simp [MeasureTheory.integral_add h_bX_int h_cY_int, h_two]
  -- Use marginal equalities for the first two terms
  have hX_map : μn.map X = γn := bivariateGaussian_X_marginal n ρ
  have hY_map : μn.map Y = γn := bivariateGaussian_Y_marginal n ρ hρ
  have h_int_b :
      ∫ xy, (b (X xy))^2 ∂μn = ∫ x, (b x)^2 ∂γn := by
    have hX_ae : AEMeasurable X μn := hX_meas.aemeasurable
    have h_meas : MeasureTheory.AEStronglyMeasurable (fun x => (b x)^2) (μn.map X) :=
      hb2_meas.aestronglyMeasurable
    rw [← hX_map, MeasureTheory.integral_map hX_ae h_meas]
  have h_int_c :
      ∫ xy, (c (Y xy))^2 ∂μn = ∫ x, (c x)^2 ∂γn := by
    have hY_ae : AEMeasurable Y μn := hY_meas.aemeasurable
    have h_meas : MeasureTheory.AEStronglyMeasurable (fun x => (c x)^2) (μn.map Y) :=
      hc2_meas.aestronglyMeasurable
    rw [← hY_map, MeasureTheory.integral_map hY_ae h_meas]
  -- Assemble
  simp [μn, γn, X, Y, h_int_b, h_int_c, h_split]


end Gaussian
