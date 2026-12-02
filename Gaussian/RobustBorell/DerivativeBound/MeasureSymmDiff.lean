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

/-!
# Gaussian measure of a symmetric difference

The Gaussian measure of `A △ B` equals the `L¹` distance between the indicators of `A` and `B`.
-/

open Finset
namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- `γ(A △ B) = ‖1_A - 1_B‖_{L¹(γ)}` for measurable `A` and `B`. -/
lemma gaussianMeasure_symmDiff_eq_l1Dist_indicators (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussianMeasure' n (symmDiff A B) =
    gaussianL1Distance' n (gaussianIndicator A) (gaussianIndicator B) := by
  simp only [gaussianMeasure', gaussianL1Distance', gaussianIndicator, setIndicator']
  -- `|1_A - 1_B|` is the indicator of `A △ B`.
  have h_eq : ∀ x, |((if x ∈ A then (1 : ℝ) else 0) - (if x ∈ B then 1 else 0))| =
      (symmDiff A B).indicator (1 : (Fin n → ℝ) → ℝ) x := by
    intro x
    simp only [Set.indicator, Pi.one_apply, symmDiff]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB, Set.mem_union, Set.mem_sdiff]
  simp_rw [h_eq]
  rw [MeasureTheory.integral_indicator (hA.symmDiff hB)]
  simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rfl

end Gaussian.RobustBorell
