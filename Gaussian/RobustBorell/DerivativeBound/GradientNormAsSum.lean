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
# Correlated gradient norm as a coordinate sum

The correlated expectation `E_ρ[|∇v(X) - ∇w(Y)|²]` of the squared Euclidean gradient difference
is the sum over coordinates of `E_ρ[(∂ᵢv(X) - ∂ᵢw(Y))²]`.
-/

open Finset
namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- `E_ρ[|∇v(X) - ∇w(Y)|²] = Σᵢ E_ρ[(∂ᵢv(X) - ∂ᵢw(Y))²]`, with `|·|` the Euclidean norm, provided
each coordinate term is integrable. -/
lemma gradient_norm_as_sum
    {n : ℕ} (v w : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (h_int : ∀ i : Fin n,
      MeasureTheory.Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          (gradient' v (fun j => (xy j).1) i - gradient' w (fun j => (xy j).2) i)^2)
        (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    gaussianExpectation ρ (fun x y => (euclideanNorm n (gradient' v x - gradient' w y))^2) =
    ∑ i : Fin n, gaussianExpectation ρ (fun x y => (gradient' v x i - gradient' w y i)^2) := by
  unfold euclideanNorm gaussianExpectation
  -- √(Σᵢ zᵢ²)² = Σᵢ zᵢ² for nonnegative sums
  simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  -- Linearity of the integral.
  rw [MeasureTheory.integral_finsetSum]
  · rfl
  · -- Integrability of each summand.
    intro i _
    simpa using h_int i


end Gaussian.RobustBorell
