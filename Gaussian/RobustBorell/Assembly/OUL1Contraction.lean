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
# `L¹` contraction of the Ornstein–Uhlenbeck semigroup

For bounded measurable `f, g` and `t ≥ 0`, the Ornstein–Uhlenbeck semigroup does not increase the
Gaussian `L¹` distance: `‖P_t f - P_t g‖₁ ≤ ‖f - g‖₁`. It is the noise-operator contraction with
`ρ = e^{-t}`.
-/

open Finset
namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- For bounded measurable `f, g` and `t ≥ 0`, `‖P_t f - P_t g‖₁ ≤ ‖f - g‖₁` in Gaussian `L¹`. -/
lemma ornsteinUhlenbeck_l1_contraction (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) (hg_bdd : ∃ M, ∀ x, |g x| ≤ M)
    (t : ℝ) (ht : 0 ≤ t) :
    l1Dist (ornsteinUhlenbeck' n t f) (ornsteinUhlenbeck' n t g) ≤ l1Dist f g := by
  simp only [l1Dist, gaussianL1Distance', ornsteinUhlenbeck']
  -- `L¹` contraction of the noise operator with `ρ = e^{-t}`
  have hρ_sq : (Real.exp (-t))^2 ≤ 1 := by
    have h1 : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have h2 : 0 ≤ Real.exp (-t) := Real.exp_pos (-t) |>.le
    calc (Real.exp (-t))^2 = Real.exp (-t) * Real.exp (-t) := sq _
      _ ≤ 1 * 1 := mul_le_mul h1 h1 h2 (by linarith)
      _ = 1 := one_mul 1
  exact gaussianNoiseOp_contraction_L1 n (Real.exp (-t)) f g hρ_sq hf_meas hg_meas hf_bdd hg_bdd


end Gaussian.RobustBorell
