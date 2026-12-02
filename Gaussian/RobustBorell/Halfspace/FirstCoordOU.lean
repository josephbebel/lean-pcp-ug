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
import ForMathlib.Data.Real.MulCancelCompat

/-!
# OU smoothing of a first-coordinate halfspace

The explicit formula `P_t 1_{x_1 ≥ c}(x) = Φ((e^{-t}x_1 - c) / √(1-e^{-2t}))` for the
Ornstein–Uhlenbeck semigroup applied to the indicator of a first-coordinate halfspace
(`ornsteinUhlenbeck_firstCoord_halfspace`).
-/

open Finset
namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- **Ornstein–Uhlenbeck semigroup on a first-coordinate half-space.**

For `n > 0`, `t > 0` and the half-space `B = {x | x_1 ≥ c}`,
  `P_t 1_B(x) = Φ((e^{-t}x_1 - c) / √(1-e^{-2t}))`.

By the definition of `P_t` and `gaussianMeasure_halfspace_linearForm`:
  P_t 1_B(x) = ∫ 1_B(e^{-t}x + √(1-e^{-2t})z) dγ_n(z)
            = γ_n({z | √(1-e^{-2t})z_1 ≥ c - e^{-t}x_1})
            = 1 - Φ((c - e^{-t}x_1) / √(1-e^{-2t}))
            = Φ((e^{-t}x_1 - c) / √(1-e^{-2t})).

Since `e^{-t}/√(1-e^{-2t}) = 1/√(e^{2t}-1)`, this also equals `Φ((x_1 - e^t c) / √(e^{2t} - 1))`
(see `ornsteinUhlenbeck_firstCoord_halfspace'`). -/
lemma ornsteinUhlenbeck_firstCoord_halfspace (n : ℕ) (hn : 0 < n) (t c : ℝ) (ht : 0 < t)
    (x : Fin n → ℝ) :
    let i₀ : Fin n := ⟨0, hn⟩
    let B : Set (Fin n → ℝ) := {y | y i₀ ≥ c}
    ornsteinUhlenbeck' n t (setIndicator' B) x =
    stdNormalCDF ((Real.exp (-t) * x i₀ - c) / Real.sqrt (1 - Real.exp (-2*t))) := by
  intro i₀ B
  simp only [ornsteinUhlenbeck', gaussianNoiseOp, setIndicator']

  let ρ := Real.exp (-t)
  let σ := Real.sqrt (1 - ρ^2)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt_one : ρ < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hρ_sq_lt_one : ρ^2 < 1 := by
    have h1 : ρ^2 = ρ * ρ := sq ρ
    have h2 : ρ * ρ < ρ * 1 := by
      -- `ForMathlib.Compat.mul_lt_mul_of_pos_left_real` avoids the `PosMulStrictMono ℝ` instance
      simpa using
        (ForMathlib.Compat.mul_lt_mul_of_pos_left_real (a := ρ) (b := ρ) (c := (1 : ℝ)) hρ_pos hρ_lt_one)
    calc ρ^2 = ρ * ρ := h1
      _ < ρ * 1 := h2
      _ = ρ := mul_one ρ
      _ < 1 := hρ_lt_one
  have hσ_sq_pos : 0 < 1 - ρ^2 := by linarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos

  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  -- ρ² = e^{-2t}
  have hρ_eq : ρ = Real.exp (-t) := rfl
  have hρ_sq_eq : ρ^2 = Real.exp (-2*t) := by
    simp only [ρ]
    rw [sq, ← Real.exp_add]
    ring_nf
  have hσ_sq_eq : 1 - ρ^2 = 1 - Real.exp (-2*t) := by rw [hρ_sq_eq]

  -- ∫ 1_B(ρx + σz) dγn = γn({z | (ρx + σz)_{i₀} ≥ c}) = γn({z | σ z_{i₀} ≥ c - ρ x_{i₀}})
  have h_set_eq : {z : Fin n → ℝ | (fun i => ρ * x i + σ * z i) i₀ ≥ c} =
      {z : Fin n → ℝ | σ * z i₀ ≥ c - ρ * x i₀} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith

  -- As a linear-form half-space: {z | σ z_{i₀} ≥ c - ρ x_{i₀}} = {z | ∑ i, a i * z i ≥ b'}
  -- with a i = σ for i = i₀ and 0 otherwise, and b' = c - ρ x_{i₀}
  let a : Fin n → ℝ := fun i => if i = i₀ then σ else 0
  let b' := c - ρ * x i₀

  have h_linear_eq : {z : Fin n → ℝ | σ * z i₀ ≥ c - ρ * x i₀} =
      {z : Fin n → ℝ | ∑ i, a i * z i ≥ b'} := by
    ext z
    simp only [Set.mem_ofPred_eq, a, b']
    have h_sum : ∑ i, (if i = i₀ then σ else 0) * z i = σ * z i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [h_sum]

  -- √(∑ i, a i²) = σ
  have h_sum_sq : ∑ i : Fin n, (a i)^2 = σ^2 := by
    simp only [a]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h

  have h_sum_sq_pos : 0 < ∑ i : Fin n, (a i)^2 := by
    rw [h_sum_sq]
    exact sq_pos_of_pos hσ_pos

  -- `gaussianMeasure_halfspace_linearForm`
  have h_measure := gaussianMeasure_halfspace_linearForm n a b' h_sum_sq_pos

  have h_sqrt_eq : Real.sqrt (∑ i : Fin n, (a i)^2) = σ := by
    rw [h_sum_sq, Real.sqrt_sq (le_of_lt hσ_pos)]

  -- the integral of the indicator is the measure of the set
  have hB'_meas : MeasurableSet {z : Fin n → ℝ | ∑ i, a i * z i ≥ b'} := by
    apply measurableSet_le
    · exact measurable_const
    · apply Finset.measurable_sum; intro i _
      exact measurable_const.mul (measurable_pi_apply i)

  have h_integral_eq_measure :
      ∫ (w : Fin n → ℝ), (if (fun i => ρ * x i + σ * w i) ∈ B then (1 : ℝ) else 0) ∂γn =
      (γn {w : Fin n → ℝ | (fun i => ρ * x i + σ * w i) i₀ ≥ c}).toReal := by
    have h_indicator : (fun (w : Fin n → ℝ) => if (fun i => ρ * x i + σ * w i) ∈ B then (1 : ℝ) else 0) =
        (fun (w : Fin n → ℝ) => if (fun i => ρ * x i + σ * w i) i₀ ≥ c then 1 else 0) := by
      ext w; simp only [B, Set.mem_ofPred_eq]
    rw [h_indicator]
    have h_meas' : MeasurableSet {w : Fin n → ℝ | (fun i => ρ * x i + σ * w i) i₀ ≥ c} := by
      apply measurableSet_le
      · exact measurable_const
      · exact measurable_const.add (measurable_const.mul (measurable_pi_apply i₀))
    have h_ite_eq_indicator : (fun (w : Fin n → ℝ) => if (fun i => ρ * x i + σ * w i) i₀ ≥ c then (1 : ℝ) else 0) =
        {w : Fin n → ℝ | (fun i => ρ * x i + σ * w i) i₀ ≥ c}.indicator (1 : (Fin n → ℝ) → ℝ) := by
      ext w
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    rw [h_ite_eq_indicator, MeasureTheory.integral_indicator_one h_meas']
    rfl

  -- write the integrand with ρ = e^{-t} and σ = √(1 - ρ²)
  have hnorm :
      (∫ (z : Fin n → ℝ),
          (if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) ∈ B then (1 : ℝ) else 0)
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) =
        ∫ (w : Fin n → ℝ), (if (fun i => ρ * x i + σ * w i) ∈ B then (1 : ℝ) else 0) ∂γn := by
    simp [γn, ρ, σ]
  have hmain :
      (∫ (z : Fin n → ℝ),
          (if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) ∈ B then (1 : ℝ) else 0)
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) =
        (γn {w : Fin n → ℝ | (fun i => ρ * x i + σ * w i) i₀ ≥ c}).toReal := by
    calc
      (∫ (z : Fin n → ℝ),
          (if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) ∈ B then (1 : ℝ) else 0)
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
          = ∫ (w : Fin n → ℝ), (if (fun i => ρ * x i + σ * w i) ∈ B then (1 : ℝ) else 0) ∂γn := hnorm
      _ = (γn {w : Fin n → ℝ | (fun i => ρ * x i + σ * w i) i₀ ≥ c}).toReal := h_integral_eq_measure
  refine (hmain.trans ?_)
  rw [h_set_eq, h_linear_eq]
  have h_measure' :
      (γn {x : Fin n → ℝ | ∑ i, a i * x i ≥ b'}).toReal =
        1 - stdNormalCDF (b' / Real.sqrt (∑ i : Fin n, a i ^ 2)) := by
    simpa [γn] using h_measure
  rw [h_measure', h_sqrt_eq]

  -- 1 - Φ(y) = Φ(-y)
  have h_neg : 1 - stdNormalCDF (b' / σ) = stdNormalCDF (-(b' / σ)) := by
    rw [← stdNormalCDF_neg]
  rw [h_neg]

  -- -(b'/σ) = (ρ x_{i₀} - c) / σ
  congr 1
  simp only [b', ρ, σ, hσ_sq_eq]
  ring


end Gaussian.RobustBorell
