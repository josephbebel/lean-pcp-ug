import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Gaussian.Bivariate.Coupling.Basic

/-!
# Characteristic function of the bivariate Gaussian

For `ρ² ≤ 1`, the pushforward of two independent standard Gaussians by `gaussianCoupling ρ`
(and by its composition with `Prod.swap`) has characteristic function
`L ↦ exp(-(L₁² + 2ρL₁L₂ + L₂²)/2)`.
-/

namespace Gaussian
open _root_.MeasureTheory

set_option maxHeartbeats 400000
/-- Characteristic function of the coupling law: for `ρ² ≤ 1` and a continuous linear functional
`L` on `ℝ × ℝ` with coefficients `L₁ = L (1, 0)` and `L₂ = L (0, 1)`, the characteristic
function of `(μ × μ).map (gaussianCoupling ρ)` at `L` is `exp(-(L₁² + 2ρL₁L₂ + L₂²)/2)`. -/
lemma charFunDual_gaussianCoupling (ρ : ℝ) (hρ : ρ^2 ≤ 1) (L : ℝ × ℝ →L[ℝ] ℝ) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let L₁ := L.comp (.inl ℝ ℝ ℝ) 1
    let L₂ := L.comp (.inr ℝ ℝ ℝ) 1
    charFunDual ((μ.prod μ).map (gaussianCoupling ρ)) L =
      Complex.exp (-(L₁^2 + 2*ρ*L₁*L₂ + L₂^2) / 2) := by
  set μ := ProbabilityTheory.gaussianReal 0 1
  set L₁ := L.comp (.inl ℝ ℝ ℝ) 1
  set L₂ := L.comp (.inr ℝ ℝ ℝ) 1

  show charFunDual ((μ.prod μ).map (gaussianCoupling ρ)) L =
    Complex.exp (-(L₁^2 + 2*ρ*L₁*L₂ + L₂^2) / 2)

  -- Change of variables through `integral_map`
  rw [charFunDual_apply]
  rw [integral_map (gaussianCoupling ρ).measurable.aemeasurable]
  rotate_left
  · exact (Measurable.aestronglyMeasurable (by fun_prop : Measurable _))

  -- `L (gaussianCoupling ρ v) = (L₁ + ρL₂) v₁ + √(1-ρ²) L₂ v₂` by linearity
  have simp_form : ∀ v : ℝ × ℝ, L (gaussianCoupling ρ v) =
      (L₁ + ρ*L₂) * v.1 + Real.sqrt (1 - ρ^2) * L₂ * v.2 := by
    intro ⟨z₁, z₂⟩
    rw [gaussianCoupling_apply]
    change L (z₁, ρ * z₁ + Real.sqrt (1 - ρ^2) * z₂) =
      (L (1, 0) + ρ * L (0, 1)) * z₁ + Real.sqrt (1 - ρ^2) * L (0, 1) * z₂
    conv_lhs => rw [show (z₁, ρ * z₁ + Real.sqrt (1 - ρ^2) * z₂) =
                     z₁ • (1, 0) + (ρ * z₁ + Real.sqrt (1 - ρ^2) * z₂) • (0, 1) by
                   ext <;> simp [Prod.smul_mk]]
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

  simp_rw [simp_form]

  -- Fubini (`integral_prod`)
  rw [integral_prod]
  rotate_left
  · -- The integrand has norm at most 1, so it is integrable for a finite measure
    have h_bound : ∀ x : ℝ × ℝ, ‖Complex.exp (↑((L₁ + ρ * L₂) * x.1 + Real.sqrt (1 - ρ^2) * L₂ * x.2) * Complex.I)‖ ≤ ‖(1 : ℂ)‖ := by
      intro x
      simp only [Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h_ae : ∀ᵐ x ∂(μ.prod μ), ‖Complex.exp (↑((L₁ + ρ * L₂) * x.1 + Real.sqrt (1 - ρ^2) * L₂ * x.2) * Complex.I)‖ ≤ ‖(1 : ℂ)‖ := by
      exact ae_of_all _ h_bound
    exact Integrable.mono (integrable_const (1 : ℂ)) (by fun_prop) h_ae

  -- Split the exponential: exp((a*x + b*y)*I) = exp(a*x*I) * exp(b*y*I)
  have exp_split : ∀ x y, Complex.exp (↑((L₁ + ρ * L₂) * x + Real.sqrt (1 - ρ^2) * L₂ * y) * Complex.I) =
      Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I) * Complex.exp (↑(Real.sqrt (1 - ρ^2) * L₂ * y) * Complex.I) := by
    intros; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [exp_split]

  have h_int : ∀ x, ∫ (y : ℝ), Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I) *
      Complex.exp (↑(Real.sqrt (1 - ρ^2) * L₂ * y) * Complex.I) ∂μ =
    Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I) *
      ∫ (y : ℝ), Complex.exp (↑(Real.sqrt (1 - ρ^2) * L₂ * y) * Complex.I) ∂μ := by
    intro x; exact integral_const_mul _ _
  simp_rw [h_int]

  -- The inner integral is the characteristic function of `μ` at `√(1-ρ²) L₂`
  have inner : ∫ (y : ℝ), Complex.exp (↑(Real.sqrt (1 - ρ^2) * L₂ * y) * Complex.I) ∂μ =
      Complex.exp (-(Real.sqrt (1 - ρ^2) * L₂)^2 / 2) := by
    trans charFun μ (Real.sqrt (1 - ρ^2) * L₂)
    · rfl
    · rw [ProbabilityTheory.charFun_gaussianReal]; simp; ring_nf

  simp_rw [inner]

  -- The outer integral is the characteristic function of `μ` at `L₁ + ρL₂`, times a constant
  have hmul :
      ∫ (x : ℝ), Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I) *
        Complex.exp (-(↑(Real.sqrt (1 - ρ ^ 2)) * ↑L₂) ^ 2 / 2) ∂μ =
      (∫ (x : ℝ), Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I) ∂μ) *
        Complex.exp (-(↑(Real.sqrt (1 - ρ ^ 2)) * ↑L₂) ^ 2 / 2) := by
    simpa using (integral_mul_const
      (f := fun x : ℝ => Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I))
      (r := Complex.exp (-(↑(Real.sqrt (1 - ρ ^ 2)) * ↑L₂) ^ 2 / 2))
      (μ := μ))
  rw [hmul]

  have outer : ∫ (x : ℝ), Complex.exp (↑((L₁ + ρ * L₂) * x) * Complex.I) ∂μ =
      Complex.exp (-((L₁ + ρ * L₂)^2 / 2)) := by
    trans charFun μ (L₁ + ρ * L₂)
    · rfl
    · rw [ProbabilityTheory.charFun_gaussianReal]; norm_num

  rw [outer, ← Complex.exp_add]

  -- `(L₁ + ρL₂)² + (1-ρ²)L₂² = L₁² + 2ρL₁L₂ + L₂²`
  congr 1
  have hsq : (Real.sqrt (1 - ρ^2))^2 = 1 - ρ^2 := Real.sq_sqrt (by linarith [hρ])
  have hsq_c : (↑(Real.sqrt (1 - ρ^2)) : ℂ)^2 = (↑1 - ↑ρ^2 : ℂ) := by
    exact_mod_cast hsq
  conv_lhs => arg 2; arg 1; rw [mul_pow, hsq_c]
  ring

/-- Characteristic function of the swapped coupling law
`(μ × μ).map (Prod.swap ∘ gaussianCoupling ρ)` for `ρ² ≤ 1`: it is also
`exp(-(L₁² + 2ρL₁L₂ + L₂²)/2)`, since the covariance matrix is symmetric under the swap. -/
lemma charFunDual_swap_gaussianCoupling (ρ : ℝ) (hρ : ρ^2 ≤ 1) (L : ℝ × ℝ →L[ℝ] ℝ) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let L₁ := L.comp (.inl ℝ ℝ ℝ) 1
    let L₂ := L.comp (.inr ℝ ℝ ℝ) 1
    charFunDual ((μ.prod μ).map (Prod.swap ∘ gaussianCoupling ρ)) L =
      Complex.exp (-(L₁^2 + 2*ρ*L₁*L₂ + L₂^2) / 2) := by
  set μ := ProbabilityTheory.gaussianReal 0 1
  change charFunDual ((μ.prod μ).map (Prod.swap ∘ gaussianCoupling ρ)) L = _
  rw [show Prod.swap ∘ gaussianCoupling ρ =
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap ∘ gaussianCoupling ρ by rfl]
  rw [← Measure.map_map
    (by fun_prop : Measurable (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap)
    (gaussianCoupling ρ).measurable]
  rw [charFunDual_map]
  rw [charFunDual_gaussianCoupling ρ hρ]
  congr 1
  simp [ContinuousLinearEquiv.prodComm]
  ring
end Gaussian
