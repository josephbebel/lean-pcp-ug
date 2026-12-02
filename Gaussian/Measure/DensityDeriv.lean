import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Derivative of the standard Gaussian density

The density `φ = gaussianPDFReal 0 1` is differentiable with `φ'(z) = -z φ(z)`, the identity
behind Gaussian integration by parts.
-/

namespace Gaussian
open Real

/-- The standard Gaussian PDF `gaussianPDFReal 0 1` is differentiable at every point. -/
lemma differentiableAt_gaussianPDFReal_standard (z : ℝ) :
    DifferentiableAt ℝ (ProbabilityTheory.gaussianPDFReal 0 1) z := by
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one, mul_one]
  apply DifferentiableAt.const_mul
  have h_inner : DifferentiableAt ℝ (fun y => -y ^ 2 / 2) z := by
    apply DifferentiableAt.div_const
    apply DifferentiableAt.neg
    exact differentiableAt_pow 2
  exact Real.differentiableAt_exp.comp z h_inner

/-- The standard Gaussian PDF `gaussianPDFReal 0 1` is differentiable on `ℝ`. -/
lemma differentiable_gaussianPDFReal_standard :
    Differentiable ℝ (ProbabilityTheory.gaussianPDFReal 0 1) :=
  fun z => differentiableAt_gaussianPDFReal_standard z

/-- The standard Gaussian density satisfies `φ'(z) = -z φ(z)`. -/
lemma deriv_gaussianPDFReal_standard (z : ℝ) :
    deriv (ProbabilityTheory.gaussianPDFReal 0 1) z = -z * ProbabilityTheory.gaussianPDFReal 0 1 z := by
  -- Write `φ(y) = (√(2π))⁻¹ exp(-(y²/2))` and differentiate by the chain rule.

  have h_eq : (fun y => (√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2))) =
              ProbabilityTheory.gaussianPDFReal 0 1 := by
    ext y
    rw [ProbabilityTheory.gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    congr 1
    rw [neg_div]

  have h_deriv : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      (-z * Real.exp (-(z ^ 2 / 2))) z := by
    have h1 : HasDerivAt (fun y => -(y ^ 2) / 2) (-z) z := by
      have hpow : HasDerivAt (fun y => y ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      simpa [neg_div] using hpow.neg.div_const 2
    simpa [neg_div, mul_comm, mul_left_comm, mul_assoc] using h1.exp

  have h_const_deriv : HasDerivAt (fun y => (√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)))
      ((√(2 * π))⁻¹ * (-z * Real.exp (-(z ^ 2 / 2)))) z := by
    simpa [mul_assoc] using HasDerivAt.const_mul ((√(2 * π))⁻¹) h_deriv

  rw [← h_eq, HasDerivAt.deriv h_const_deriv]
  ring
end Gaussian
