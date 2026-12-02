import Mathlib.Algebra.Lie.OfAssociative
import Gaussian.Integrability.PolynomialGrowth

/-!
# One-dimensional Gaussian integration by parts

Stein's lemma `gaussianIBP_1d`: `E[z · g(z)] = E[g'(z)]` for `z ~ N(0,1)` and `g`
differentiable with `|g| + |g'|` bounded by `C (1 + |z|²) exp(z²/4)`. The multivariate version
is `gaussianIBP` in `Gaussian.IBP.Basic`.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- Gaussian integration by parts (Stein's lemma): `E[z · g(z)] = E[g'(z)]` for `z ~ N(0,1)`, when
`g` is differentiable and `|g z| + |g' z| ≤ C (1 + |z|²) exp(z²/4)`.

For the standard Gaussian density `φ(z) = (2π)^{-1/2} exp(-z²/2)`, integration by parts gives
`∫ z · g(z) φ(z) dz = -∫ g(z) φ'(z) dz = ∫ g'(z) φ(z) dz`.
The growth hypothesis makes `g · φ` and its derivative integrable, so
`MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable` applies to `g · φ`, and `φ' = -z φ`.

The multivariate version `gaussianIBP`, `E[z_i · g(z)] = E[∂_i g(z)]` for `γⁿ`, is derived from this
one coordinate at a time. -/
lemma gaussianIBP_1d (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C : ℝ, ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z|^2) * Real.exp (z^2 / 4)) :
    ∫ z, z * g z ∂(ProbabilityTheory.gaussianReal 0 1) =
    ∫ z, deriv g z ∂(ProbabilityTheory.gaussianReal 0 1) := by
  -- Strategy: Apply FTC to F(z) := g(z)·φ(z), using φ'(z) = -z·φ(z)
  -- From ∫ F' = 0, derive ∫ g'·φ = ∫ z·g·φ

  -- Both sides as integrals against the density `φ`.
  let φ := ProbabilityTheory.gaussianPDFReal 0 1

  have h_lhs_density : ∫ z, z * g z ∂(ProbabilityTheory.gaussianReal 0 1) =
                       ∫ z, (z * g z) * ProbabilityTheory.gaussianPDFReal 0 1 z := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    funext z
    simp only [smul_eq_mul, mul_comm (ProbabilityTheory.gaussianPDFReal 0 1 z)]

  have h_rhs_density : ∫ z, deriv g z ∂(ProbabilityTheory.gaussianReal 0 1) =
                       ∫ z, deriv g z * ProbabilityTheory.gaussianPDFReal 0 1 z := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    funext z
    simp only [smul_eq_mul, mul_comm]

  rw [h_lhs_density, h_rhs_density]

  have h_phi_deriv : ∀ z, deriv φ z = -z * φ z := deriv_gaussianPDFReal_standard

  -- Product rule for `F(z) = g(z)·φ(z)`.
  have h_product_deriv : ∀ z, deriv (fun z => g z * φ z) z =
                               deriv g z * φ z + g z * deriv φ z := by
    intro z
    have hg_diff : DifferentiableAt ℝ g z := hg.differentiableAt
    have hφ_diff : DifferentiableAt ℝ φ z := differentiableAt_gaussianPDFReal_standard z
    have h_eq : (fun w => g w * φ w) = g * φ := rfl
    rw [h_eq, deriv_mul hg_diff hφ_diff]

  -- FTC: `∫ F' = 0`, since `F` and `F'` are integrable.
  have h_integral_deriv_zero : ∫ z, deriv (fun z => g z * φ z) z = 0 := by
    simp_rw [h_product_deriv]
    apply MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun z => g z * φ z)
      (f' := fun z => deriv g z * φ z + g z * deriv φ z)
    · -- `g φ` has derivative `g' φ + g φ'`
      intro z
      have hg_at := (hg.differentiableAt (x := z)).hasDerivAt
      have hφ_at : HasDerivAt φ (deriv φ z) z :=
        (differentiableAt_gaussianPDFReal_standard z).hasDerivAt
      exact hg_at.mul hφ_at
    · -- Integrable F' = g'·φ + g·φ'
      exact integrable_product_deriv_gaussianPDF g hg hg_growth
    · -- Integrable F where F z = g z * φ z
      exact integrable_g_mul_gaussianPDF_of_polynomial_growth' g hg hg_growth

  -- From `∫ (g'φ + gφ') = 0` and `φ' = -zφ`, `∫ z g φ = ∫ g' φ`.

  have h_eq_density : ∫ z, z * g z * φ z = ∫ z, deriv g z * φ z := by
    have h_zero : ∫ z, deriv g z * φ z - z * g z * φ z = 0 := by
      have h1 : ∫ z, deriv g z * φ z + g z * deriv φ z = 0 := by
        simp_rw [h_product_deriv] at h_integral_deriv_zero
        exact h_integral_deriv_zero
      convert h1 using 2
      funext z
      rw [h_phi_deriv z]; ring
    have hint1 := integrable_deriv_mul_gaussianPDF_of_polynomial_growth g hg_growth
    have hint2 := integrable_z_mul_g_mul_gaussianPDF_of_polynomial_growth' g hg hg_growth
    rw [integral_sub hint1 hint2, sub_eq_zero] at h_zero
    exact h_zero.symm

  exact h_eq_density
end Gaussian
