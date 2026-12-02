import Invariance.Mossel.Borell.Gaussianity

/-!
# Gaussian joint-law form of the SVD Borell extension

This file proves the probability-identification step in the proof of Corollary 5.2 of Mossel,
*Gaussian bounds for noise correlation of functions*. Given finite-dimensional singular value
decomposition (SVD) data for the cross-covariance operator, any Gaussian joint law with the same
mean and covariance-dual form as the SVD-generated law is that SVD law, and therefore satisfies
the extended Borell threshold bounds.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace EuclideanSVDData

/--
Strict-correlation Gaussian joint-law form of Mossel's Corollary 5.2: if a Gaussian law `joint`
has the same mean and covariance-dual bilinear form as the SVD-generated law `D.joint`, then
`stabThrMin₂ ρ μ ν ≤ E_joint[f(X) g(Y)] ≤ stabThrMax₂ ρ μ ν` for `0 < ρ < 1`.

Compared with `mossel_cor_bor_extended_from_linearOrthogonalDiagonalJointLaw`, the hypothesis
that `joint` is an orthogonal image of a diagonal law is replaced by these Gaussian law data.
-/
theorem mossel_cor_bor_extended_from_mean_covarianceDual
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    [ProbabilityTheory.IsGaussian joint]
    (hmean : joint[id] = D.joint[id])
    (hcov : ProbabilityTheory.covarianceBilinDual joint =
      ProbabilityTheory.covarianceBilinDual D.joint)
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint)
        ≤ stabThrMax₂ ρ μ ν := by
  have hjoint : joint = D.joint :=
    D.joint_eq_of_mean_covarianceDual joint hmean hcov
  rw [hjoint]
  exact mossel_cor_bor_extended_from_linearOrthogonalDiagonalJointLaw
    (n := n) ρ hρ D.joint f g μ ν hf_meas hg_meas
    hf_range hg_range hf_mean hg_mean D.toLinearJointLaw

/--
Closed-interval Gaussian joint-law form of Mossel's Corollary 5.2: the version of
`EuclideanSVDData.mossel_cor_bor_extended_from_mean_covarianceDual` for `0 ≤ ρ ≤ 1`.
-/
theorem mossel_cor_bor_extended_closed_from_mean_covarianceDual
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    [ProbabilityTheory.IsGaussian joint]
    (hmean : joint[id] = D.joint[id])
    (hcov : ProbabilityTheory.covarianceBilinDual joint =
      ProbabilityTheory.covarianceBilinDual D.joint)
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂joint)
        ≤ stabThrMax₂ ρ μ ν := by
  have hjoint : joint = D.joint :=
    D.joint_eq_of_mean_covarianceDual joint hmean hcov
  rw [hjoint]
  exact mossel_cor_bor_extended_closed_from_linearOrthogonalDiagonalJointLaw
    (n := n) ρ hρ D.joint f g μ ν hf_meas hg_meas
    hf_range hg_range hf_mean hg_mean D.toLinearJointLaw

end EuclideanSVDData

end

end Invariance.Mossel
