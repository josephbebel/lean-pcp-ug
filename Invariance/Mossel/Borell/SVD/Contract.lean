import Invariance.Mossel.Borell.Orthogonal.SelfAdjointSpectral

/-!
# SVD data for Mossel's extended Borell corollary

This file defines the finite-dimensional singular value decomposition (SVD) data
`EuclideanSVDData` used for the non-self-adjoint version of Corollary 5.2 of Mossel, *Gaussian
bounds for noise correlation of functions*: two orthogonal coordinate changes in which a Euclidean
linear map acts diagonally with entries `ρ * s i`, `s i² ≤ 1`.

The self-adjoint instance is proved here from the spectral theorem.
`Invariance.Mossel.Borell.SVD.NonSelfAdjoint` constructs the data for a general Euclidean
operator under the norm bound, including the case `ρ = 0`.
-/

namespace Invariance.Mossel

open MeasureTheory

noncomputable section

variable {n : ℕ}

/--
Finite-dimensional SVD data for a Euclidean cross-covariance operator `C`, as used in the proof of
Mossel's Corollary 5.2: coefficients `s` with `s i² ≤ 1` and linear isometries `leftIso`,
`rightIso` such that `leftIso⁻¹ (C (rightIso x)) i = ρ * s i * x i`.
-/
structure EuclideanSVDData
    (n : ℕ) (ρ : ℝ)
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) where
  s : Fin n → ℝ
  coeff_sq_le : ∀ i, s i ^ 2 ≤ 1
  leftIso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
  rightIso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)
  diagonalizes :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin n,
      leftIso.symm (C (rightIso x)) i = (ρ * s i) * x i

namespace EuclideanSVDData

/-- The orthogonal-diagonal Gaussian joint law associated to SVD data. -/
def joint
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  linearOrthogonalDiagonalGaussianJoint n ρ D.s D.leftIso D.rightIso

/--
SVD data gives a `BorellLinearOrthogonalDiagonalJointLaw` for its joint law, the input of the
linear-orthogonal Borell transfer theorem.
-/
def toLinearJointLaw
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C) :
    BorellLinearOrthogonalDiagonalJointLaw n ρ D.joint where
  s := D.s
  coeff_sq_le := D.coeff_sq_le
  leftIso := D.leftIso
  rightIso := D.rightIso
  law_eq := rfl

end EuclideanSVDData

/--
The self-adjoint spectral theorem gives SVD data for a self-adjoint operator,
provided its eigenvalues have absolute value at most `ρ`.
-/
def selfAdjointEuclideanSVDData
    (ρ : ℝ) (hρ : 0 < ρ)
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : C.IsSymmetric)
    (hbound :
      ∀ i : Fin n,
        hC.eigenvalues (finrank_euclideanSpace_real_fin n) i ^ 2 ≤ ρ ^ 2) :
    EuclideanSVDData n ρ C where
  s := fun i => hC.eigenvalues (finrank_euclideanSpace_real_fin n) i / ρ
  coeff_sq_le := fun i => sq_div_le_one_of_sq_le_sq hρ (hbound i)
  leftIso := selfAdjointEigenIso (n := n) C hC
  rightIso := selfAdjointEigenIso (n := n) C hC
  diagonalizes := by
    intro x i
    have hdiag :=
      selfAdjointEigenIso_symm_apply_self_apply (n := n) C hC x i
    calc
      (selfAdjointEigenIso (n := n) C hC).symm
          (C ((selfAdjointEigenIso (n := n) C hC) x)) i
          = hC.eigenvalues (finrank_euclideanSpace_real_fin n) i * x i := hdiag
      _ = (ρ * (hC.eigenvalues (finrank_euclideanSpace_real_fin n) i / ρ)) * x i := by
          field_simp [ne_of_gt hρ]

/--
Self-adjoint spectral special case of Mossel's Corollary 5.2, obtained through `EuclideanSVDData`.
-/
theorem mossel_cor_bor_extended_selfAdjointSVDData
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hC : C.IsSymmetric)
    (hbound :
      ∀ i : Fin n,
        hC.eigenvalues (finrank_euclideanSpace_real_fin n) i ^ 2 ≤ ρ ^ 2)
    (f g : (Fin n → ℝ) → ℝ) (μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    let D := selfAdjointEuclideanSVDData (n := n) ρ hρ.1 C hC hbound
    stabThrMin₂ ρ μ ν ≤
        ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
          f xy.1 * g xy.2 ∂D.joint ∧
      (∫ xy : (Fin n → ℝ) × (Fin n → ℝ), f xy.1 * g xy.2 ∂D.joint)
        ≤ stabThrMax₂ ρ μ ν := by
  dsimp
  exact mossel_cor_bor_extended_from_linearOrthogonalDiagonalJointLaw
    (n := n) ρ hρ
    (EuclideanSVDData.joint
      (selfAdjointEuclideanSVDData (n := n) ρ hρ.1 C hC hbound))
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean
    (EuclideanSVDData.toLinearJointLaw
      (selfAdjointEuclideanSVDData (n := n) ρ hρ.1 C hC hbound))

end

end Invariance.Mossel
