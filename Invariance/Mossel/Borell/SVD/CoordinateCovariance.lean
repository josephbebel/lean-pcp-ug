import Invariance.Mossel.Borell.SVD.BlockCovariance
import Invariance.Mossel.Borell.SVD.CoordinateDual

/-!
# Coordinate-linear covariance form of the SVD Borell extension

For the finite Gaussian vectors in Corollary 5.2 of Mossel, *Gaussian bounds for noise
correlation of functions*, it is enough to verify covariance block equality on Euclidean
coordinate linear forms. This file proves that such coordinate covariance data
(`GaussianCoordinateCovariance`) gives the block covariance data `GaussianBlockCovariance`, and
states the corresponding forms of the corollary.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace EuclideanSVDData
open ForMathlib

/--
Coordinate-linear covariance data identifying a Gaussian joint law with the SVD-generated law
`D.joint` in the proof of Mossel's Corollary 5.2.

The fields are stated only for Euclidean coefficient vectors, rather than all
continuous dual functionals. `Invariance.Mossel.Borell.SVD.CoordinateDual` proves this is
sufficient in finite dimension.
-/
structure GaussianCoordinateCovariance
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C) (joint : CoordinateJointMeasure n) : Prop where
  mean_eq : joint[id] = D.joint[id]
  left_left : ∀ u v : EuclideanSpace ℝ (Fin n),
    ProbabilityTheory.covarianceBilinDual joint (leftProductDual (F := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v)) =
      ProbabilityTheory.covarianceBilinDual D.joint (leftProductDual (F := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v))
  left_right : ∀ u v : EuclideanSpace ℝ (Fin n),
    ProbabilityTheory.covarianceBilinDual joint (leftProductDual (F := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
      ProbabilityTheory.covarianceBilinDual D.joint (leftProductDual (F := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v))
  right_left : ∀ u v : EuclideanSpace ℝ (Fin n),
    ProbabilityTheory.covarianceBilinDual joint (rightProductDual (E := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v)) =
      ProbabilityTheory.covarianceBilinDual D.joint (rightProductDual (E := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v))
  right_right : ∀ u v : EuclideanSpace ℝ (Fin n),
    ProbabilityTheory.covarianceBilinDual joint (rightProductDual (E := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
      ProbabilityTheory.covarianceBilinDual D.joint (rightProductDual (E := Fin n → ℝ)
        (euclideanLinearFormDual u))
        (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v))

namespace GaussianCoordinateCovariance

/-- Coordinate-linear covariance data gives the full block covariance data. -/
theorem toBlockCovariance
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSVDData n ρ C} {joint : CoordinateJointMeasure n}
    (H : GaussianCoordinateCovariance D joint) :
    GaussianBlockCovariance D joint where
  mean_eq := H.mean_eq
  left_left := by
    intro L M
    simpa [euclideanLinearFormDual_coordinateDualVector] using
      H.left_left (coordinateDualVector L) (coordinateDualVector M)
  left_right := by
    intro L M
    simpa [euclideanLinearFormDual_coordinateDualVector] using
      H.left_right (coordinateDualVector L) (coordinateDualVector M)
  right_left := by
    intro L M
    simpa [euclideanLinearFormDual_coordinateDualVector] using
      H.right_left (coordinateDualVector L) (coordinateDualVector M)
  right_right := by
    intro L M
    simpa [euclideanLinearFormDual_coordinateDualVector] using
      H.right_right (coordinateDualVector L) (coordinateDualVector M)

end GaussianCoordinateCovariance

/--
Strict-correlation coordinate-linear covariance form of Mossel's Corollary 5.2.
-/
theorem mossel_cor_bor_extended_from_coordinate_covariance
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : CoordinateJointMeasure n)
    [ProbabilityTheory.IsGaussian joint]
    (H : GaussianCoordinateCovariance D joint)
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
  exact D.mossel_cor_bor_extended_from_block_covariance
    (n := n) ρ hρ joint H.toBlockCovariance
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean

/--
Closed-interval coordinate-linear covariance form of Mossel's Corollary 5.2.
-/
theorem mossel_cor_bor_extended_closed_from_coordinate_covariance
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : CoordinateJointMeasure n)
    [ProbabilityTheory.IsGaussian joint]
    (H : GaussianCoordinateCovariance D joint)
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
  exact D.mossel_cor_bor_extended_closed_from_block_covariance
    (n := n) ρ hρ joint H.toBlockCovariance
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean

end EuclideanSVDData

end

end Invariance.Mossel
