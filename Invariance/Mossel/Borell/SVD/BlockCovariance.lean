import Invariance.Mossel.Borell.SVD.GaussianJoint
import ForMathlib.Probability.CovarianceBilinDualProd

/-!
# Block-covariance form of the SVD Borell extension

This file specializes extensionality of Gaussian measures on a product space (by their
covariance-dual bilinear form) to the singular value decomposition (SVD) argument in the proof of
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*. Instead of assuming
equality of the full covariance-dual bilinear form, the theorems take the four left/right
covariance block equalities as hypotheses (`GaussianBlockCovariance`).
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace EuclideanSVDData
open ForMathlib

/-- Continuous linear functionals on the coordinate space `Fin n → ℝ`. -/
abbrev CoordinateDual (n : ℕ) := StrongDual ℝ (Fin n → ℝ)

/-- Measures on pairs `(x, y)` of points of `Fin n → ℝ`, the joint laws of `(X, Y)`. -/
abbrev CoordinateJointMeasure (n : ℕ) := Measure ((Fin n → ℝ) × (Fin n → ℝ))

/--
Block covariance data identifying a Gaussian joint law with the SVD-generated law `D.joint` in
the proof of Mossel's Corollary 5.2.

The fields are the mean equality and the four product covariance blocks:
left-left, left-right, right-left, and right-right.
-/
structure GaussianBlockCovariance
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C) (joint : CoordinateJointMeasure n) : Prop where
  mean_eq : joint[id] = D.joint[id]
  left_left : ∀ L M : CoordinateDual n,
    ProbabilityTheory.covarianceBilinDual joint (leftProductDual (F := Fin n → ℝ) L)
        (leftProductDual (F := Fin n → ℝ) M) =
      ProbabilityTheory.covarianceBilinDual D.joint (leftProductDual (F := Fin n → ℝ) L)
        (leftProductDual (F := Fin n → ℝ) M)
  left_right : ∀ L M : CoordinateDual n,
    ProbabilityTheory.covarianceBilinDual joint (leftProductDual (F := Fin n → ℝ) L)
        (rightProductDual (E := Fin n → ℝ) M) =
      ProbabilityTheory.covarianceBilinDual D.joint (leftProductDual (F := Fin n → ℝ) L)
        (rightProductDual (E := Fin n → ℝ) M)
  right_left : ∀ L M : CoordinateDual n,
    ProbabilityTheory.covarianceBilinDual joint (rightProductDual (E := Fin n → ℝ) L)
        (leftProductDual (F := Fin n → ℝ) M) =
      ProbabilityTheory.covarianceBilinDual D.joint (rightProductDual (E := Fin n → ℝ) L)
        (leftProductDual (F := Fin n → ℝ) M)
  right_right : ∀ L M : CoordinateDual n,
    ProbabilityTheory.covarianceBilinDual joint (rightProductDual (E := Fin n → ℝ) L)
        (rightProductDual (E := Fin n → ℝ) M) =
      ProbabilityTheory.covarianceBilinDual D.joint (rightProductDual (E := Fin n → ℝ) L)
        (rightProductDual (E := Fin n → ℝ) M)

namespace GaussianBlockCovariance

/-- Block covariance data gives equality of the full covariance-dual form. -/
theorem covarianceBilinDual_eq
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSVDData n ρ C} {joint : CoordinateJointMeasure n}
    (H : GaussianBlockCovariance D joint) :
    ProbabilityTheory.covarianceBilinDual joint =
      ProbabilityTheory.covarianceBilinDual D.joint :=
  covarianceBilinDual_prod_ext
    (E := Fin n → ℝ) (F := Fin n → ℝ)
    (μ := joint) (ν := D.joint)
    H.left_left H.left_right H.right_left H.right_right

end GaussianBlockCovariance

/--
Strict-correlation block-covariance form of Mossel's Corollary 5.2.

The four covariance hypotheses are the product-space block conditions:
left-left, left-right, right-left, and right-right.  They imply equality of
the full covariance-dual form and hence identify the Gaussian joint law with
the SVD-generated law.
-/
theorem mossel_cor_bor_extended_from_block_covariance
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : CoordinateJointMeasure n)
    [ProbabilityTheory.IsGaussian joint]
    (H : GaussianBlockCovariance D joint)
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
  exact D.mossel_cor_bor_extended_from_mean_covarianceDual
    (n := n) ρ hρ joint H.mean_eq H.covarianceBilinDual_eq
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean

/--
Closed-interval block-covariance form of Mossel's Corollary 5.2.
-/
theorem mossel_cor_bor_extended_closed_from_block_covariance
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : CoordinateJointMeasure n)
    [ProbabilityTheory.IsGaussian joint]
    (H : GaussianBlockCovariance D joint)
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
  exact D.mossel_cor_bor_extended_closed_from_mean_covarianceDual
    (n := n) ρ hρ joint H.mean_eq H.covarianceBilinDual_eq
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean

end EuclideanSVDData

end

end Invariance.Mossel
