import Invariance.Mossel.Borell.SVD.CrossCovariance
import Invariance.Mossel.Borell.SVD.NonSelfAdjoint

/-!
# Operator-norm form of the SVD Borell extension

This file proves the square finite-dimensional operator-norm form of Corollary 5.2 of Mossel,
*Gaussian bounds for noise correlation of functions* (Borell's isoperimetric inequality for
Gaussian vectors with a general cross-covariance). The general statement
`EuclideanSVDData.mossel_cor_bor_extended_from_centered_coordinate_covariance_values` takes
an `EuclideanSVDData` bundle; here that bundle is constructed from the hypothesis
`‖C x‖ ≤ ρ ‖x‖` alone.
-/

namespace Invariance.Mossel
open ForMathlib

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, operator-norm
form for `0 < ρ < 1`.

The Gaussian joint law is assumed centered with identity marginal covariance blocks and
cross-covariance operator `C`; the hypothesis `‖C x‖ ≤ ρ ‖x‖` is the paper's operator-norm
bound. For `[0,1]`-valued `f, g` with Gaussian means `μ, ν`, the correlation `E[f(X) g(Y)]`
lies between `stabThrMin₂ ρ μ ν` and `stabThrMax₂ ρ μ ν`.
-/
theorem mossel_cor_bor_extended_from_centered_coordinate_covariance_values_of_norm_bound
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    {C : EuclideanFin n →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin n, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : EuclideanSVDData.CoordinateJointMeasure n)
    [ProbabilityTheory.IsGaussian joint]
    (hmean : joint[id] = 0)
    (hLL : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual u))
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u v)
    (hLR : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (hRL : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual u))
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ v (C u))
    (hRR : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u v)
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
  let D : EuclideanSVDData n ρ C :=
    euclideanSVDDataOfNormBound (n := n) ρ hρ.1.le C hC
  exact D.mossel_cor_bor_extended_from_centered_coordinate_covariance_values
    (n := n) ρ hρ joint hmean hLL hLR hRL hRR
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean

/--
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, operator-norm
form for `0 ≤ ρ ≤ 1`.

This includes the endpoint cases `ρ = 0` and `ρ = 1`.
-/
theorem mossel_cor_bor_extended_closed_from_centered_coordinate_covariance_values_of_norm_bound
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    {C : EuclideanFin n →ₗ[ℝ] EuclideanFin n}
    (hC : ∀ x : EuclideanFin n, ‖C x‖ ≤ ρ * ‖x‖)
    (joint : EuclideanSVDData.CoordinateJointMeasure n)
    [ProbabilityTheory.IsGaussian joint]
    (hmean : joint[id] = 0)
    (hLL : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual u))
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u v)
    (hLR : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (hRL : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual u))
          (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ v (C u))
    (hRR : ∀ u v : EuclideanFin n,
      ProbabilityTheory.covarianceBilinDual joint
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u v)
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
  let D : EuclideanSVDData n ρ C :=
    euclideanSVDDataOfNormBound (n := n) ρ hρ.1 C hC
  exact D.mossel_cor_bor_extended_closed_from_centered_coordinate_covariance_values
    (n := n) ρ hρ joint hmean hLL hLR hRL hRR
    f g μ ν hf_meas hg_meas hf_range hg_range hf_mean hg_mean

end

end Invariance.Mossel
