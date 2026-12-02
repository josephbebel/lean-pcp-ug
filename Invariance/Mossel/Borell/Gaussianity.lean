import Invariance.Mossel.Borell.SVD.JointCovariance
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Gaussian.OU.ProductGaussian

/-!
# Gaussianity of the diagonal and SVD joint laws

This file proves that the joint laws in the proof of Corollary 5.2 of Mossel, *Gaussian bounds
for noise correlation of functions*, are Gaussian measures. The diagonal bivariate product law is
a continuous linear image of two independent standard Gaussian vectors, and the law obtained after
the orthogonal coordinate changes of the singular value decomposition (SVD) is a further
continuous linear image. A Gaussian joint law with the same mean and covariance as the SVD law is
therefore equal to it (`EuclideanSVDData.joint_eq_of_mean_covarianceDual`).
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The coordinatewise Gaussian-pair coupling as a linear map. -/
def diagonalGaussianPairCouplingLinearMap (θ : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ × ℝ) where
  toFun := diagonalGaussianPairCoupling (n := n) θ
  map_add' x y := by
    ext i <;> simp [diagonalGaussianPairCoupling]
    ring
  map_smul' c x := by
    ext i <;> simp [diagonalGaussianPairCoupling]
    ring

/-- The coordinatewise Gaussian-pair coupling as a continuous linear map. -/
def diagonalGaussianPairCouplingCLM (θ : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ × ℝ) where
  toLinearMap := diagonalGaussianPairCouplingLinearMap (n := n) θ
  cont := (diagonalGaussianPairCouplingLinearMap (n := n) θ).continuous_of_finiteDimensional

/--
The diagonal bivariate Gaussian product law is Gaussian.  This is the
Gaussianity input for the diagonal part of Mossel's Corollary 5.2.
-/
lemma isGaussian_diagonalBivariateGaussianPi (θ : Fin n → ℝ) :
    ProbabilityTheory.IsGaussian (diagonalBivariateGaussianPi n θ) := by
  have : ProbabilityTheory.IsGaussian ((gaussianPi n).prod (gaussianPi n)) := by
    unfold gaussianPi
    infer_instance
  rw [← gaussianPi_prod_map_diagonalGaussianPairCoupling (n := n) θ]
  change ProbabilityTheory.IsGaussian
    (((gaussianPi n).prod (gaussianPi n)).map (diagonalGaussianPairCouplingCLM (n := n) θ))
  infer_instance

/--
The linear map `(x, y) ↦ (L x, R y)` applying the orthogonal coordinate changes `L = leftIso` and
`R = rightIso` of an SVD to the two halves of a diagonal Gaussian pair.
-/
def linearOrthogonalDiagonalPairLinearMap
    (leftIso rightIso :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Fin n → ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toFun xy :=
    (WithLp.ofLp (leftIso (WithLp.toLp 2 (fun i => (xy i).1))),
      WithLp.ofLp (rightIso (WithLp.toLp 2 (fun i => (xy i).2))))
  map_add' x y := by
    ext i
    · have h : WithLp.toLp 2 (fun i => ((x + y) i).1) =
          WithLp.toLp 2 (fun i => (x i).1) + WithLp.toLp 2 (fun i => (y i).1) := by
        ext j
        rfl
      rw [h, map_add]
      rfl
    · have h : WithLp.toLp 2 (fun i => ((x + y) i).2) =
          WithLp.toLp 2 (fun i => (x i).2) + WithLp.toLp 2 (fun i => (y i).2) := by
        ext j
        rfl
      rw [h, map_add]
      rfl
  map_smul' c x := by
    ext i
    · have h : WithLp.toLp 2 (fun i => ((c • x) i).1) =
          c • WithLp.toLp 2 (fun i => (x i).1) := by
        ext j
        rfl
      rw [h, map_smul]
      rfl
    · have h : WithLp.toLp 2 (fun i => ((c • x) i).2) =
          c • WithLp.toLp 2 (fun i => (x i).2) := by
        ext j
        rfl
      rw [h, map_smul]
      rfl

/-- The linear orthogonal post-SVD pair map as a continuous linear map. -/
def linearOrthogonalDiagonalPairCLM
    (leftIso rightIso :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Fin n → ℝ × ℝ) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toLinearMap := linearOrthogonalDiagonalPairLinearMap (n := n) leftIso rightIso
  cont := (linearOrthogonalDiagonalPairLinearMap (n := n) leftIso rightIso).continuous_of_finiteDimensional

/--
The continuous-linear post-SVD map agrees with the measurable-equivalence map
`orthogonalDiagonalPairMap` built from `gaussianPiOrthogonalMeasurableEquiv`.
-/
lemma linearOrthogonalDiagonalPairCLM_apply
    (leftIso rightIso :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (xy : Fin n → ℝ × ℝ) :
    linearOrthogonalDiagonalPairCLM (n := n) leftIso rightIso xy =
      orthogonalDiagonalPairMap (n := n)
        (gaussianPiOrthogonalMeasurableEquiv leftIso)
        (gaussianPiOrthogonalMeasurableEquiv rightIso) xy := by
  ext i <;> simp [linearOrthogonalDiagonalPairCLM, linearOrthogonalDiagonalPairLinearMap,
    orthogonalDiagonalPairMap, gaussianPiOrthogonalMeasurableEquiv]

/--
The post-SVD orthogonal-diagonal Gaussian joint law is Gaussian.  This is a
law-level ingredient for Mossel's Corollary 5.2.
-/
lemma isGaussian_linearOrthogonalDiagonalGaussianJoint
    (ρ : ℝ) (s : Fin n → ℝ)
    (leftIso rightIso :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.IsGaussian
      (linearOrthogonalDiagonalGaussianJoint n ρ s leftIso rightIso) := by
  have : ProbabilityTheory.IsGaussian
      (diagonalBivariateGaussianPi n (fun i => ρ * s i)) :=
    isGaussian_diagonalBivariateGaussianPi (n := n) (fun i => ρ * s i)
  unfold linearOrthogonalDiagonalGaussianJoint orthogonalDiagonalGaussianJoint
  change ProbabilityTheory.IsGaussian
    ((diagonalBivariateGaussianPi n (fun i => ρ * s i)).map
      (linearOrthogonalDiagonalPairCLM (n := n) leftIso rightIso))
  infer_instance

namespace EuclideanSVDData

/-- The joint law generated by SVD data is Gaussian. -/
lemma isGaussian_joint
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C) :
    ProbabilityTheory.IsGaussian D.joint := by
  simpa [EuclideanSVDData.joint] using
    isGaussian_linearOrthogonalDiagonalGaussianJoint
      (n := n) ρ D.s D.leftIso D.rightIso

/--
Gaussian law identification for the SVD joint law in the proof of Mossel's Corollary 5.2: a
Gaussian joint measure with the same mean and covariance bilinear form as the SVD law is the SVD
law.
-/
theorem joint_eq_of_mean_covarianceDual
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (joint : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    [ProbabilityTheory.IsGaussian joint]
    (hmean : joint[id] = D.joint[id])
    (hcov : ProbabilityTheory.covarianceBilinDual joint =
      ProbabilityTheory.covarianceBilinDual D.joint) :
    joint = D.joint := by
  have : ProbabilityTheory.IsGaussian D.joint := D.isGaussian_joint
  exact ProbabilityTheory.IsGaussian.ext_covarianceBilinDual hmean hcov

end EuclideanSVDData

end

end Invariance.Mossel
