import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Rectangular linear images of multivariate Gaussians

The continuous linear map `toEuclideanCLMRect A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ`
of a rectangular matrix `A`, its adjoint, and the fact that it maps the multivariate Gaussian
with mean `μ` and covariance `S` to the one with mean `A μ` and covariance `A S Aᵀ`.
-/

open scoped RealInnerProductSpace

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The continuous linear map between Euclidean spaces represented by a possibly rectangular
matrix.  Mathlib's `toEuclideanCLM` is an endomorphism API; this variant permits different
source and target index types. -/
noncomputable def toEuclideanCLMRect (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

lemma toEuclideanCLMRect_adjoint (A : Matrix κ ι ℝ) [DecidableEq κ] :
    (toEuclideanCLMRect A).adjoint = toEuclideanCLMRect A.transpose := by
  apply ContinuousLinearMap.ext
  intro x
  change (Matrix.toEuclideanLin A).adjoint x = Matrix.toEuclideanLin A.transpose x
  simpa using congrArg (fun L : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι => L x)
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

end Matrix

namespace ProbabilityTheory

open Matrix _root_.MeasureTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The image of the multivariate Gaussian with mean `μ` and positive semidefinite covariance `S`
under a rectangular matrix `A` is the multivariate Gaussian with mean `A μ` and covariance
`A S Aᵀ`. -/
theorem multivariateGaussian_map_toEuclideanCLMRect
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (Matrix.toEuclideanCLMRect A) =
      multivariateGaussian (Matrix.toEuclideanCLMRect A μ) (A * S * A.transpose) := by
  have hAS : (A * S * A.transpose).PosSemidef := by
    simpa using hS.mul_mul_conjTranspose_same A
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext
    intro u v
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_map IsGaussian.memLp_two_id,
      Matrix.toEuclideanCLMRect_adjoint,
      covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hAS]
    change (A.transpose *ᵥ u.ofLp) ⬝ᵥ S *ᵥ (A.transpose *ᵥ v.ofLp) =
      u.ofLp ⬝ᵥ (A * S * A.transpose) *ᵥ v.ofLp
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
      Matrix.vecMul_vecMul, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]

end ProbabilityTheory
