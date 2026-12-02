import Invariance.Mossel.MIST.Block.Endpoint
import Invariance.Mossel.MIST.Target.ScalarVector

/-!
# Scalar Gaussian-block zeta steps

The ordered-hybrid proof of the Majority is Stablest theorem (Theorem 6.3 of Mossel, *Gaussian
bounds for noise correlation of functions*) reduces the two-coordinate `ζ_λ` target to scalar
left and right marginals, while the Gaussian block replacement estimates are vector-valued. This
file proves the scalar one-block consequence, in the form required by the hybrid certificate
`ScalarSmoothZetaHybridCertificate`.

The theorems take as a hypothesis the finite-active cubic estimate for the mixed finite/Gaussian
source block. Given that estimate, the one-block scalar replacement has exactly the influence
budget used by `ScalarSmoothZetaHybridCertificate`.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {n m : ℕ}

/--
Scalar one-block comparison of the finite-active source with the full Gaussian smooth-`ζ_λ`
target.

This is the vector Gaussian-block theorem specialized to
`VectorMultilinearCoefficientModel.oneCoord`. It keeps the finite-active cubic source budget
explicit; bounding that budget is the hypercontractive mixed finite/Gaussian estimate.
-/
theorem abs_oneCoord_gaussianBlockFiniteActiveZetaSource_sub_gaussianSmoothZetaMean_le_finiteActiveCubic
    (Q : MultilinearCoefficientModel n m)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (hsource_int :
      Integrable
        ((VectorMultilinearCoefficientModel.oneCoord Q).gaussianBlockFiniteActiveZetaSourceFiber
          prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hbudget_int :
      Integrable
        ((VectorMultilinearCoefficientModel.oneCoord Q).gaussianBlockZetaDiagonalBudgetFiber
          prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hfinite_cubic_int :
      Integrable
        ((VectorMultilinearCoefficientModel.oneCoord Q).gaussianBlockFiniteActiveCubicFiber
          prob E i)
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |(VectorMultilinearCoefficientModel.oneCoord Q).gaussianBlockFiniteActiveZetaSource
        prob E i lam -
      Q.gaussianSmoothZetaMean lam|
      ≤
    (40 / lam) / 6 *
      (3 *
        (VectorMultilinearCoefficientModel.oneCoord Q).gaussianBlockFiniteActiveCubic
          prob E i) := by
  let V := VectorMultilinearCoefficientModel.oneCoord Q
  have hbase :
      |V.gaussianBlockFiniteActiveZetaSource prob E i lam -
        V.gaussianSmoothZetaMean lam|
        ≤
      (40 / lam) / 6 *
        (3 * V.gaussianBlockFiniteActiveCubic prob E i) := by
    simpa [V, VectorMultilinearCoefficientModel.gaussianSmoothZetaMean] using
      V.abs_gaussianBlockFiniteActiveZetaSource_sub_gaussianTargetZeta_le_finiteActiveCubic
        prob E i hlam hsource_int hbudget_int hfinite_cubic_int
  have htarget :
      V.gaussianSmoothZetaMean lam = Q.gaussianSmoothZetaMean lam := by
    simpa [V] using
      VectorMultilinearCoefficientModel.oneCoord_gaussianSmoothZetaMean_eq Q lam
  rw [htarget] at hbase
  simpa [V] using hbase

/--
Low-degree scalar one-block replacement with the influence budget of the hybrid certificate.

For the low-degree model `Q^{≤ d}`, a finite-active cubic estimate at coordinate `i` gives the
scalar step budget appearing in the ordered hybrid certificate.
-/
theorem abs_oneCoord_lowDegree_gaussianBlockFiniteActiveZetaSource_sub_gaussianSmoothZetaMean_le_stepBudget
    (Q : MultilinearCoefficientModel n m)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) {α lam : ℝ} (d : ℕ) (hlam : 0 < lam)
    (hsource_int :
      Integrable
        ((VectorMultilinearCoefficientModel.oneCoord (Q.lowDegreePart d)).gaussianBlockFiniteActiveZetaSourceFiber
          prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hbudget_int :
      Integrable
        ((VectorMultilinearCoefficientModel.oneCoord (Q.lowDegreePart d)).gaussianBlockZetaDiagonalBudgetFiber
          prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hfinite_cubic_int :
      Integrable
        ((VectorMultilinearCoefficientModel.oneCoord (Q.lowDegreePart d)).gaussianBlockFiniteActiveCubicFiber
          prob E i)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hcubic :
      (VectorMultilinearCoefficientModel.oneCoord (Q.lowDegreePart d)).gaussianBlockFiniteActiveCubic
          prob E i
        ≤
      propBddCjAlphaFactor α d *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))) :
    |(VectorMultilinearCoefficientModel.oneCoord (Q.lowDegreePart d)).gaussianBlockFiniteActiveZetaSource
        prob E i lam -
      (Q.lowDegreePart d).gaussianSmoothZetaMean lam|
      ≤
    Q.gaussianScalarZetaStepInfluenceBudget α lam d i := by
  let R := Q.lowDegreePart d
  let V := VectorMultilinearCoefficientModel.oneCoord R
  let C : ℝ := V.gaussianBlockFiniteActiveCubic prob E i
  let I : ℝ := Q.lowDegreeInfluence d i
  let factor : ℝ := (40 / lam) / 6
  have hbase :
      |V.gaussianBlockFiniteActiveZetaSource prob E i lam -
        R.gaussianSmoothZetaMean lam|
        ≤ factor * (3 * C) := by
    simpa [R, V, C, factor] using
      R.abs_oneCoord_gaussianBlockFiniteActiveZetaSource_sub_gaussianSmoothZetaMean_le_finiteActiveCubic
        prob E i hlam hsource_int hbudget_int hfinite_cubic_int
  have hfactor_nonneg : 0 ≤ factor := by
    dsimp [factor]
    positivity
  have hcubic' : C ≤ propBddCjAlphaFactor α d * (I * Real.sqrt I) := by
    simpa [R, V, C, I] using hcubic
  have hbudget :
      factor * (3 * C)
        ≤
      factor * (3 * (propBddCjAlphaFactor α d * (I * Real.sqrt I))) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcubic' (by norm_num)) hfactor_nonneg
  exact hbase.trans (by
    simpa [gaussianScalarZetaStepInfluenceBudget, factor, I, mul_assoc] using hbudget)

end MultilinearCoefficientModel

end

end Invariance.Mossel
