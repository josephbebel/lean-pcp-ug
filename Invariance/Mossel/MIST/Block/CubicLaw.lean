import Invariance.Mossel.MIST.Block.Law
import Invariance.Mossel.MIST.Block.Budget

/-!
# Gaussian-block cubic target law

This file proves the cubic-moment version of the Gaussian block law used in the
coefficient-block replacement proof of the Majority is Stablest theorem (Theorem 6.3 of Mossel,
*Gaussian bounds for noise correlation of functions*). For each output coordinate, averaging the
active-block linear form over an outside Gaussian tail and an independent Gaussian active block
is the same as averaging the full coordinate-active increment under the original product
Gaussian coefficient law.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/--
Single-output cubic target law for one Gaussian coefficient block.

The left side is the target-side cubic term appearing in `gaussianBlockGaussianActiveCubicFiber`.
The right side is the Gaussian moment of the coordinate-active increment. The proof uses the
block-replacement law and the active-block fiber identity.
-/
theorem gaussianMean_gaussianBlockGaussianActiveCubicFiber_coord_eq
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) (j : Fin k)
    (hF_int :
      Integrable
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          |Q.gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun tail : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              |basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a)
                ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
                active| ^ (3 : ℕ)))
      =
    gaussianMean (gaussianCoeffTargetDim n m)
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        |Q.gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ)) := by
  let D := gaussianCoeffTargetDim n m
  let F : (Fin D → ℝ) → ℝ :=
    fun z => |Q.gaussianCoordinateActiveIncrement i j z| ^ (3 : ℕ)
  have hpoint :
      gaussianMean D
          (fun tail : Fin D → ℝ =>
            gaussianMean D
              (fun active : Fin D → ℝ =>
                |basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
                  active| ^ (3 : ℕ)))
        =
      gaussianMean D
          (fun tail : Fin D → ℝ =>
            gaussianMean D
              (fun active : Fin D → ℝ =>
                F (GaussianCoordinateReplacement.gaussianCoordBlockReplace
                  i tail active))) := by
    refine Gaussian.gaussianMean_eq_of_pointwise ?_
    intro tail
    refine Gaussian.gaussianMean_eq_of_pointwise ?_
    intro active
    dsimp [F]
    rw [Q.gaussianCoordinateActiveIncrement_blockReplace_eq_basisLinearEval]
  rw [hpoint]
  simpa [D, F] using
    (Invariance.Mossel.GaussianCoordinateReplacement.gaussianMean_gaussianMean_gaussianCoordBlockReplace_eq
      (n := n) (m := m) i F (by simpa [D, F] using hF_int))

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
