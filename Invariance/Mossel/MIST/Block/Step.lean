import Invariance.Mossel.MIST.Replacement.FiberBlock
import Invariance.Mossel.MIST.Replacement.Head
import Invariance.Mossel.MIST.Hybrid.MixedBase

/-!
# One Gaussian-block zeta step for MIST coefficient targets

This file instantiates the mixed-base finite-to-Gaussian zeta replacement with the Gaussian
coefficient model of the Majority is Stablest (MIST) proof. The inactive part is the coordinate
tail of the Gaussian coefficient target, and the active part is the tail-dependent one-block
linear form from `Invariance.Mossel.MIST.Replacement.FiberBlock`. Here `ζ_λ` is the smooth
approximation `truncSmoothApprox λ` of the truncation functional.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {n m k : ℕ}

/--
The finite-active source fiber at a frozen outside Gaussian tail: the `prob`-average of `ζ_λ`
applied to the inactive value plus the finite orthonormal active-block linear form at block `i`.
-/
def gaussianBlockFiniteActiveZetaSourceFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) (lam : ℝ)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  prob.avg
    (fun ω : Ω =>
      truncSmoothApprox lam
        (fun j : Fin k =>
          Q.gaussianCoordinateInactiveValue i j tail +
            basisLinearEval E.basis
              ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω))

/--
The Gaussian-active target fiber at a frozen outside Gaussian tail: the Gaussian average, over
an independent active vector, of `ζ_λ` of the Gaussian target evaluated at the vector that takes
block `i` from the active vector and all other blocks from the tail.
-/
def gaussianBlockGaussianActiveZetaTargetFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) (lam : ℝ)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      truncSmoothApprox lam
        (Q.gaussianTargetEval
          (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active)))

/--
The diagonal Taylor budget at a frozen outside Gaussian tail: `(40 / λ) / 6` times the sum of the
finite and the Gaussian third absolute moments of the active-block linear forms.
-/
def gaussianBlockZetaDiagonalBudgetFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) (lam : ℝ)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  (40 / lam) / 6 *
    ((∑ j : Fin k,
        prob.avg
          (fun ω : Ω =>
            |basisLinearEval E.basis
              ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω| ^
                (3 : ℕ))) +
      (∑ j : Fin k,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a)
              ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
              active| ^ (3 : ℕ))))

/--
The finite-active source `gaussianBlockFiniteActiveZetaSourceFiber`, averaged over the Gaussian
tail.
-/
def gaussianBlockFiniteActiveZetaSource
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) (lam : ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (Q.gaussianBlockFiniteActiveZetaSourceFiber prob E i lam)

/--
The Gaussian-active target `gaussianBlockGaussianActiveZetaTargetFiber`, averaged over the
Gaussian tail.
-/
def gaussianBlockGaussianActiveZetaTarget
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) (lam : ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (Q.gaussianBlockGaussianActiveZetaTargetFiber i lam)

/--
The diagonal Taylor budget `gaussianBlockZetaDiagonalBudgetFiber`, averaged over the Gaussian tail.
-/
def gaussianBlockZetaDiagonalBudget
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) (lam : ℝ) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam)

theorem gaussianBlockFiniteActiveZetaSource_eq_mean_expanded
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) (lam : ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun tail : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          prob.avg
            (fun ω : Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  Q.gaussianCoordinateInactiveValue i j tail +
                    basisLinearEval E.basis
                      ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω)))
      =
    Q.gaussianBlockFiniteActiveZetaSource prob E i lam := by
  rfl

theorem gaussianBlockZetaDiagonalBudget_eq_mean_expanded
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) (lam : ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun tail : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (40 / lam) / 6 *
            ((∑ j : Fin k,
                prob.avg
                  (fun ω : Ω =>
                    |basisLinearEval E.basis
                      ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω| ^
                        (3 : ℕ))) +
              (∑ j : Fin k,
                gaussianMean (gaussianCoeffTargetDim n m)
                  (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    |basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
                      active| ^ (3 : ℕ)))))
      =
    Q.gaussianBlockZetaDiagonalBudget prob E i lam := by
  rfl

theorem gaussianBlockGaussianActiveZetaTargetFiber_eq_mixedTarget
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) (lam : ℝ)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianBlockGaussianActiveZetaTargetFiber i lam tail =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam
            (fun j : Fin k =>
              Q.gaussianCoordinateInactiveValue i j tail +
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
                  active)) := by
  unfold gaussianBlockGaussianActiveZetaTargetFiber
  symm
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro active
  refine congrArg (truncSmoothApprox lam) ?_
  funext j
  exact
    (Q.gaussianTargetEval_coord_blockReplace_eq_inactive_add_basisLinearEval
      i j tail active).symm

theorem gaussianBlockGaussianActiveZetaTarget_eq_mean_mixedTarget
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) (lam : ℝ) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun tail : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  Q.gaussianCoordinateInactiveValue i j tail +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
                      active)))
      =
    Q.gaussianBlockGaussianActiveZetaTarget i lam := by
  unfold gaussianBlockGaussianActiveZetaTarget
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro tail
  simpa using (Q.gaussianBlockGaussianActiveZetaTargetFiber_eq_mixedTarget i lam tail).symm

/--
One-block finite-to-Gaussian `ζ` replacement for the Gaussian coefficient target, averaged over
an outside Gaussian tail: the source and target differ by at most the averaged diagonal Taylor
budget `gaussianBlockZetaDiagonalBudget`.

The hypotheses are the outer Gaussian integrability of the finite-active source fiber, the
block-replaced Gaussian target fiber, and the diagonal Taylor budget. The one-coordinate
target-side integrability needed for the Taylor estimate follows from the linear form of the
Gaussian block.
-/
theorem abs_gaussianBlockFiniteActiveZetaSource_sub_gaussianBlockGaussianActiveZetaTarget_le
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (hsource_int :
      Integrable
        (Q.gaussianBlockFiniteActiveZetaSourceFiber prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (htarget_int :
      Integrable
        (Q.gaussianBlockGaussianActiveZetaTargetFiber i lam)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hbudget_int :
      Integrable
        (Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |Q.gaussianBlockFiniteActiveZetaSource prob E i lam -
      Q.gaussianBlockGaussianActiveZetaTarget i lam|
      ≤
    Q.gaussianBlockZetaDiagonalBudget prob E i lam := by
  let D := gaussianCoeffTargetDim n m
  let base : (Fin D → ℝ) → Fin k → ℝ :=
    fun tail j => Q.gaussianCoordinateInactiveValue i j tail
  let coeff : Fin k → (Fin D → ℝ) → Fin (m + 1) → ℝ :=
    fun j tail => (Q.coord j).gaussianCoordinateActiveFiberCoeff i tail
  have hsource_mixed :
      Integrable
        (fun tail : Fin D → ℝ =>
          prob.avg
            (fun ω : Ω =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base tail j + basisLinearEval E.basis (coeff j tail) ω)))
        (gaussianPi D) := by
    refine hsource_int.congr ?_
    filter_upwards with tail
    simp [D, base, coeff, gaussianBlockFiniteActiveZetaSourceFiber]
  have htarget_mixed :
      Integrable
        (fun tail : Fin D → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (fun j : Fin k =>
                  base tail j +
                    basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j tail) active)))
        (gaussianPi D) := by
    refine htarget_int.congr ?_
    filter_upwards with tail
    simpa [D, base, coeff] using
      Q.gaussianBlockGaussianActiveZetaTargetFiber_eq_mixedTarget i lam tail
  have hbudget_mixed :
      Integrable
        (fun tail : Fin D → ℝ =>
          (40 / lam) / 6 *
            ((∑ j : Fin k,
                prob.avg
                  (fun ω : Ω =>
                    |basisLinearEval E.basis (coeff j tail) ω| ^ (3 : ℕ))) +
              (∑ j : Fin k,
                gaussianMean (gaussianCoeffTargetDim n m)
                  (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                    |basisLinearEval
                      (fun a x => gaussianCoordBasisValue x i a)
                      (coeff j tail) active| ^ (3 : ℕ)))))
        (gaussianPi D) := by
    refine hbudget_int.congr ?_
    filter_upwards with tail
    simp [D, coeff, gaussianBlockZetaDiagonalBudgetFiber]
  have htarget_smooth_int :
      ∀ tail : Fin D → ℝ,
        Integrable
          (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            truncSmoothApprox lam
              (fun j : Fin k =>
                base tail j +
                  basisLinearEval
                    (fun a x => gaussianCoordBasisValue x i a)
                    (coeff j tail) active))
          (gaussianPi (gaussianCoeffTargetDim n m)) := by
    intro tail
    exact
      GaussianCoordinateReplacement.integrable_truncSmoothApprox_const_add_basisLinearEval_gaussianCoordBasis
        i hlam (base tail) (fun j => coeff j tail)
  have htarget_low_int :
      ∀ tail : Fin D → ℝ,
        Integrable
          (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base tail)
              (fun j : Fin k =>
                basisLinearEval
                  (fun a x => gaussianCoordBasisValue x i a)
                  (coeff j tail) active))
          (gaussianPi (gaussianCoeffTargetDim n m)) := by
    intro tail
    exact
      GaussianCoordinateReplacement.integrable_scalarTaylor2Sum_gaussianCoordBasis
        i (UniqueGames.mooExplicitZeta lam) (base tail) (fun j => coeff j tail)
  have htarget_cube_int :
      ∀ (tail : Fin D → ℝ) (j : Fin k),
        Integrable
          (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a)
              (coeff j tail) active| ^ (3 : ℕ))
          (gaussianPi (gaussianCoeffTargetDim n m)) := by
    intro tail j
    exact
      GaussianCoordinateReplacement.integrable_abs_basisLinearEval_gaussianCoordBasis_pow_three_of_zero
        i (coeff j tail) ((Q.coord j).gaussianCoordinateActiveFiberCoeff_zero i tail)
  have hmain :=
    FiniteProbabilityMass.abs_gaussianMean_avg_truncSmoothApprox_linearFiber_finite_gaussian_le_diagonal
      (prob := prob) E i hlam base coeff
      hsource_mixed htarget_mixed hbudget_mixed
      htarget_smooth_int htarget_low_int htarget_cube_int
  have htarget_outer :
      gaussianMean D
          (fun tail : Fin D → ℝ =>
            gaussianMean (gaussianCoeffTargetDim n m)
              (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
                truncSmoothApprox lam
                  (fun j : Fin k =>
                    base tail j +
                      basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a)
                        (coeff j tail) active)))
        =
      Q.gaussianBlockGaussianActiveZetaTarget i lam := by
    simpa [D, base, coeff] using
      Q.gaussianBlockGaussianActiveZetaTarget_eq_mean_mixedTarget i lam
  have hsource_outer :
      gaussianMean D
          (fun tail : Fin D → ℝ =>
            prob.avg
              (fun ω : Ω =>
                truncSmoothApprox lam
                  (fun j : Fin k =>
                    base tail j + basisLinearEval E.basis (coeff j tail) ω)))
        =
      Q.gaussianBlockFiniteActiveZetaSource prob E i lam := by
    simpa [D, base, coeff] using
      Q.gaussianBlockFiniteActiveZetaSource_eq_mean_expanded prob E i lam
  have hbudget_outer :
      gaussianMean D
          (fun tail : Fin D → ℝ =>
            40 / lam / 6 *
              ((∑ x : Fin k,
                  prob.avg fun ω : Ω =>
                    |basisLinearEval E.basis (coeff x tail) ω| ^ (3 : ℕ)) +
                ∑ x : Fin k,
                  gaussianMean (gaussianCoeffTargetDim n m) fun active =>
                    |basisLinearEval
                        (fun a x => gaussianCoordBasisValue x i a)
                        (coeff x tail) active| ^ (3 : ℕ)))
        =
      Q.gaussianBlockZetaDiagonalBudget prob E i lam := by
    simpa [D, coeff] using
      Q.gaussianBlockZetaDiagonalBudget_eq_mean_expanded prob E i lam
  rw [hsource_outer, htarget_outer, hbudget_outer] at hmain
  exact hmain

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
