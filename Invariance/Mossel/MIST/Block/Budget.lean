import Invariance.Mossel.MIST.Block.Step
import Invariance.Mossel.MIST.Replacement.HeadBudget

/-!
# Gaussian-block zeta cubic budgets for MIST

The proof of the Majority is Stablest theorem (MIST, Theorem 6.3 of Mossel, *Gaussian bounds for
noise correlation of functions*) replaces the finite coordinates by Gaussian blocks one at a
time. This file proves the fiberwise cubic comparison used in each such replacement step.

For a frozen outside Gaussian coefficient tail, the active target block is a centered Gaussian
one-block linear form. Its `L³` moment is bounded by twice the `3/2` power of its `L²` moment,
that `L²` moment agrees with the second moment of the finite orthonormal source fiber, and the
finite inequality `‖·‖₂ ≤ ‖·‖₃` turns this into a comparison with the finite source cubic budget.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory
open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {n m k : ℕ}

/-- Finite active-block cubic budget at a frozen Gaussian outside tail. -/
def gaussianBlockFiniteActiveCubicFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  ∑ j : Fin k,
    prob.avg
      (fun ω : Ω =>
        |basisLinearEval E.basis
          ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω| ^
            (3 : ℕ))

/-- Gaussian active-block cubic budget at a frozen Gaussian outside tail. -/
def gaussianBlockGaussianActiveCubicFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  ∑ j : Fin k,
    gaussianMean (gaussianCoeffTargetDim n m)
      (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        |basisLinearEval
          (fun a x => gaussianCoordBasisValue x i a)
          ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
          active| ^ (3 : ℕ))

/-- Averaged finite active-block cubic budget over the outside Gaussian tail. -/
def gaussianBlockFiniteActiveCubic
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (Q.gaussianBlockFiniteActiveCubicFiber prob E i)

/-- Averaged Gaussian active-block cubic budget over the outside Gaussian tail. -/
def gaussianBlockGaussianActiveCubic
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) : ℝ :=
  gaussianMean (gaussianCoeffTargetDim n m)
    (Q.gaussianBlockGaussianActiveCubicFiber i)

/--
Fiberwise comparison of the Gaussian active cubic budget with the finite active
source budget.

This is the arbitrary-coordinate Gaussian-tail version of
`sum_gaussianHeadLowDegreeActiveCoeff_cubic_le_two_sum_source_cubic`.
-/
theorem gaussianBlockGaussianActiveCubicFiber_le_two_finiteActiveCubicFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianBlockGaussianActiveCubicFiber i tail
      ≤ 2 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail := by
  have hterm :
      ∀ j : Fin k,
        gaussianMean (gaussianCoeffTargetDim n m)
          (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a)
              ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail)
              active| ^ (3 : ℕ))
          ≤
        2 *
          prob.avg
            (fun ω : Ω =>
              |basisLinearEval E.basis
                ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω| ^
                  (3 : ℕ)) := by
    intro j
    let c : Fin (m + 1) → ℝ :=
      (Q.coord j).gaussianCoordinateActiveFiberCoeff i tail
    let A : Ω → ℝ := fun ω : Ω => basisLinearEval E.basis c ω
    have hc0 : c 0 = 0 := by
      dsimp [c]
      exact (Q.coord j).gaussianCoordinateActiveFiberCoeff_zero i tail
    have hgauss :=
      GaussianCoordinateReplacement.gaussianMean_abs_basisLinearEval_gaussianCoordBasis_pow_three_le_two_mul_secondMoment_rpow
        i c hc0
    have hsecond :
        gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              (basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) c active) ^
                (2 : ℕ))
          =
        prob.secondMoment A := by
      have hgauss_sq :=
        GaussianCoordinateReplacement.gaussianMean_basisLinearEval_sq_gaussianCoordBasis_eq_sum_sq
          i c
      have hfinite_sq : prob.secondMoment A = ∑ a : Fin (m + 1), c a ^ (2 : ℕ) := by
        dsimp [A]
        exact E.secondMoment_linearEval c
      exact hgauss_sq.trans hfinite_sq.symm
    have hfinite_l2_l3 :
        (prob.secondMoment A) ^ (3 / 2 : ℝ) ≤ prob.thirdAbsMoment A :=
      Invariance.Mossel.FiniteProbabilityMass.secondMoment_rpow_three_halves_le_thirdAbsMoment
        prob A
    calc
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
            |basisLinearEval
              (fun a x => gaussianCoordBasisValue x i a) c active| ^
              (3 : ℕ))
          ≤
        2 *
          (gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              (basisLinearEval
                (fun a x => gaussianCoordBasisValue x i a) c active) ^
                (2 : ℕ))) ^ (3 / 2 : ℝ) := hgauss
      _ =
        2 * (prob.secondMoment A) ^ (3 / 2 : ℝ) := by
          rw [hsecond]
      _ ≤ 2 * prob.thirdAbsMoment A := by
          exact mul_le_mul_of_nonneg_left hfinite_l2_l3 (by norm_num)
      _ =
        2 *
          prob.avg
            (fun ω : Ω =>
              |basisLinearEval E.basis
                ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω| ^
                  (3 : ℕ)) := by
          rfl
  calc
    Q.gaussianBlockGaussianActiveCubicFiber i tail
        ≤
      ∑ j : Fin k,
        2 *
          prob.avg
            (fun ω : Ω =>
              |basisLinearEval E.basis
                ((Q.coord j).gaussianCoordinateActiveFiberCoeff i tail) ω| ^
                  (3 : ℕ)) := by
        unfold gaussianBlockGaussianActiveCubicFiber
        exact Finset.sum_le_sum fun j _hj => hterm j
    _ =
      2 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail := by
        unfold gaussianBlockFiniteActiveCubicFiber
        rw [Finset.mul_sum]

/--
The diagonal Taylor budget for one Gaussian-block zeta replacement is at most
three times the finite active cubic source budget, up to the explicit Taylor
constant.
-/
theorem gaussianBlockZetaDiagonalBudgetFiber_le_finiteActiveCubicFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (tail : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam tail
      ≤
    (40 / lam) / 6 *
      (3 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail) := by
  let S : ℝ := Q.gaussianBlockFiniteActiveCubicFiber prob E i tail
  let T : ℝ := Q.gaussianBlockGaussianActiveCubicFiber i tail
  have htarget : T ≤ 2 * S := by
    dsimp [T, S]
    exact Q.gaussianBlockGaussianActiveCubicFiber_le_two_finiteActiveCubicFiber prob E i tail
  have hbudget_eq :
      Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam tail =
        (40 / lam) / 6 * (S + T) := by
    dsimp [S, T, gaussianBlockFiniteActiveCubicFiber,
      gaussianBlockGaussianActiveCubicFiber, gaussianBlockZetaDiagonalBudgetFiber]
  have hsum : S + T ≤ 3 * S := by
    linarith
  have hfactor_nonneg : 0 ≤ (40 / lam) / 6 := by
    positivity
  calc
    Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam tail
        =
      (40 / lam) / 6 * (S + T) := hbudget_eq
    _ ≤ (40 / lam) / 6 * (3 * S) :=
        mul_le_mul_of_nonneg_left hsum hfactor_nonneg
    _ =
      (40 / lam) / 6 *
        (3 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail) := by
        rfl

/--
Averaged Gaussian active cubic budget over the outside Gaussian tail, bounded
by twice the averaged finite active cubic budget.
-/
theorem gaussianBlockGaussianActiveCubic_le_two_finiteActiveCubic
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n)
    (hfinite_int :
      Integrable
        (Q.gaussianBlockFiniteActiveCubicFiber prob E i)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hgaussian_int :
      Integrable
        (Q.gaussianBlockGaussianActiveCubicFiber i)
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    Q.gaussianBlockGaussianActiveCubic i
      ≤ 2 * Q.gaussianBlockFiniteActiveCubic prob E i := by
  let D := gaussianCoeffTargetDim n m
  have hrhs_int :
      Integrable
        (fun tail : Fin D → ℝ =>
          2 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail)
        (gaussianPi D) := by
    simpa [D] using hfinite_int.const_mul 2
  have hmono :
      gaussianMean D (Q.gaussianBlockGaussianActiveCubicFiber i)
        ≤
      gaussianMean D
        (fun tail : Fin D → ℝ =>
          2 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail) := by
    refine gaussianMean_mono_of_integrable D ?_ hrhs_int ?_
    · simpa [D] using hgaussian_int
    · intro tail
      exact Q.gaussianBlockGaussianActiveCubicFiber_le_two_finiteActiveCubicFiber
        prob E i tail
  calc
    Q.gaussianBlockGaussianActiveCubic i
        =
      gaussianMean D (Q.gaussianBlockGaussianActiveCubicFiber i) := by
        rfl
    _ ≤
      gaussianMean D
        (fun tail : Fin D → ℝ =>
          2 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail) := hmono
    _ =
      2 * Q.gaussianBlockFiniteActiveCubic prob E i := by
        unfold gaussianBlockFiniteActiveCubic gaussianMean
        rw [MeasureTheory.integral_const_mul]

/--
The averaged diagonal Taylor budget for one Gaussian-block zeta replacement is
controlled by the averaged finite active cubic source budget.
-/
theorem gaussianBlockZetaDiagonalBudget_le_finiteActiveCubic
    (Q : VectorMultilinearCoefficientModel n m k)
    (prob : FiniteProbabilityMass Ω)
    (E : FiniteOrthonormalEnsemble prob m)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (hfinite_int :
      Integrable
        (Q.gaussianBlockFiniteActiveCubicFiber prob E i)
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hbudget_int :
      Integrable
        (Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam)
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    Q.gaussianBlockZetaDiagonalBudget prob E i lam
      ≤
    (40 / lam) / 6 *
      (3 * Q.gaussianBlockFiniteActiveCubic prob E i) := by
  let D := gaussianCoeffTargetDim n m
  let factor : ℝ := (40 / lam) / 6
  have hrhs_int :
      Integrable
        (fun tail : Fin D → ℝ =>
          factor * (3 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail))
        (gaussianPi D) := by
    have hbase :
        Integrable
          (fun tail : Fin D → ℝ =>
            Q.gaussianBlockFiniteActiveCubicFiber prob E i tail)
          (gaussianPi D) := by
      simpa [D] using hfinite_int
    simpa [mul_assoc, factor] using (hbase.const_mul (factor * 3))
  have hmono :
      gaussianMean D (Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam)
        ≤
      gaussianMean D
        (fun tail : Fin D → ℝ =>
          factor * (3 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail)) := by
    refine gaussianMean_mono_of_integrable D ?_ hrhs_int ?_
    · simpa [D] using hbudget_int
    · intro tail
      simpa [factor, D] using
        Q.gaussianBlockZetaDiagonalBudgetFiber_le_finiteActiveCubicFiber
          prob E i hlam tail
  calc
    Q.gaussianBlockZetaDiagonalBudget prob E i lam
        =
      gaussianMean D (Q.gaussianBlockZetaDiagonalBudgetFiber prob E i lam) := by
        rfl
    _ ≤
      gaussianMean D
        (fun tail : Fin D → ℝ =>
          factor * (3 * Q.gaussianBlockFiniteActiveCubicFiber prob E i tail)) := hmono
    _ =
      factor * (3 * Q.gaussianBlockFiniteActiveCubic prob E i) := by
        unfold gaussianBlockFiniteActiveCubic gaussianMean
        rw [MeasureTheory.integral_const_mul]
        rw [MeasureTheory.integral_const_mul]
    _ =
      (40 / lam) / 6 *
        (3 * Q.gaussianBlockFiniteActiveCubic prob E i) := by
        rfl

/--
One-block finite-to-Gaussian `ζ` replacement for the Gaussian coefficient target, with the
diagonal Taylor budget bounded by the averaged finite active cubic source budget:
the replacement error is at most `(40 / λ) / 6 · 3 · gaussianBlockFiniteActiveCubic`.

In this form no target-side Gaussian cubic terms remain, which is what the sum over the
Gaussian-block hybrid needs.
-/
theorem abs_gaussianBlockFiniteActiveZetaSource_sub_gaussianBlockGaussianActiveZetaTarget_le_finiteActiveCubic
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
        (gaussianPi (gaussianCoeffTargetDim n m)))
    (hfinite_cubic_int :
      Integrable
        (Q.gaussianBlockFiniteActiveCubicFiber prob E i)
        (gaussianPi (gaussianCoeffTargetDim n m))) :
    |Q.gaussianBlockFiniteActiveZetaSource prob E i lam -
      Q.gaussianBlockGaussianActiveZetaTarget i lam|
      ≤
    (40 / lam) / 6 *
      (3 * Q.gaussianBlockFiniteActiveCubic prob E i) := by
  exact
    le_trans
      (Q.abs_gaussianBlockFiniteActiveZetaSource_sub_gaussianBlockGaussianActiveZetaTarget_le
        prob E i hlam hsource_int htarget_int hbudget_int)
      (Q.gaussianBlockZetaDiagonalBudget_le_finiteActiveCubic
        prob E i hlam hfinite_cubic_int hbudget_int)

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
