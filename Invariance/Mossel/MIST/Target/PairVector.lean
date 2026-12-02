import Invariance.Mossel.MIST.Rectangular.CoefficientTarget
import Invariance.Mossel.SmoothedTruncation.ExplicitZeta

/-!
# Two-coordinate Gaussian coefficient targets

The proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions", uses
the two-coordinate truncation functional `ζ(P, Q)`, the squared distance of `(P, Q)` to
`[0, 1]²`. One formulation keeps the two scalar Gaussian targets separate
(`rectangularGaussianPairTargetTruncMean`); the invariance principle (Theorem 4.1, CJ in Lean
names) is stated for a vector-valued coefficient model. This file combines two scalar models into
the vector model `twoCoord Q R`, relates its variances and influences to the scalar ones, and
identifies the two forms of the Gaussian `ζ` mean.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m : ℕ}

/-- The `Fin 2`-valued coefficient model with coordinates `Q` and `R`. -/
def twoCoord
    (Q R : MultilinearCoefficientModel n m) :
    VectorMultilinearCoefficientModel n m 2 where
  coord j := if j = (0 : Fin 2) then Q else R

@[simp] theorem twoCoord_coord_zero
    (Q R : MultilinearCoefficientModel n m) :
    (twoCoord Q R).coord (0 : Fin 2) = Q := by
  simp [twoCoord]

@[simp] theorem twoCoord_coord_one
    (Q R : MultilinearCoefficientModel n m) :
    (twoCoord Q R).coord (1 : Fin 2) = R := by
  simp [twoCoord]

@[simp] theorem twoCoord_gaussianTargetEval_zero
    (Q R : MultilinearCoefficientModel n m)
    (z : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    (twoCoord Q R).gaussianTargetEval z (0 : Fin 2) =
      Q.gaussianTargetEval z := by
  simp [VectorMultilinearCoefficientModel.gaussianTargetEval]

@[simp] theorem twoCoord_gaussianTargetEval_one
    (Q R : MultilinearCoefficientModel n m)
    (z : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    (twoCoord Q R).gaussianTargetEval z (1 : Fin 2) =
      R.gaussianTargetEval z := by
  simp [VectorMultilinearCoefficientModel.gaussianTargetEval]

/-- Variance of a two-coordinate model is the sum of scalar variances. -/
theorem twoCoord_variance_eq
    (Q R : MultilinearCoefficientModel n m) :
    (twoCoord Q R).variance = Q.variance + R.variance := by
  unfold variance twoCoord
  simp

/-- Low-degree variance of a two-coordinate model is the sum of scalar low-degree variances. -/
theorem twoCoord_lowDegreeVariance_eq
    (Q R : MultilinearCoefficientModel n m) (d : ℕ) :
    (twoCoord Q R).lowDegreeVariance d =
      Q.lowDegreeVariance d + R.lowDegreeVariance d := by
  unfold lowDegreeVariance twoCoord
  simp

/-- High-degree variance of a two-coordinate model is the sum of scalar high-degree variances. -/
theorem twoCoord_highDegreeVariance_eq
    (Q R : MultilinearCoefficientModel n m) (d : ℕ) :
    (twoCoord Q R).highDegreeVariance d =
      Q.highDegreeVariance d + R.highDegreeVariance d := by
  unfold highDegreeVariance twoCoord
  simp

/-- Low-degree influence of a two-coordinate model is the sum of scalar influences. -/
theorem twoCoord_lowDegreeInfluence_eq
    (Q R : MultilinearCoefficientModel n m) (d : ℕ) (i : Fin n) :
    (twoCoord Q R).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d i + R.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence twoCoord
  simp

/--
If both scalar models have low-degree influence at most `τ` at coordinate `i`, the two-coordinate
model has low-degree influence at most `2τ` there.
-/
theorem twoCoord_lowDegreeInfluence_le_two_mul
    (Q R : MultilinearCoefficientModel n m) (d : ℕ) (i : Fin n) {τ : ℝ}
    (hQ : Q.lowDegreeInfluence d i ≤ τ)
    (hR : R.lowDegreeInfluence d i ≤ τ) :
    (twoCoord Q R).lowDegreeInfluence d i ≤ 2 * τ := by
  rw [twoCoord_lowDegreeInfluence_eq]
  linarith

/--
If both scalar coefficient models have variance at most `1/4`, then every low-degree part of
`twoCoord Q R` has variance at most `1`.
-/
theorem twoCoord_lowDegreeVariance_le_one_of_scalar_variance_le_quarter
    (Q R : MultilinearCoefficientModel n m) (d : ℕ)
    (hQ : Q.variance ≤ 1 / 4)
    (hR : R.variance ≤ 1 / 4) :
    (twoCoord Q R).lowDegreeVariance d ≤ 1 := by
  have hQlow : Q.lowDegreeVariance d ≤ Q.variance := by
    have hsplit := Q.variance_eq_lowDegreeVariance_add_highDegreeVariance d
    have htail := Q.highDegreeVariance_nonneg d
    linarith
  have hRlow : R.lowDegreeVariance d ≤ R.variance := by
    have hsplit := R.variance_eq_lowDegreeVariance_add_highDegreeVariance d
    have htail := R.highDegreeVariance_nonneg d
    linarith
  rw [twoCoord_lowDegreeVariance_eq]
  linarith

/--
The Gaussian mean of `ζ = trunc` of the two-coordinate Gaussian target equals the sum of the two
scalar clamp errors, `rectangularGaussianPairTargetTruncMean`.
-/
theorem gaussianMean_trunc_twoCoord_gaussianTargetEval_eq_rectangularTruncMean
    (Q R : MultilinearCoefficientModel n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          trunc ((twoCoord Q R).gaussianTargetEval z))
      =
    rectangularGaussianPairTargetTruncMean
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval z)
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ => R.gaussianTargetEval z) := by
  unfold gaussianMean trunc rectangularGaussianPairTargetTruncMean
    gaussianClampSecondError truncScalar
  rw [MeasureTheory.integral_finsetSum]
  · simp [VectorMultilinearCoefficientModel.gaussianTargetEval, gaussianMean]
  · intro j _hj
    fin_cases j
    · simpa [VectorMultilinearCoefficientModel.gaussianTargetEval] using
        Q.integrable_gaussianTargetEval_clampError_sq
    · simpa [VectorMultilinearCoefficientModel.gaussianTargetEval] using
        R.integrable_gaussianTargetEval_clampError_sq

end VectorMultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
`gaussianMean_trunc_twoCoord_gaussianTargetEval_eq_rectangularTruncMean` for the prefix
coefficient models of `f` and `g` on the two marginals.
-/
theorem gaussianMean_trunc_twoCoord_pairCoefficientModels_eq_rectangularTruncMean
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    gaussianMean (gaussianCoeffTargetDim (N + 1) m)
        (fun z : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ =>
          trunc
            ((VectorMultilinearCoefficientModel.twoCoord
                (prefixCoefficientModel EX N f)
                (prefixCoefficientModel EY N g)).gaussianTargetEval z))
      =
    rectangularGaussianPairTargetTruncMean
      (gaussianCoefficientScalarTarget EX N f)
      (gaussianCoefficientScalarTarget EY N g) := by
  simpa [gaussianCoefficientScalarTarget] using
    Invariance.Mossel.VectorMultilinearCoefficientModel.gaussianMean_trunc_twoCoord_gaussianTargetEval_eq_rectangularTruncMean
        (prefixCoefficientModel EX N f)
        (prefixCoefficientModel EY N g)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
