import Invariance.Mossel.MIST.Target.Coefficient
import Invariance.Mossel.SmoothedTruncation.ExplicitZeta

/-!
# Integrability of the smoothed `ζ` under Gaussian inputs

`mooExplicitZeta λ` is an explicit `C³` approximation of `t ↦ dist(t, [0,1])²`, the scalar
truncation functional `ζ` (the prefix `moo` refers to Mossel–O'Donnell–Oleszkiewicz). It is within
`6λ²` of `dist(t, [0,1])²`, so it is bounded by `6λ² + 2t² + 2`. A multilinear coefficient model
evaluated at a standard Gaussian input has finite second moment, so the scalar smoothing and its
vector sum `truncSmoothApprox λ` are integrable under the Gaussian law.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/--
For `λ > 0`, `mooExplicitZeta λ` applied to `Q` evaluated at a standard Gaussian input is
integrable.
-/
theorem integrable_mooExplicitZeta_gaussianTargetEval
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        UniqueGames.mooExplicitZeta lam (Q.gaussianTargetEval x))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let Y : (Fin (gaussianCoeffTargetDim n m) → ℝ) → ℝ :=
    fun x => Q.gaussianTargetEval x
  have hY_meas : Measurable Y := by
    simpa [Y] using Q.measurable_gaussianTargetEval
  have hY_sq :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => (Y x) ^ (2 : ℕ))
        (gaussianPi (gaussianCoeffTargetDim n m)) := by
    simpa [Y] using Q.integrable_gaussianTargetEval_sq
  have hmajor :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          6 * lam ^ (2 : ℕ) + (2 * (Y x) ^ (2 : ℕ) + 2))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    (integrable_const (6 * lam ^ (2 : ℕ))).add
      ((hY_sq.const_mul 2).add (integrable_const 2))
  have hmeas :
      AEStronglyMeasurable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          UniqueGames.mooExplicitZeta lam (Y x))
        (gaussianPi (gaussianCoeffTargetDim n m)) :=
    ((UniqueGames.measurable_mooExplicitZeta lam).comp hY_meas).aestronglyMeasurable
  refine hmajor.mono' hmeas ?_
  filter_upwards with x
  have hdist :
      (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ) =
        (Y x - clamp01 (Y x)) ^ (2 : ℕ) := by
    rw [Gaussian.distToUnitInterval_eq_abs_sub_clamp,
      ← clamp01_eq_ust_clamp01 (Y x), sq_abs]
  have hzeta :=
    UniqueGames.abs_mooExplicitZeta_sub_distToUnitInterval_sq_le_six_lambda_sq
      (lam := lam) (x := Y x) hlam
  have hdist_bound :
      (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)
        ≤ 2 * (Y x) ^ (2 : ℕ) + 2 := by
    rw [hdist]
    exact sq_sub_clamp01_le_two_sq_add_two (Y x)
  have hnonneg_dist : 0 ≤ (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ) := by
    positivity
  calc
    ‖UniqueGames.mooExplicitZeta lam (Y x)‖
        = |UniqueGames.mooExplicitZeta lam (Y x)| := by
          rw [Real.norm_eq_abs]
    _ ≤
      |UniqueGames.mooExplicitZeta lam (Y x) -
          (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)| +
        |(Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)| := by
        have h :=
          abs_add_le
            (UniqueGames.mooExplicitZeta lam (Y x) -
              (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ))
            ((Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ))
        simpa [sub_eq_add_neg, add_assoc] using h
    _ ≤ 6 * lam ^ (2 : ℕ) +
        (2 * (Y x) ^ (2 : ℕ) + 2) := by
        have hdist_abs :
            |(Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ)|
              = (Gaussian.distToUnitInterval (Y x)) ^ (2 : ℕ) :=
          abs_of_nonneg hnonneg_dist
        rw [hdist_abs]
        nlinarith

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
For `λ > 0`, the vector smoothed truncation `truncSmoothApprox λ` applied to `Q` evaluated at a
standard Gaussian input is integrable.
-/
theorem integrable_truncSmoothApprox_gaussianTargetEval
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        truncSmoothApprox lam (Q.gaussianTargetEval x))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold truncSmoothApprox
  refine integrable_finsetSum
    (s := (Finset.univ : Finset (Fin k))) ?_
  intro j _hj
  exact (Q.coord j).integrable_mooExplicitZeta_gaussianTargetEval hlam

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
