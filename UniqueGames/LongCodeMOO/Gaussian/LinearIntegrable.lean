import Gaussian.Linear.Integrability
import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive

/-!
# Cubic integrability of affine Gaussian forms

The cube `|a0 + ∑ c_j y_j|³` of an affine form in the active Gaussian coordinates of the
real-coordinate local model is integrable under the standard Gaussian measure.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- `|longCodePaperRealGaussianAffineCombo a0 c|³` is integrable under the standard Gaussian
measure. -/
lemma integrable_abs_longCodePaperRealGaussianAffineCombo_pow_three
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    Integrable
      (fun y : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q) a0 c y| ^ (3 : ℕ))
      (Gaussian.gaussianPi (localPaperRealActiveGaussianDim q)) := by
  let n := localPaperRealActiveGaussianDim q
  let a : Fin n → ℝ := fun j => c ((localPaperRealActiveGaussianEquiv q).symm j)
  have hlin :
      Integrable
        (fun y : Fin n → ℝ => |longCodePaperRealGaussianLinearCombo (q := q) c y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    dsimp [n, a]
    convert Gaussian.integrable_abs_linearFunctional_pow_three
      (fun j => c ((localPaperRealActiveGaussianEquiv q).symm j)) using 1
    funext y
    rw [longCodePaperRealGaussianLinearCombo_eq_linearFunctional (q := q) c y]
  have hconst :
      Integrable
        (fun _ : Fin n → ℝ => 4 * |a0| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    simpa using integrable_const (c := 4 * |a0| ^ (3 : ℕ)) (μ := Gaussian.gaussianPi n)
  have hdom :
      Integrable
        (fun y : Fin n → ℝ =>
          4 * |a0| ^ (3 : ℕ) + 4 * |longCodePaperRealGaussianLinearCombo (q := q) c y| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    exact hconst.add (hlin.const_mul 4)
  have hmeas :
      Measurable
        (fun y : Fin n → ℝ => |longCodePaperRealGaussianAffineCombo (q := q) a0 c y| ^ (3 : ℕ)) := by
    have hlin_meas :
        Measurable (fun y : Fin n → ℝ => longCodePaperRealGaussianLinearCombo (q := q) c y) := by
      dsimp [n, a]
      convert Gaussian.linearFunctional_measurable
        (fun j => c ((localPaperRealActiveGaussianEquiv q).symm j)) using 1
      funext y
      exact longCodePaperRealGaussianLinearCombo_eq_linearFunctional (q := q) c y
    simpa [longCodePaperRealGaussianAffineCombo] using
      ((measurable_const.add hlin_meas).abs.pow_const 3)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  have hbound :=
    Gaussian.abs_add_pow_three_le_four a0 (longCodePaperRealGaussianLinearCombo (q := q) c y)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |longCodePaperRealGaussianAffineCombo (q := q) a0 c y| ^ (3 : ℕ) by positivity)]
  simpa [longCodePaperRealGaussianAffineCombo, mul_add, add_comm, add_left_comm, add_assoc,
    left_distrib, right_distrib] using hbound

end

end
end UniqueGames
