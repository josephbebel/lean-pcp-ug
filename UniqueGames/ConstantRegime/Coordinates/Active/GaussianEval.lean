import UniqueGames.LongCodeMOO.Coordinates.Active.Coeff
import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.GaussianEval

Right-hand split rewrites for the paper-coordinate active Gaussian bridge.

This file rewrites the corrected real active Gaussian block in terms of the packaged active
coefficient family from `LongCodeMOOPaperCoordinateActiveCoeff.lean`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

theorem longCodePaperCoordinateRealGaussianEval_split_activeCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          longCodePaperRealGaussianBlock (q := q)
            (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y))
      =
    gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          longCodePaperRealGaussianBlock (q := q)
            (longCodePaperRealActiveCoeff (q := q)
              (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))) y)) := by
  refine Gaussian.gaussianMean_eq_of_pointwise ?_
  intro y
  congr 2
  rw [longCodePaperCoordinateDiscreteRealCoeff_eq_activeCoeff
    (q := q) (R := R) γ d k h x
    (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)]

theorem longCodePaperCoordinateRealGaussianAveragedEval_eq_split_activeCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateRealGaussianEval (q := q) (R := R) γ d k h Ψ x z)
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    longCodePaperCoordinateRealGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x
      =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          Ψ (
            longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealActiveCoeff (q := q)
                (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x
                  (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))) y))
      ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
  rw [longCodePaperCoordinateRealGaussianAveragedEval_eq_split_of_integrable
    (q := q) (R := R) γ d k h Ψ x hEval_int]
  refine integral_congr_ae ?_
  filter_upwards with yr
  exact longCodePaperCoordinateRealGaussianEval_split_activeCoeff
    (q := q) (R := R) γ d k h Ψ x yr

end

end UniqueGames.ConstantRegime
