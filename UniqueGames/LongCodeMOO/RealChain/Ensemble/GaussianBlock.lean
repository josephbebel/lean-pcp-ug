import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalModel
import UniqueGames.LongCodeMOO.Core.GaussianResample
import Gaussian.Hypercontractivity.LinearFunctional

/-!
# The active Gaussian block of the real model

This file defines the Gaussian block `∑_u c_u g_u` on the real coordinates of one active
coordinate (`UniqueGames.LongCodeMOO.RealChain.Ensemble.Coordinates`) and proves that its second
moment is `∑_u c_u²`. Together with the real expansion of the discrete block in
`UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalModel`, this shows that the discrete block and the
Gaussian block with the same real coefficients have equal second moments
(`avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_gaussianMean_sq_realGaussianBlock`).
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The number of Gaussian variables for one active coordinate, the number of real basis
functions `LongCodePaperRealCoord q`. -/
def longCodePaperRealActiveGaussianDim (q : ℕ) [NeZero q] : ℕ :=
  Fintype.card (LongCodePaperRealCoord q)

/-- An enumeration of `LongCodePaperRealCoord q` by `Fin (longCodePaperRealActiveGaussianDim q)`. -/
noncomputable def longCodePaperRealActiveGaussianEquiv
    (q : ℕ) [NeZero q] :
    LongCodePaperRealCoord q ≃ Fin (longCodePaperRealActiveGaussianDim q) :=
  Fintype.equivFin (LongCodePaperRealCoord q)

/-- The linear Gaussian form `∑_u c_u y_u` on the Gaussian variables of one active coordinate. -/
def longCodePaperRealGaussianBlock
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ)
    (y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) : ℝ :=
  ∑ u : LongCodePaperRealCoord q,
    c u * y ((longCodePaperRealActiveGaussianEquiv q) u)

theorem gaussianMean_sq_longCodePaperRealGaussianBlock
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    _root_.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => (longCodePaperRealGaussianBlock (q := q) c y) ^ 2)
      =
    ∑ u : LongCodePaperRealCoord q, (c u) ^ 2 := by
  let n := longCodePaperRealActiveGaussianDim q
  let a : Fin n → ℝ := fun j => c ((longCodePaperRealActiveGaussianEquiv q).symm j)
  calc
    _root_.gaussianMean n
        (fun y => (longCodePaperRealGaussianBlock (q := q) c y) ^ 2)
      =
    _root_.gaussianMean n (fun y => (Gaussian.linearFunctional a y) ^ 2) := by
        refine Gaussian.gaussianMean_eq_of_pointwise ?_
        intro y
        have hlin :
            longCodePaperRealGaussianBlock (q := q) c y = Gaussian.linearFunctional a y := by
          unfold longCodePaperRealGaussianBlock Gaussian.linearFunctional
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q =>
              c u * y ((longCodePaperRealActiveGaussianEquiv q) u))
            (fun j : Fin n => a j * y j)
            (by
              intro u
              simp [a, n])
        simp [hlin]
    _ = ∑ j : Fin n, (a j) ^ 2 := by
        simpa using gaussianMean_sq_linearFunctional (n := n) a
    _ = ∑ u : LongCodePaperRealCoord q, (c u) ^ 2 := by
        symm
        exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
          (fun u : LongCodePaperRealCoord q => (c u) ^ 2)
          (fun j : Fin n => (a j) ^ 2)
          (by
            intro u
            simp [a, n])

/-- The active discrete block at coordinate `k` and the real Gaussian block with coefficients
`longCodePaperCoordinateDiscreteRealCoeff` have the same second moment. -/
theorem avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_gaussianMean_sq_realGaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ 2)
      =
    _root_.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        (longCodePaperRealGaussianBlock (q := q)
          (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y) ^ 2) := by
  rw [gaussianMean_sq_longCodePaperRealGaussianBlock (q := q)
    (c := longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z)]
  exact avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
    (q := q) (R := R) γ d k h x z
