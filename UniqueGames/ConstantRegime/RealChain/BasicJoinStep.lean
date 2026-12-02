import UniqueGames.ConstantRegime.RealChain.SequenceDecomposition

/-!
# UniqueGames.ConstantRegime.RealChain.BasicJoinStep

Proved archival basic join-step lemmas preserved for reference.

This file records an earlier outer-state formulation of the one-step local chain bounds.
It is preserved as archival support code rather than used by the active join proof. The finished
join argument now runs through `LongCodeMOOPaperRealChainNoisyJoinOuterSwap.lean` instead.

For a fixed outer state at coordinate `k`, the stage-`k` and stage-`k+1` chain polynomials are
exactly the discrete and Gaussian affine local models from
`LongCodeMOOPaperRealLocalHypercontractive.lean`. This file packages the resulting pointwise
`L³` bounds by the common quadratic mass

`a0^2 + \sum_u c_u^2`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

def longCodePaperRealChainOuterSqMass
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  (s.base γ d h) ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (s.coeff γ d h u) ^ (2 : ℕ)

theorem avg_abs_longCodePaperRealChainPoly_stage_le_outerSqMass
    {q R : ℕ} [NeZero q] {k : Fin R}
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q 1)
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealChainPoly (q := q) (R := R) γ d h k.1
        (Function.update s.x k a) (s.extendActive ya)| ^ (3 : ℕ))
      ≤
    (longCodePaperRealChainOuterSqMass s γ d h) ^ (3 / 2 : ℝ) := by
  rw [show
    (longCodePaperRealChainOuterSqMass s γ d h) ^ (3 / 2 : ℝ)
      =
    ((s.base γ d h) ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (s.coeff γ d h u) ^ (2 : ℕ))
      ^ (3 / 2 : ℝ) by
        rfl]
  have hlocal :=
    hdisc (s.base γ d h) (s.coeff γ d h)
  calc
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealChainPoly (q := q) (R := R) γ d h k.1
        (Function.update s.x k a) (s.extendActive ya)| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q =>
      |s.discreteAffine γ d h a| ^ (3 : ℕ)) := by
        refine Probability.avg_eq_of_const ?_
        intro a
        rw [LongCodePaperRealChainOuterState.poly_eq_discreteAffine
          (s := s) γ d h ya a]
  _ ≤
    ((s.base γ d h) ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (s.coeff γ d h u) ^ (2 : ℕ))
      ^ (3 / 2 : ℝ) := by
        simpa [LongCodePaperRealChainOuterState.discreteAffine,
          longCodePaperRealChainOuterSqMass]
          using hlocal

theorem gaussianMean_abs_longCodePaperRealChainPoly_succ_le_outerSqMass
    {q R : ℕ} [NeZero q] {k : Fin R}
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q 1)
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |longCodePaperRealChainPoly (q := q) (R := R) γ d h (k.1 + 1) s.x
          (s.extendActive
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)))| ^ (3 : ℕ))
      ≤
    (longCodePaperRealChainOuterSqMass s γ d h) ^ (3 / 2 : ℝ) := by
  rw [show
    (longCodePaperRealChainOuterSqMass s γ d h) ^ (3 / 2 : ℝ)
      =
    ((s.base γ d h) ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (s.coeff γ d h u) ^ (2 : ℕ))
      ^ (3 / 2 : ℝ) by
        rfl]
  have hlocal :=
    hgauss (s.base γ d h) (s.coeff γ d h)
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |longCodePaperRealChainPoly (q := q) (R := R) γ d h (k.1 + 1) s.x
          (s.extendActive
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)))| ^ (3 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |s.gaussianAffine γ d h
          (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          rw [LongCodePaperRealChainOuterState.poly_succ_eq_gaussianAffine
            (s := s) γ d h
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))]
    _ =
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (s.base γ d h) (s.coeff γ d h) y| ^ (3 : ℕ)) := by
          unfold localPaperRealActiveGaussianDim longCodePaperRealActiveGaussianDim
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          have hvec :
              longCodePaperRealActiveVec (q := q)
                (fun u => y ((localPaperRealActiveGaussianEquiv q) u))
                =
              fun j => y j := by
            funext j
            let j0 : Fin (localPaperRealActiveGaussianDim q) := j
            exact congrArg y ((localPaperRealActiveGaussianEquiv q).apply_symm_apply j0)
          simp only [LongCodePaperRealChainOuterState.gaussianAffine]
          exact congrArg
            (fun z =>
              |longCodePaperRealGaussianAffineCombo (q := q)
                (s.base γ d h) (s.coeff γ d h) z| ^ (3 : ℕ))
            hvec
    _ ≤
    ((s.base γ d h) ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (s.coeff γ d h u) ^ (2 : ℕ))
      ^ (3 / 2 : ℝ) := by
        simpa [longCodePaperRealChainOuterSqMass,
          localPaperRealActiveGaussianDim, longCodePaperRealActiveGaussianDim]
          using hlocal

end

end UniqueGames.ConstantRegime
