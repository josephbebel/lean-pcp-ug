import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction

/-!
# UniqueGames.ConstantRegime.RealChain.Gaussian.Resampling

Gaussian resampling for the corrected real-basis replacement chain.  The pointwise Gaussian-mean
identity under a third-derivative bound yields the averaged resampling and increment-realization
theorems.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

theorem gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianEval
        (q := q) (R := R) γ d k h Ψ x y)
      =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        Ψ (
          longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
          longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y)) := by
  exact gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise_of_thirdDerivBound
    (q := q) (R := R) γ d k h Ψ M hΨ x

theorem mooUniformQaryPaperRealChainGaussianResampling_theorem
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainGaussianResampling q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hΨ i
  refine avg_congr ?_
  intro x
  exact gaussianMean_longCodePaperRealChainGaussianEval_eq_pointwise
    (q := q) (R := R) γ d i h Ψ M hΨ x

theorem mooUniformQaryPaperRealChainIncrementRealization_theorem
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainIncrementRealization q :=
  mooUniformQaryPaperRealChainIncrementRealization_of_gaussianResampling
    (q := q) mooUniformQaryPaperRealChainGaussianResampling_theorem

end

end UniqueGames.ConstantRegime
