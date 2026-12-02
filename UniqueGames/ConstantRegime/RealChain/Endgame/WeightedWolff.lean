import UniqueGames.LongCodeMOO.RealChain.AveragedCore
import UniqueGames.ConstantRegime.RealChain.Gaussian.Resampling
import UniqueGames.ConstantRegime.RealChain.Endgame.WeightedHypercontractive
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff
import UniqueGames.LongCodeMOO.Invariance.Paper

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.WeightedWolff

Real-chain cubic bounds from the weighted second-moment law and Wolff hypercontractivity.

The exact second moment is weighted. Monotonicity of weighted influence converts this law
and the hypercontractive estimates into the paper cubic bounds.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryPaperRealChainDiscreteCubicBound_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainDiscreteCubicBound q := by
  exact
    mooUniformQaryPaperRealChainDiscreteCubicBound_of_weightedSecondMoment_and_hypercontractive
      (q := q)
      mooUniformQaryPaperRealChainWeightedSecondMomentLaw_theorem
      (mooUniformQaryPaperRealChainDiscreteHypercontractive_wolff (q := q))

theorem mooUniformQaryPaperRealChainGaussianCubicBound_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainGaussianCubicBound q := by
  exact
    mooUniformQaryPaperRealChainGaussianCubicBound_of_weightedSecondMoment_and_hypercontractive
      (q := q)
      mooUniformQaryPaperRealChainWeightedSecondMomentLaw_theorem
      (mooUniformQaryPaperRealChainGaussianHypercontractive_wolff (q := q))

/-!
Unsupported stronger implications:
the proposed theorems

* `mooUniformQaryThirdDerivInvariancePaperBound_of_realChainWeightedHypercontractive_wolff`
* `mooUniformQaryC3InvarianceTarget_of_realChainWeightedHypercontractive_wolff`

are intentionally not provided here.  The weighted real-chain Wolff route gives the explicit
single-swap theorem and the cubic bounds, but it does not by itself supply the extra stability
input needed for the paper-strength `(1 - γ)` target, and does not prove the
stronger full-noise target `MooUniformQaryC3InvarianceTarget`.
-/

end

end UniqueGames.ConstantRegime
