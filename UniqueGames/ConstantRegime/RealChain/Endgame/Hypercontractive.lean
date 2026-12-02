import UniqueGames.ConstantRegime.RealChain.Endgame.HypercontractiveReduction
import UniqueGames.ConstantRegime.RealChain.Endgame.Basic

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.Hypercontractive

Conditional invariance for the corrected real-basis replacement chain from its second-moment
law and discrete/Gaussian hypercontractive bounds. Primitive stability is an additional input
for the paper-strength conclusion.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_realChainHypercontractive
    {q : ℕ} [NeZero q]
    (hL2 : MooUniformQaryPaperRealChainSecondMomentLaw q)
    (hdisc : MooUniformQaryPaperRealChainDiscreteHypercontractive q)
    (hgauss : MooUniformQaryPaperRealChainGaussianHypercontractive q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryThirdDerivInvariancePrimitive_of_realChainCubicData
      (q := q)
      (mooUniformQaryPaperRealChainDiscreteCubicBound_of_hypercontractive_and_secondMoment
        (q := q) hL2 hdisc)
      (mooUniformQaryPaperRealChainGaussianCubicBound_of_hypercontractive_and_secondMoment
        (q := q) hL2 hgauss)

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_realChainHypercontractive_and_stability
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hL2 : MooUniformQaryPaperRealChainSecondMomentLaw q)
    (hdisc : MooUniformQaryPaperRealChainDiscreteHypercontractive q)
    (hgauss : MooUniformQaryPaperRealChainGaussianHypercontractive q)
    (hstab : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  exact
    mooUniformQaryThirdDerivInvariancePaperBound_of_realChainCubicData_and_stability
      (q := q) ρ
      (mooUniformQaryPaperRealChainDiscreteCubicBound_of_hypercontractive_and_secondMoment
        (q := q) hL2 hdisc)
      (mooUniformQaryPaperRealChainGaussianCubicBound_of_hypercontractive_and_secondMoment
        (q := q) hL2 hgauss)
      hstab

/-!
Unsupported stronger implication:
`mooUniformQaryC3InvarianceTarget_of_realChainHypercontractive_and_stability` is intentionally
not provided. The real-chain hypercontractive route plus primitive stability recover the
paper-strength theorem, but not the stronger full-noise target
`MooUniformQaryC3InvarianceTarget`.
-/

end

end UniqueGames.ConstantRegime
