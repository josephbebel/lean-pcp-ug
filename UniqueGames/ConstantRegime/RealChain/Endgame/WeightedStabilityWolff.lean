import UniqueGames.ConstantRegime.RealChain.Endgame.WeightedWolff
import UniqueGames.ConstantRegime.RealChain.Endgame.Basic

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.WeightedStabilityWolff

Primitive invariance and conditional paper-strength invariance from the real-chain Wolff bounds.

The corrected real-basis chain and Wolff hypercontractive bounds give primitive invariance
without an additional theorem hypothesis. The paper-strength result below requires the
universal primitive stability law. Local soundness uses the endpoint witness theorem in
`EndpointWitnessExplicitZeta` or the paper-bound-to-clip bridge in `Soundness.HonestSoundness`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_realChainWeightedHypercontractive_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact
    mooUniformQaryThirdDerivInvariancePrimitive_of_realChainCubicData
      (q := q)
      (mooUniformQaryPaperRealChainDiscreteCubicBound_wolff (q := q))
      (mooUniformQaryPaperRealChainGaussianCubicBound_wolff (q := q))

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_realChainWeightedHypercontractive_wolff_and_stability
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hstab : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  exact
    mooUniformQaryThirdDerivInvariancePaperBound_of_realChainCubicData_and_stability
      (q := q) ρ
      (mooUniformQaryPaperRealChainDiscreteCubicBound_wolff (q := q))
      (mooUniformQaryPaperRealChainGaussianCubicBound_wolff (q := q))
      hstab

/-!
Unsupported stronger implication:
the proposed theorem

* `mooUniformQaryC3InvarianceTarget_of_realChainWeightedHypercontractive_wolff_and_stability`

is intentionally not provided here.  The weighted real-chain Wolff route plus primitive
stability recover the paper-strength theorem, but not the stronger full-noise target
`MooUniformQaryC3InvarianceTarget`.
-/

end

end UniqueGames.ConstantRegime
