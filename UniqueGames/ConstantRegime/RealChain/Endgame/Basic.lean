import UniqueGames.ConstantRegime.RealChain.Endgame.Witness
import UniqueGames.ConstantRegime.LongCodeMOO.Invariance.Endgame

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.Basic

Endgame packaging for the corrected real-basis replacement chain.

Once the real-basis chain cubic bounds are available, the primitive single-swap theorem
follows from `LongCodeMOOPaperRealChainWitness.lean`, and the existing invariance endgame
machinery upgrades that to the primitive / paper / `C3` formulations.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryThirdDerivInvariancePrimitive_of_realChainCubicData
    {q : ℕ} [NeZero q]
    (hdisc3 : MooUniformQaryPaperRealChainDiscreteCubicBound q)
    (hgauss3 : MooUniformQaryPaperRealChainGaussianCubicBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapBlockBound
    (q := q)
    (mooUniformQarySingleSwapBlockBound_of_realChainCubicData
      (q := q) hdisc3 hgauss3)

theorem mooUniformQaryThirdDerivInvariancePaperBound_of_realChainCubicData_and_stability
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hdisc3 : MooUniformQaryPaperRealChainDiscreteCubicBound q)
    (hgauss3 : MooUniformQaryPaperRealChainGaussianCubicBound q)
    (hstab : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  exact mooUniformQaryThirdDerivInvariancePaperBound_of_singleSwapBlock_and_stability
    (q := q) ρ
    (mooUniformQarySingleSwapBlockBound_of_realChainCubicData
      (q := q) hdisc3 hgauss3)
    hstab

/-!
Known false stronger wrapper:
the older theorem

* `mooUniformQaryC3InvarianceTarget_of_realChainCubicData_and_stability`

is intentionally not provided here.  Real-chain cubic data together with primitive stability
recover the honest paper-strength theorem, but not the stronger full-noise target
`MooUniformQaryC3InvarianceTarget`.
-/

end

end UniqueGames.ConstantRegime
