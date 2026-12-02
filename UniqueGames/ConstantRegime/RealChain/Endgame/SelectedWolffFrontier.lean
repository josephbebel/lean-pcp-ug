import UniqueGames.ConstantRegime.RealChain.Endgame.SelectedWolffReduction

/-!
# UniqueGames.ConstantRegime.RealChain.Endgame.SelectedWolffFrontier

Selected-`lam`, fixed-`γ = mooPaperWolffGamma q` real-chain bounds.

The pointwise bridge from weighted corrected mass to a nonnegative scalar-gap integrand is
false. The real-chain route derives the single-swap theorem used by the analytic endgame
from discrete and Gaussian cubic bounds. This file combines those bounds and specializes
their implication using the Wolff estimates.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Discrete and Gaussian cubic bounds for the selected-`lam`, fixed-`γ` real chain. -/
def MooUniformQaryPaperRealChainSelectedLamWolffGammaFrontierPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperRealChainDiscreteCubicBound q ∧
    MooUniformQaryPaperRealChainGaussianCubicBound q

/-- The two real-chain cubic bounds imply the single-swap block theorem. -/
theorem mooUniformQarySingleSwapBlockBound_of_selectedLamWolffGammaRealChainFrontier
    {q : ℕ} [NeZero q]
    (hfront : MooUniformQaryPaperRealChainSelectedLamWolffGammaFrontierPackage q) :
    MooUniformQarySingleSwapBlockBound q := by
  rcases hfront with ⟨hdisc, hgauss⟩
  exact
    mooUniformQarySingleSwapBlockBound_of_realChainCubicData
      (q := q) hdisc hgauss

/-- Wolff hypercontractivity supplies both real-chain cubic bounds. -/
theorem mooUniformQaryPaperRealChainSelectedLamWolffGammaFrontierPackage_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperRealChainSelectedLamWolffGammaFrontierPackage q := by
  exact
    ⟨mooUniformQaryPaperRealChainDiscreteCubicBound_wolff (q := q),
      mooUniformQaryPaperRealChainGaussianCubicBound_wolff (q := q)⟩

/-- The selected-`lam`, fixed-`γ` Wolff estimates imply the single-swap block bound. -/
theorem mooUniformQarySingleSwapBlockBound_of_selectedLamWolffGammaRealChainFrontier_wolff
    {q : ℕ} [NeZero q] :
    MooUniformQarySingleSwapBlockBound q := by
  exact
    mooUniformQarySingleSwapBlockBound_of_selectedLamWolffGammaRealChainFrontier
      (q := q)
      (mooUniformQaryPaperRealChainSelectedLamWolffGammaFrontierPackage_wolff
        (q := q))

end

end UniqueGames.ConstantRegime
