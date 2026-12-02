import UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.Induction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.SingleSupportDiscreteReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.HeadGaussianComparisonPackaging
import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedComparison

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.ScaledCubeWolff

Paper-coordinate Wolff cube bound from recursive finite-support noisy cube estimates.

The long-code noisy cube theorem at Wolff noise from `LongCodeFiniteSupportNoisyCubeInduction`
is lifted through the single-support and grouped unweighted block reductions.  This yields the
paper-coordinate Wolff cube bound with the explicit degree-scaling factor.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff_recursive
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff q := by
  exact
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff_of_longCodeFiniteSupportNoisyCubeAt
      (q := q)
      (mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_wolff_recursive (q := q))

theorem mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundWolff_recursive
    {q : ℕ} [NeZero q] :
    MooUniformQaryPaperCoordinateTailBasisScaledCubeBoundAt q (mooPaperWolffEta q) := by
  exact
    mooUniformQaryPaperCoordinateTailBasisScaledCubeBoundWolff_of_headGaussianComparisonAt_and_unweightedHeadSupportNoisyWolff
      (q := q)
      (mooUniformQaryPaperCoordinateTailBasisHeadGaussianComparisonWolff (q := q))
      (mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff_recursive (q := q))

end

end UniqueGames.ConstantRegime
