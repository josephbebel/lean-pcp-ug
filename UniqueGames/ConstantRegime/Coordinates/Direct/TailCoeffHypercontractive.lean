import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.Hypercontractive

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffHypercontractive

Bridge from the scalar tail-basis noisy `(2,3)` theorem to the direct paper-coordinate cubic
package.

The reduction composes two implications:

* `TailBasisHypercontractive` turns a scalar tail-basis noisy
  `(2,3,η)` input into `MooUniformQaryPaperCoordinateTailBasisAveragedCubeBound q`;
* `ConcreteDirectTailCoeffCubicReduction` turns that averaged
  tail-basis cube bound into the direct cubic theorem on Route B.

The scalar input is assumed at `0 < η ≤ 1` with `η⁻³ = 8 * sqrt q`.
The direct cubic consequence also requires the stated integrability hypotheses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound_of_hypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q η) :
    MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound q := by
  exact
    mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound_of_tailBasisAveragedCubeBound
      (q := q)
      (mooUniformQaryPaperCoordinateTailBasisAveragedCubeBound_of_hypercontractiveAt
        (q := q) hη0 hη1 hηcube hHC)

theorem
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_hypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hblock_int : MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q)
    (hV_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q η) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q := by
  exact
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_tailBasisAveragedCubeBound
      (q := q) hblock_int hV_int
      (mooUniformQaryPaperCoordinateTailBasisAveragedCubeBound_of_hypercontractiveAt
        (q := q) hη0 hη1 hηcube hHC)

end

end UniqueGames.ConstantRegime
