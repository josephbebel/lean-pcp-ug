import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.CenteredLabelIm
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Weighted
import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffVerifier

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffCenteredFrontier

Conditional selected-`lam`, fixed-`γ = mooPaperWolffGamma q` Route B reduction through a
centered-plus-label-imaginary bound.

The quadratic premise bounds the combined inactive-slice quantity

`centeredIncrement + 3 * labelImWeighted`.

Together with the structural, integrability, and fixed-`γ` cubic hypotheses, this premise implies
the selected-`lam` witness and verifier conclusions. The premise is false at `q = 3`, as proved in
`ConcreteDirectExplicitZetaQuadraticSelectedLamWolffGammaCenteredLabelImObstruction`.
Consequently the package cannot be supplied at `q = 3`, and its all-`q ≥ 2` family assumption
does not establish an unconditional verifier theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Conditional selected-`lam`, fixed-`γ` Route B hypotheses. The combined centered-plus-imaginary
bound in this conjunction is refuted at `q = 3`. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaCenteredFrontierPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q ∧
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBoundConcreteQLinkedLamSelectedAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_centeredFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaCenteredFrontierPackage
        q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  rcases hfront with ⟨_, _, hcorr_int, hcenter, _⟩
  have hinactive :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma
        q :=
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_centeredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBound
      (q := q) hq hcorr_int hcenter
  have hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma
        q :=
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma_of_inactiveBound
      (q := q) hinactive
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_weightedCorrectedMassBound
      (q := q) hweight

theorem
    mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_centeredFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaCenteredFrontierPackage
        q) :
    MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage q := by
  have hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_centeredFrontier_of_two_le
      (q := q) hq hfront
  rcases hfront with ⟨hrealize, hstruct, _, _, hcubic⟩
  exact ⟨hrealize, hquad, hcubic, hstruct⟩

theorem
    smoothedInvarianceClipWitnessQary_of_centeredFrontierPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaCenteredFrontierPackage
        q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_centeredFrontier_of_two_le
        (q := q) hq hfront)
      hζc3

theorem
    exists_qaryInnerVerifierParameters_and_soundness_of_centeredFrontierPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hfront :
      ∀ {q : ℕ} [NeZero q], 2 ≤ q →
        MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaCenteredFrontierPackage
          q) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  exact
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackageFamily
      (R := R) (D := D) G hε hδ labU labV hval hζc3
      (fun {q} _ hq =>
        mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_centeredFrontier_of_two_le
          (q := q) hq (hfront hq))

end

end UniqueGames.ConstantRegime
