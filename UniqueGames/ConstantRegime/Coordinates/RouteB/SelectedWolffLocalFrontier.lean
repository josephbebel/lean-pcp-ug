import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Conditional
import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffFrontier

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffLocalFrontier

Historical stronger selected-`lam`, fixed-`γ = mooPaperWolffGamma q` Route B frontier through the
selected full local Gaussian-poly cube theorem.

The off-coordinate obstruction prevents this local Gaussian-poly bound from serving as the
quadratic mainline. This file retains a conditional implication from that stronger bound to
the selected endgame; it does not supply the bound.

The archival chain consists of:

* selected local Gaussian-poly cube theorem;
* conditional reduction to the inactive base cube theorem;
* direct Hölder reduction with the already-closed recursive active moment package from the cubic
  side.

This file packages that exact route into the selected-`lam` Wolff-`γ` endgame.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Historical stronger selected-`lam`, fixed-`γ` local-frontier package. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaLocalFrontierPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q ∧
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
    MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q ∧
    MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q

theorem
    mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_localFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaLocalFrontierPackage
        q) :
    MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage
      q := by
  rcases hfront with ⟨hrealize, hstruct, hcorr_int, hV_int, hlocal, hcubic⟩
  have hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_gaussianPolyAbsDeviationCubeSelectedAtWolffGamma_and_recursiveCombinedActiveMomentAtWolffGamma
      (q := q) hq hcorr_int hV_int hlocal
  exact ⟨hrealize, hstruct, hquad, hcubic⟩

theorem
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_localFrontierPackage
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaLocalFrontierPackage
        q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ := by
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_exactFrontierPackage
      (q := q) ρ hρ
      (mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_localFrontier_of_two_le
        (q := q) hq hfront)
      hζc3

theorem
    smoothedInvarianceClipWitnessQary_of_localFrontierPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaLocalFrontierPackage
        q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_exactFrontierPackage_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_localFrontier_of_two_le
        (q := q) hq hfront)
      hζc3

theorem
    exists_qaryInnerVerifierParameters_and_soundness_of_localFrontierPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hfront :
      ∀ {q : ℕ} [NeZero q], 2 ≤ q →
        MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaLocalFrontierPackage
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
    exists_qaryInnerVerifierParameters_and_soundness_of_exactFrontierPackageFamily
      (R := R) (D := D) G hε hδ labU labV hval hζc3
      (fun {q} _ hq =>
        mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_localFrontier_of_two_le
          (q := q) hq (hfront hq))

end

end UniqueGames.ConstantRegime
