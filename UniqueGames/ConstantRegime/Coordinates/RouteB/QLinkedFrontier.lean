import UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedVerifier
import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffVerifier
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffWolffReduction
import UniqueGames.ConstantRegime.Coordinates.Direct.CubicWolffReduction
import UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCube
import UniqueGames.ConstantRegime.Coordinates.Quadratic.Wolff

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedFrontier

Full-parameter sufficient conditions for the concrete explicit-`ζ` `q`-linked
chain.

The conditions quantify over all admissible `γ` and `lam`. The selected-`lam`, fixed-`γ`
signed real-chain comparison is provided separately in
`UniqueGames.ConstantRegime.RealChain.Endgame.SelectedWolffFrontier`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Stronger full-parameter Route B package for the concrete explicit-`zeta` `q`-linked chain. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q ∧
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
    MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q ∧
    MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q ∧
    MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound q ∧
    MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam q

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q := by
  rcases hfront with ⟨_, _, hcorr_int, hV_int, _, hcoeff, hdev⟩
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_baseAbsDeviationCube_and_averagedLabelCoeffCubeBound
      (q := q) hq hcorr_int hV_int hcoeff hdev

theorem mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_honestFrontier
    {q : ℕ} [NeZero q]
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q := by
  rcases hfront with ⟨_, _, _, hV_int, hblock_int, hcoeff, _⟩
  exact
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_averagedLabelCoeffCubeBound
      (q := q) hblock_int hV_int hcoeff

theorem mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma_of_honestFrontier
    {q : ℕ} [NeZero q]
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma q := by
  rcases hfront with ⟨_, _, _, _, _, hcoeff, _⟩
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  simpa using
    hcoeff (mooPaperWolffGamma q) d τ
      (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
      hτ0 hτ1 h hh0 hh1 hmean hinf i

theorem mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_honestFrontier
    {q : ℕ} [NeZero q]
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q := by
  have hcoeffAt :
      MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma q :=
    mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma_of_honestFrontier
      (q := q) hfront
  rcases hfront with ⟨_, _, _, hV_int, hblock_int, _, _⟩
  exact
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_blockIntegrable_and_averagedLabelCoeffCubeBoundAtWolffGamma
      (q := q) hblock_int hV_int hcoeffAt

theorem mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma_of_honestFrontier
    {q : ℕ} [NeZero q]
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma q := by
  rcases hfront with ⟨_, _, _, _, _, _, hdev⟩
  exact
    mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma_of_general
      (q := q) hdev

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q := by
  have hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_honestFrontier_of_two_le
      (q := q) hq hfront
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_general
      (q := q) hquad

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLam_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLam q ρ := by
  rcases hfront with ⟨hrealize, hstruct, hcorr_int, hV_int, hblock_int, hcoeff, hdev⟩
  have hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_baseAbsDeviationCube_and_averagedLabelCoeffCubeBound
      (q := q) hq hcorr_int hV_int hcoeff hdev
  have hcubic :
      MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q :=
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_averagedLabelCoeffCubeBound
      (q := q) hblock_int hV_int hcoeff
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLam_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubic
      (q := q) ρ hρ hrealize hquad hcubic hstruct hζc3

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma q ρ := by
  have hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_honestFrontier_of_two_le
      (q := q) hq hfront
  have hcoeffAt :
      MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma q :=
    mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBoundAtWolffGamma_of_honestFrontier
      (q := q) hfront
  rcases hfront with ⟨hrealize, hstruct, _, hV_int, hblock_int, _, _⟩
  have hcubic :
      MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_blockIntegrable_and_averagedLabelCoeffCubeBoundAtWolffGamma
      (q := q) hblock_int hV_int hcoeffAt
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamAtWolffGamma_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubicAtWolffGamma
      (q := q) ρ hρ hrealize hquad hcubic hstruct hζc3

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ := by
  have hquadAt :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_honestFrontier_of_two_le
      (q := q) hq hfront
  have hquadSelected :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_allLamAtWolffGamma
      (q := q) hquadAt
  have hcubicAt :
      MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_honestFrontier
      (q := q) hfront
  rcases hfront with ⟨hrealize, hstruct, _, _, _, _, _⟩
  have hpack :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage q :=
    ⟨hrealize, hquadSelected, hcubicAt, hstruct⟩
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage
      (q := q) ρ hρ hpack hζc3

theorem smoothedInvarianceClipWitnessQary_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_honestFrontier_of_two_le
        (q := q) ρ hq hρ hfront hζc3)
      hζc3

theorem exists_qaryInnerVerifierParameters_and_soundness_of_honestFrontier
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hfront :
      ∀ {q : ℕ} [NeZero q],
        MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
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
  apply
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackageFamily
      (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ hq
  have hfrontq :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q :=
    hfront (q := q)
  have hquadAt :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_honestFrontier_of_two_le
      (q := q) hq hfrontq
  have hquadSelected :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_allLamAtWolffGamma
      (q := q) hquadAt
  have hcubicAt :
      MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_honestFrontier
      (q := q) hfrontq
  rcases hfrontq with ⟨hrealize, hstruct, _, _, _, _, _⟩
  exact ⟨hrealize, hquadSelected, hcubicAt, hstruct⟩

end

end UniqueGames.ConstantRegime
