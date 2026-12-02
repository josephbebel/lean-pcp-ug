import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Weighted
import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffFrontier

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffWeightedFrontier

Historical stronger selected-`lam`, fixed-`γ = mooPaperWolffGamma q` Route B route through the
weighted corrected-mass inactive theorem.

The pointwise weighted corrected-mass bridge is false. The current selected-`lam` proof uses
the signed real-chain route in
`UniqueGames/ConstantRegime/RealChain/Endgame/SelectedWolffFrontier.lean`.

This file retains the archival conditional implication from the stronger weighted inactive
bound to the exact selected verifier package. It assumes that bound rather than proving it.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Historical stronger selected-`lam`, fixed-`γ` weighted-frontier package. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaWeightedFrontierPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q ∧
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q

theorem
    mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_weightedFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaWeightedFrontierPackage
        q) :
    MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage
      q := by
  let _ := hq
  rcases hfront with ⟨hrealize, hstruct, hweightInactive, hcubic⟩
  have hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma_of_inactiveBound
      (q := q) hweightInactive
  have hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_weightedCorrectedMassBound
      (q := q) hweight
  exact ⟨hrealize, hstruct, hquad, hcubic⟩

theorem
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_weightedFrontierPackage
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaWeightedFrontierPackage
        q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ := by
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_exactFrontierPackage
      (q := q) ρ hρ
      (mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_weightedFrontier_of_two_le
        (q := q) hq hfront)
      hζc3

theorem
    smoothedInvarianceClipWitnessQary_of_weightedFrontierPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaWeightedFrontierPackage
        q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_exactFrontierPackage_of_two_le
      (q := q) ρ hq hρ
      (mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_weightedFrontier_of_two_le
        (q := q) hq hfront)
      hζc3

theorem
    exists_qaryInnerVerifierParameters_and_soundness_of_weightedFrontierPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hfront :
      ∀ {q : ℕ} [NeZero q], 2 ≤ q →
        MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaWeightedFrontierPackage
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
        mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_weightedFrontier_of_two_le
          (q := q) hq (hfront hq))

end

end UniqueGames.ConstantRegime
