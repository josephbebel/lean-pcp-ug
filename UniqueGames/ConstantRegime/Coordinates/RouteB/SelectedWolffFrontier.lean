import UniqueGames.ConstantRegime.Coordinates.RouteB.QLinkedFrontier
import UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffVerifier
import UniqueGames.ConstantRegime.RealChain.Endgame.SelectedWolffFrontier

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SelectedWolffFrontier

Exact fixed-`γ`, selected-`lam` Route B verifier packaging.

The signed real-chain route in
`UniqueGames/ConstantRegime/RealChain/Endgame/SelectedWolffFrontier.lean` yields the
single-swap block theorem. This file retains the stronger coordinate package for the
archival verifier-facing route and proves that the all-`γ` / all-`lam` coordinate
package implies it. The verifier consequences below take that stronger package as an input.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Exact fixed-`γ`, selected-`lam` concrete Route B endgame package. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q ∧
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q

theorem
    mooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage_of_honestFrontier_of_two_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hfront :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamHonestFrontierPackage q) :
    MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage q := by
  have hquadAt :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_honestFrontier_of_two_le
      (q := q) hq hfront
  have hquadSelected :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_allLamAtWolffGamma
      (q := q) hquadAt
  have hcubic :
      MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma q :=
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirectAtWolffGamma_of_honestFrontier
      (q := q) hfront
  rcases hfront with ⟨hrealize, hstruct, _, _, _, _, _⟩
  exact ⟨hrealize, hstruct, hquadSelected, hcubic⟩

theorem
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_exactFrontierPackage
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma q ρ := by
  rcases hpack with ⟨hrealize, hstruct, hquad, hcubic⟩
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcreteSelected_combinedCubicAtWolffGamma
      (q := q) ρ hρ hrealize hquad hcubic hstruct hζc3

theorem
    smoothedInvarianceClipWitnessQary_of_exactFrontierPackage_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpack :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    SmoothedInvarianceClipWitnessQary q ρ := by
  exact
    smoothedInvarianceClipWitnessQary_of_concreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaPackage_of_two_le
      (q := q) ρ hq hρ
      (by
        rcases hpack with ⟨hrealize, hstruct, hquad, hcubic⟩
        exact ⟨hrealize, hquad, hcubic, hstruct⟩)
      hζc3

theorem
    exists_qaryInnerVerifierParameters_and_soundness_of_exactFrontierPackageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hpack :
      ∀ {q : ℕ} [NeZero q], 2 ≤ q →
        MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaConcreteQLinkedLamSelectedLamWolffGammaExactFrontierPackage q) :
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
    exists_qaryInnerVerifierParameters_and_soundness_of_concreteDirectExplicitZetaCanonicalFamilyConcreteQLinkedLamSelectedAtWolffGamma
      (R := R) (D := D) G hε hδ labU labV hval hζc3
  intro q _ ρ hq hρ0 hρ1
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteQLinkedLamSelectedAtWolffGamma_of_exactFrontierPackage
      (q := q) ρ ⟨hρ0, hρ1⟩ (hpack hq) hζc3
end

end UniqueGames.ConstantRegime
