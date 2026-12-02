import UniqueGames.ConstantRegime.Coordinates.RouteB.SmallLamWitness
import UniqueGames.ConstantRegime.Coordinates.Inactive.Boundary

/-!
# UniqueGames.ConstantRegime.Coordinates.RouteB.SmallLamBoundaryWitness

Conditional Route B witness construction in the small-`lam` regime from the inactive-slice
weighted boundary-mass bound and the stated increment, cubic, and structural hypotheses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Direct Route B hypotheses at the concrete explicit-`zeta` derivative scale in the
small-`lam` regime, including the weighted boundary-mass bound. -/
def MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaBoundaryMassConcreteSmallLamPackage
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q ∧
    MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam q ∧
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q ∧
    MooUniformQaryPaperCoordinateConcreteStructuralApprox q

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect_of_boundaryMassInactiveBound
    {q : ℕ} [NeZero q]
    (hboundary :
      MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect q := by
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect_of_weightedCorrectedMassBound
      (mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteSmallLamDirect_of_inactiveBound
        (mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteSmallLam_of_boundaryMass
          hboundary))

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteSmallLam_of_concreteIncrementExistence_of_boundaryMassConcrete_combinedCubic
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistenceDirect q)
    (hboundary :
      MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q)
    (hstruct : MooUniformQaryPaperCoordinateConcreteStructuralApprox q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteSmallLam q ρ := by
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteSmallLam_of_concreteIncrementExistence_of_explicitZetaQuadraticGapConcrete_combinedCubic
      (q := q) ρ hρ hrealize
      (mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect_of_boundaryMassInactiveBound
        hboundary)
      hcubic hstruct hζc3

theorem mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteSmallLam_of_concreteDirectExplicitZetaBoundaryMassConcreteSmallLamPackage
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hpack :
      MooUniformQaryPaperCoordinateConcreteDirectExplicitZetaBoundaryMassConcreteSmallLamPackage q)
    (hζc3 : MooExplicitZetaC3Bound) :
    MooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteSmallLam q ρ := by
  rcases hpack with ⟨hrealize, hboundary, hcubic, hstruct⟩
  exact
    mooUniformQaryExplicitZetaCanonicalWitnessFamilyConcreteSmallLam_of_concreteIncrementExistence_of_boundaryMassConcrete_combinedCubic
      (q := q) ρ hρ hrealize hboundary hcubic hstruct hζc3

end

end UniqueGames.ConstantRegime
