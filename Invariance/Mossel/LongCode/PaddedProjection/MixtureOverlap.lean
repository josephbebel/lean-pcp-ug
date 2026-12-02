import Invariance.Mossel.LongCode.PaddedProjection.AnalyticOverlap
import Invariance.Mossel.LongCode.ProjectionBlock.MixtureCorrelation

/-!
# Product-overlap hypothesis for padded projection blocks with the mixture correlation bound

Every block of the common-padded projection source has maximal correlation at most

`sqrt (1 - (1 - ρ)^D)`

(`projectionFiberCommonPaddedPXY_mixture_maxCorrelationAtMost`), a bound that does not depend on
the alphabet size. Consequently the uniform product-overlap Majority-Is-Stablest (MIST) hypothesis
at this correlation bound, together with the uniform atom lower bound, implies
`CommonPaddedProductOverlapUpperBound`.
-/

namespace Invariance.Mossel


open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

/--
Every block of a common-padded projection source with fibers of size at most `D` has maximal
correlation at most `projectionBlockMixtureCorrelationBound D ρ = sqrt (1 - (1 - ρ)^D)`.
-/
theorem projectionFiberCommonPaddedPXY_mixture_maxCorrelationAtMost
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (i : ℕ) :
    maxCorrelationAtMost
      (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
        q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult i)
      (projectionBlockMixtureCorrelationBound D ρ) := by
  classical
  let m := ProjectionPaddedProductOverlap.projectionFiberSizeSeq π i
  have hmD : m ≤ D :=
    ProjectionPaddedProductOverlap.projectionFiberSizeSeq_le π hmult i
  simpa [ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY, m] using
    projectionBlock_commonSquarePad_maxCorrelationAtMost_mixture
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD

end FiniteProbabilityMass

namespace ProjectionPaddedNoCommonEndpoint

/--
`UniformProductOverlapUpperBoundFromAtomCorrelation`, at the uniform atom lower bound of the
common-padded projection blocks and the mixture correlation bound `sqrt (1 - (1 - ρ)^D)`, implies
`CommonPaddedProductOverlapUpperBound q D ρ r`.
-/
theorem commonPaddedProductOverlapUpperBound_of_uniformAtomMixtureCorrelation
    {q D : ℕ} [NeZero q] {ρ r : ℝ}
    (H :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (FiniteProbabilityMass.projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (FiniteProbabilityMass.projectionBlockMixtureCorrelationBound D ρ)
        r) :
    CommonPaddedProductOverlapUpperBound q D ρ r := by
  constructor
  intro ε hε
  ·
    rcases H.bound hε with ⟨Lblock, κ, hκ_pos, Hbound⟩
    refine ⟨Lblock, κ, hκ_pos, ?_⟩
    intro RL N hρ0 hρ1 π hmult f g hfg hoverlap
    let PXY :
        ℕ → FiniteProbabilityMass (CommonPaddedLeft q D × CommonPaddedRight q D) :=
      ProjectionPaddedNoCommonEndpoint.commonPaddedPXY
        q D ρ hρ0 hρ1 π hmult
    let EX :
        ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (CompleteFiniteOrthonormalEnsemble.paperLeftMarginalSeq PXY i)
            (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
      ProjectionPaddedNoCommonEndpoint.commonPaddedLeftBasisSeq
        (q := q) (D := D) (ρ := ρ) (RL := RL) (N := N)
        hρ0 hρ1 π hmult
    let EY :
        ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq PXY i)
            (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
      ProjectionPaddedNoCommonEndpoint.commonPaddedRightBasisSeq
        (q := q) (D := D) (ρ := ρ) (RL := RL) (N := N)
        hρ0 hρ1 π hmult
    have hatom : ∀ i : ℕ,
        FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i)
          (FiniteProbabilityMass.projectionBlockCommonSquarePadUniformAtomLower q D ρ) := by
      intro i
      exact FiniteProbabilityMass.projectionFiberCommonPaddedPXY_uniformAtomLower
        (q := q) (RL := RL) (N := N) (D := D) hρ0 hρ1 π hmult i
    have hcorr : ∀ i : ℕ,
        FiniteProbabilityMass.maxCorrelationAtMost (PXY i)
          (FiniteProbabilityMass.projectionBlockMixtureCorrelationBound D ρ) := by
      intro i
      exact FiniteProbabilityMass.projectionFiberCommonPaddedPXY_mixture_maxCorrelationAtMost
        (q := q) (RL := RL) (N := N) (D := D) hρ0 hρ1 π hmult i
    change
      CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap
        PXY EX EY N Lblock f g ≤ κ at hoverlap
    change
      FiniteProbabilityMass.pairAvg
          (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N) f g
        ≤
      stabThrMax₂ r
        ((FiniteProbabilityMass.marginalLeft
          (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg f)
        ((FiniteProbabilityMass.marginalRight
          (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource PXY N)).avg g) + ε
    have Hsource := Hbound PXY EX EY hatom hcorr N f g
    exact Hsource hfg hoverlap

end ProjectionPaddedNoCommonEndpoint

end

end Invariance.Mossel
