import UniqueGames.ConstantRegime.InfluenceList.EdgeLocal.PaddedSoundness
import UniqueGames.ConstantRegime.InfluenceList.Projection.LabelCoverNativeUG

/-!
# Native Unique Game endpoint for edge-local padded projection soundness

`ProjectionPaddedEdgeLocalSoundness` proves the folded proof-family value
bound.  This file exposes the same bound for the native folded-query Unique
Game labels, so the final route no longer needs the obsolete
block-to-individual influence comparison.
-/

namespace Invariance
section
open Invariance.Mossel

open UniqueGames.ConstantRegime
open Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

section
open UniqueGames UniqueGames.ProjectionOuter UniqueGames

variable {RL N D : ℕ} [NeZero RL] (G : ProjectionOuter RL (N + 1) D)

/--
Native folded-query Unique Game soundness from the common-padded
product-overlap theorem using edge-local block lists.

This is the public native-UG version of the edge-local endpoint: the hypotheses
are degree bounds, rectangular list soundness, and the local padded projection
MIST/product-overlap analytic input.  It does not mention individual Fourier
influence comparisons.
-/
theorem _root_.UniqueGames.ProjectionOuter.exists_nativeFoldedProjectionUG_value_le_of_uniformProductOverlap_edgeLocal_listSound
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMistCorrelationBound q D ρ)
        r) :
    ∃ Lblock : ℕ, ∃ Θ : ℝ, 0 < Θ ∧
      ∀ {ΔL ΔR NU NV : ℕ},
        G.EdgeDegreeBounds ΔL ΔR →
        G.ListSound NU NV ν →
        (ΔL : ℝ) * (D : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NU : ℝ) →
        (ΔR : ℝ) *
            (commonPaddedAnswerBlockBudget q Lblock / Θ) ≤ (NV : ℝ) →
        qaryGaussianBenchmark q r + η ≤ 1 →
        ∀ ℓ : G.NativeFoldedVertex q → LongCodeValue q,
          (G.nativeFoldedProjectionUG
              (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  rcases G.exists_foldedProjectionInnerValue_le_of_uniformProductOverlap_edgeLocal_listSound
      hρ0 hρ1 hη Hprod with
    ⟨Lblock, Θ, hΘ, hsound⟩
  refine ⟨Lblock, Θ, hΘ, ?_⟩
  intro ΔL ΔR NU NV Hdeg hListSound hNU hNV hτ_le_one ℓ
  let F := G.nativeFoldedUGLabelingToProofFamily (q := q) ℓ
  calc
    (G.nativeFoldedProjectionUG
        (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩).val ℓ
        =
      G.foldedProjectionInnerValue (q := q) ρ F := by
        exact G.nativeFoldedProjectionUG_value_eq_foldedProjectionInnerValue
          (q := q) (ρ := ρ) ⟨hρ0, le_of_lt hρ1⟩ ℓ
    _ ≤
      (qaryGaussianBenchmark q r + η) +
        (1 - (qaryGaussianBenchmark q r + η)) * ν :=
        hsound Hdeg hListSound hNU hNV hτ_le_one F

end

end

end
end Invariance
