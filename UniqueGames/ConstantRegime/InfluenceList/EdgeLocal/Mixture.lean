import UniqueGames.ConstantRegime.InfluenceList.EdgeLocal.NativeUG
import Invariance.Mossel.LongCode.PaddedProjection.MixtureOverlap

/-!
# Edge-local projection soundness with the mixture correlation parameter

This is the parameter-sharp public surface for the edge-local projection route:
the local product-overlap analytic input is instantiated with the projection
fiber mixture maximal-correlation bound `sqrt (1 - (1 - ρ)^D)`, rather than the
older atom/Cheeger bound.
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

variable {RL N D : ℕ} (G : ProjectionOuter RL (N + 1) D)

/--
Folded projection soundness from edge-local block lists and the mixture
maximal-correlation product-overlap analytic input.
-/
theorem _root_.UniqueGames.ProjectionOuter.exists_foldedProjectionInnerValue_le_of_uniformProductOverlap_mixture_edgeLocal_listSound
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMixtureCorrelationBound D ρ)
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
        ∀ F : G.FoldedProofFamily q,
          G.foldedProjectionInnerValue (q := q) ρ F
            ≤
          (qaryGaussianBenchmark q r + η) +
            (1 - (qaryGaussianBenchmark q r + η)) * ν := by
  exact
    G.exists_foldedProjectionInnerValue_le_of_commonPaddedProductOverlap_edgeLocal_listSound
      hρ0 hρ1 hη
      (Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapUpperBound_of_uniformAtomMixtureCorrelation
        Hprod)

variable [NeZero RL]

/--
Native folded-query Unique Game soundness from edge-local block lists and the
mixture maximal-correlation product-overlap analytic input.
-/
theorem _root_.UniqueGames.ProjectionOuter.exists_nativeFoldedProjectionUG_value_le_of_uniformProductOverlap_mixture_edgeLocal_listSound
    {q : ℕ} [NeZero q] {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η)
    (Hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q D ρ)
        (projectionBlockMixtureCorrelationBound D ρ)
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
  rcases G.exists_foldedProjectionInnerValue_le_of_uniformProductOverlap_mixture_edgeLocal_listSound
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
