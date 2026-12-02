import Grassmann.BilinearForms.MainTheorem
import Grassmann.BilinearForms.RankOne.Walk

/-!
# Robust inverse theorem for the rank-one matrix walk

This file proves the endpoint inverse theorem for the rank-one matrix walk `T ↦ T + b cᵀ`
(Corollary 1.4 of "Dimension-Free Stability of Boolean Degree One on Binary Bilinear Forms
Graphs"). A balanced sign function whose equality acceptance is close to `3/4` has small
high-rank Fourier tail, so the stability theorem `robustGeneralizedCross` gives a nearby
generalized cross.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Corollary 1.4 of the stability paper (endpoint inverse theorem), in the form: for fixed
`p ≥ 1` and `delta > 0` there is `eta > 0` such that for every column width `q`, every balanced
sign function `g` on `F₂^{p×q}` whose rank-one-walk acceptance is at least `3/4 - eta` has
normalized Hamming distance less than `delta` from some generalized cross. -/
theorem robustGeneralizedCross_of_rankOneMatrixWalkAcceptance
    (p : ℕ) (hp : 1 ≤ p) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        Probability.avg (fun T ↦ (g T : ℝ)) = 0 →
        3 / 4 - eta ≤ rankOneMatrixWalkAcceptance g →
          ∃ G : Cross p q, hammingDistance g (fun T ↦ G T) < delta := by
  obtain ⟨threshold, hthreshold, hrobust⟩ :=
    robustGeneralizedCross p hp delta hdelta
  let eta := threshold / 16
  have heta : 0 < eta := by
    dsimp [eta]
    positivity
  refine ⟨eta, heta, ?_⟩
  intro q g hbalanced hacceptance
  have hacceptanceUpper :=
    rankOneMatrixWalkAcceptance_le_three_quarters_sub_eighth_highRankTail
      g hbalanced
  have htail : highRankTail (fun T ↦ (g T : ℝ)) < threshold := by
    dsimp [eta] at hacceptance
    nlinarith
  exact hrobust q g htail

end
end Grassmann.BilinearForms
