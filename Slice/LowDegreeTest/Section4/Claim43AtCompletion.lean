import Slice.LowDegreeTest.Section4.IntersectionInverse
import Slice.LowDegreeTest.Section4.Claim43

/-!
# Claim 4.3 at a common completion

Claim 4.3 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean
Slices* (ECCC TR26-152), restated pointwise: for adjacent matchings with close local
polynomials, the two local values agree at any slice point that both matchings complete to
(`claim43_matchingAdjacent_at_completion`).
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- Claim 4.3 at a common completion: under the hypotheses of `claim43_matchingAdjacent`, if
`matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂`, then `p₁` at `(x, b₁)` equals `p₂` at
`(x, b₂)` for every `x`. -/
theorem claim43_matchingAdjacent_at_completion
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p₁ p₂ : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d)
    (δ : ℚ)
    (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror₁ :
      ((matchingErrorSet M₁ f p₁).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (herror₂ :
      ((matchingErrorSet M₂ f p₂).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (b₁ b₂ : BooleanCube n₀)
    (hcomp : matchingCompletion M₁ b₁ = matchingCompletion M₂ b₂)
    (x : BooleanCube n₁) :
    GroupPolynomial.eval p₁ matchingCoordinate (x, b₁) =
      GroupPolynomial.eval p₂ matchingCoordinate (x, b₂) := by
  obtain ⟨z, hz₁, hz₂⟩ :=
    matchingCrossing_exists_commonCube_of_completion_eq hn hadj h hcard
      b₁ b₂ hcomp
  have heval := claim43_matchingAdjacent hn hd hnd hadj h hcard f p₁ p₂
    hp₁ hp₂ δ hδ herror₁ herror₂ x z
  rw [hz₁, hz₂] at heval
  exact heval

end Slice.LowDegreeTest
