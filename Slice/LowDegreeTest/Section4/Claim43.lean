import Slice.LowDegreeTest.Section4.DistanceBound

/-!
# Claim 4.3: pairwise consistency for adjacent matchings

Claim 4.3 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean
Slices* (ECCC TR26-152). Let `M₁`, `M₂` be adjacent perfect matchings (differing in exactly two
edges) and `p₁`, `p₂` degree-`d` local polynomials whose errors against the matching
restrictions of `f` are at most `δ ≤ 2^(-(d+3))`. Then `p₁` and `p₂` agree at corresponding
points of the common cube of the two matchings (`claim43_matchingAdjacent`).
-/

namespace Slice.LowDegreeTest

/-- Claim 4.3. Let `M₁`, `M₂` be adjacent perfect matchings with a crossing and `n₀ - 2` common
edges, `1 ≤ d`, `d + 1 ≤ n₀`, and let `p₁`, `p₂` be degree-`d` polynomials each disagreeing with
the corresponding matching restriction of `f` on at most `δ * 2^(n₁ + n₀)` points, where
`δ ≤ (1 / 2) ^ (d + 3)`. Then for every `x` and every `z ∈ {0,1}^(n₀-1)`, `p₁` at
`(x, matchingCrossingCube₁ z)` equals `p₂` at `(x, matchingCrossingCube₂ z)`. The proof bounds
the disagreement on the common cube and applies
`matchingCrossing_eq_on_commonCube_of_disagreement_card_lt`. -/
theorem claim43_matchingAdjacent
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
        δ * (2 : ℚ) ^ (n₁ + n₀)) :
    ∀ x : BooleanCube n₁, ∀ z : BooleanCube (n₀ - 1),
      GroupPolynomial.eval p₁ matchingCoordinate
          (x, matchingCrossingCube₁ hn h hcard z) =
        GroupPolynomial.eval p₂ matchingCoordinate
          (x, matchingCrossingCube₂ hn h hcard z) := by
  have hdisagreement := matchingCrossing_disagreement_card_lt_of_error_fraction_le
    hn hnd hadj h hcard f p₁ p₂ δ hδ herror₁ herror₂
  exact matchingCrossing_eq_on_commonCube_of_disagreement_card_lt
    hn hd hadj h hcard p₁ p₂ hp₁ hp₂ hdisagreement

end Slice.LowDegreeTest
