import Slice.LowDegreeTest.Matching.CrossingPullback

/-!
# Agreement on the common cube of two crossing matchings

If the pulled-back local polynomials of two crossing matchings disagree on fewer than
`2^(n₁ + (n₀ - 1) - d)` points of the common cube, they agree everywhere on it
(`matchingCrossing_eq_on_commonCube_of_disagreement_card_lt`), by the uniqueness bound for
cube polynomials.
-/

namespace Slice.LowDegreeTest

/-- Let `1 ≤ d`. If the flattened pullbacks of degree-`d` polynomials `p₁` and `p₂` to the common
cube of two crossing adjacent matchings disagree on fewer than `2^(n₁ + (n₀ - 1) - d)` points,
then `p₁` at
`(x, matchingCrossingCube₁ z)` equals `p₂` at `(x, matchingCrossingCube₂ z)` for all `x`, `z`. -/
theorem matchingCrossing_eq_on_commonCube_of_disagreement_card_lt
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcommon : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p₁ p₂ : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d)
    (hcard :
      (cubeDisagreement
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₁ hn h hcommon p₁))
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₂ hn h hcommon p₂))).card <
        2 ^ (n₁ + (n₀ - 1) - d)) :
    ∀ x : BooleanCube n₁, ∀ z : BooleanCube (n₀ - 1),
      GroupPolynomial.eval p₁ matchingCoordinate
          (x, matchingCrossingCube₁ hn h hcommon z) =
        GroupPolynomial.eval p₂ matchingCoordinate
          (x, matchingCrossingCube₂ hn h hcommon z) := by
  have hp₁pull := hasDegreeAtMost_matchingCrossingPullbackPolynomial₁
    hn h hcommon p₁ hp₁
  have hp₂pull := hasDegreeAtMost_matchingCrossingPullbackPolynomial₂
    hn h hcommon p₂ hp₂
  have hp₁flat := hasDegreeAtMost_groupPolynomialMap
    (finSumFinEquiv (m := n₁) (n := n₀ - 1))
    (matchingCrossingPullbackPolynomial₁ hn h hcommon p₁) d hp₁pull
  have hp₂flat := hasDegreeAtMost_groupPolynomialMap
    (finSumFinEquiv (m := n₁) (n := n₀ - 1))
    (matchingCrossingPullbackPolynomial₂ hn h hcommon p₂) d hp₂pull
  have heq := cube_eq_of_disagreement_card_lt hd
    (flattenGroupPolynomial
      (matchingCrossingPullbackPolynomial₁ hn h hcommon p₁))
    (flattenGroupPolynomial
      (matchingCrossingPullbackPolynomial₂ hn h hcommon p₂))
    hp₁flat hp₂flat hcard
  intro x z
  have heq' := heq (flattenBooleanCube x z)
  rw [eval_flattenGroupPolynomial, eval_flattenGroupPolynomial] at heq'
  rw [← eval_matchingCrossingPullbackPolynomial₁ hn hadj h hcommon p₁ x z,
    ← eval_matchingCrossingPullbackPolynomial₂ hn hadj h hcommon p₂ x z]
  exact heq'

end Slice.LowDegreeTest
