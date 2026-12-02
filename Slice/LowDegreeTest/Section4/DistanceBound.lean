import Slice.LowDegreeTest.Section4.ErrorUnion

/-!
# Few disagreements on the common cube

If both local polynomials of two crossing matchings have error at most
`δ ≤ 2^(-(d+3))` on their matching restrictions of `f`, then their pull-backs disagree on
fewer than `2^(n₁ + (n₀ - 1) - d)` points of the common cube
(`matchingCrossing_disagreement_card_lt_of_error_fraction_le`). This is the counting step in
the proof of Claim 4.3.
-/

namespace Slice.LowDegreeTest

/-- For crossing adjacent matchings with `n₀ - 2` common edges and `d + 1 ≤ n₀`, if `p₁` and `p₂`
each disagree with the matching restriction of `f` on at most `δ * 2^(n₁ + n₀)` points, where
`δ ≤ (1 / 2) ^ (d + 3)`, then their flattened pullbacks to the common cube disagree on fewer
than `2^(n₁ + (n₀ - 1) - d)` points. -/
theorem matchingCrossing_disagreement_card_lt_of_error_fraction_le
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hnd : d + 1 ≤ n₀)
    {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p₁ p₂ : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (δ : ℚ)
    (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror₁ :
      ((matchingErrorSet M₁ f p₁).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (herror₂ :
      ((matchingErrorSet M₂ f p₂).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀)) :
    (cubeDisagreement
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₁ hn h hcard p₁))
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₂ hn h hcard p₂))).card <
      2 ^ (n₁ + (n₀ - 1) - d) := by
  have hcard_le := card_matchingCrossing_cubeDisagreement_le_error_sum
    hn hadj h hcard f p₁ p₂
  have hcard_le_q :
      ((cubeDisagreement
          (flattenGroupPolynomial
            (matchingCrossingPullbackPolynomial₁ hn h hcard p₁))
          (flattenGroupPolynomial
            (matchingCrossingPullbackPolynomial₂ hn h hcard p₂))).card : ℚ) ≤
        (matchingErrorSet M₁ f p₁).card +
          (matchingErrorSet M₂ f p₂).card := by
    exact_mod_cast hcard_le
  have herror_sum :
      ((matchingErrorSet M₁ f p₁).card : ℚ) +
          (matchingErrorSet M₂ f p₂).card ≤
        2 * δ * (2 : ℚ) ^ (n₁ + n₀) := by
    calc
      _ ≤ δ * (2 : ℚ) ^ (n₁ + n₀) +
          δ * (2 : ℚ) ^ (n₁ + n₀) := add_le_add herror₁ herror₂
      _ = 2 * δ * (2 : ℚ) ^ (n₁ + n₀) := by ring
  have hexp : n₁ + n₀ = (n₁ + (n₀ - 1) - d) + d + 1 := by omega
  have hpower :
      (2 : ℚ) * ((1 / 2 : ℚ) ^ (d + 3)) *
    (2 : ℚ) ^ (n₁ + n₀) =
        (1 / 2 : ℚ) * (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by
    rw [hexp, pow_add, pow_add]
    rw [pow_add]
    norm_num [pow_succ]
    have hpow : ((1 / 2 : ℚ) ^ d) * (2 : ℚ) ^ d = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      2 * ((1 / 2 : ℚ) ^ d * (1 / 8)) *
          ((2 : ℚ) ^ (n₁ + (n₀ - 1) - d) * (2 : ℚ) ^ d * 2) =
        (((1 / 2 : ℚ) ^ d) * (2 : ℚ) ^ d) *
          ((1 / 2 : ℚ) * (2 : ℚ) ^ (n₁ + (n₀ - 1) - d)) := by ring
      _ = (1 / 2 : ℚ) *
          (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by rw [hpow]; ring
  have hstrict :
      2 * δ * (2 : ℚ) ^ (n₁ + n₀) <
        (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by
    calc
      2 * δ * (2 : ℚ) ^ (n₁ + n₀) ≤
          2 * ((1 / 2 : ℚ) ^ (d + 3)) *
            (2 : ℚ) ^ (n₁ + n₀) := by
        gcongr
      _ = (1 / 2 : ℚ) *
          (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := hpower
      _ < (2 : ℚ) ^ (n₁ + (n₀ - 1) - d) := by
        have hpowpos : (0 : ℚ) < 2 ^ (n₁ + (n₀ - 1) - d) := by positivity
        nlinarith
  have hstrict' := hcard_le_q.trans_lt (herror_sum.trans_lt hstrict)
  exact_mod_cast hstrict'

end Slice.LowDegreeTest
