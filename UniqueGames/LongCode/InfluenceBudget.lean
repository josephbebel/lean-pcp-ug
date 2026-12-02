import UniqueGames.LongCode.Influence
import UniqueGames.LongCode.InfluenceLists

/-!
# Influence budget for long-code fibers

Influence-cardinality bounds for folded `q`-ary long-code fibers.

For a partition family `h a` (nonnegative, summing to `1`, each of mean `1/q`), at most
`L · (1 - 1/q) / τ` coordinates have degree-`≤ L` influence at least `τ` on some fiber
(`longCodeCandidateSet_card_le_of_partition`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- For a family `h a`, `a ∈ ZMod q`, of nonnegative functions summing to `1` pointwise, each
with mean `1/q`, and `τ > 0`, at most `L · (1 - 1/q) / τ` coordinates have degree-`≤ L`
influence at least `τ` on some `h a`. The proof bounds the total low-degree influence of each
`h a` by `L` times its variance and the total variance by `1 - 1/q`. -/
theorem longCodeCandidateSet_card_le_of_partition
    {q R : ℕ} [NeZero q]
    (L : ℕ) {h : LongCodeValue q → LongCodeRealFunc q R}
    (τ : ℝ)
    (hτ : 0 < τ)
    (hnonneg : ∀ a x, 0 ≤ h a x)
    (hsum : ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1)
    (havg : ∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q) :
    ((longCodeCandidateSet
        (q := q) (R := R)
        (fun i a => longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i) τ).card : ℝ)
      ≤
    ((L : ℝ) * (1 - 1 / q)) / τ := by
  apply longCodeCandidateSet_card_le_of_totalInfluence_le
    (q := q) (R := R)
    (Inf := fun i a => longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i)
    (τ := τ) (T := (L : ℝ) * (1 - 1 / q))
    hτ
  · intro i a
    unfold longCodeLowDegreeInfluence
    exact Finset.sum_nonneg (fun α hα => Complex.normSq_nonneg _)
  · calc
      ∑ i : Fin R, ∑ a : LongCodeValue q,
        longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i
        =
      ∑ a : LongCodeValue q, ∑ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i := by
          rw [Finset.sum_comm]
      _ ≤ ∑ a : LongCodeValue q, (L : ℝ) * longCodeVariance (h a) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            exact sum_longCodeLowDegreeInfluence_le (q := q) (R := R) L (h a)
      _ ≤ (L : ℝ) * (1 - 1 / q) := by
            have hL_nonneg : 0 ≤ (L : ℝ) := by positivity
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (sum_longCodeVariance_le_one_sub_inv (q := q) (R := R) hnonneg hsum havg)
              hL_nonneg

end

end
end UniqueGames
