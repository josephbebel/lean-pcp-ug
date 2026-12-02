import Slice.Walk
import Slice.Basic
import Slice.Fiber.Count
import Slice.Card

/-!
# Mean of an indicator by fibers

`mean_indicator_via_fibers` writes the mean of `1_U` on `Slice n m` in terms of the fiber counts
`fiberCount U F`, using `∑_F fiberCount U F = |U| · m` and the binomial identity
`|Slice n (m-1)| · (n - (m-1)) = m · |Slice n m|`.
-/

namespace Slice

variable [DecidableEq (Fin n)]
/-- The mean of `1_U` on `Slice n m` equals `∑_F fiberCount hm U F` divided by
`|Slice n (m-1)| · (n - (m - 1))`, the total number of pairs (fiber base, fiber choice). -/
lemma mean_indicator_via_fibers (hm : 0 < m) (U : Finset (Slice n m)) :
    mean (indicator U)
      =
        (∑ F : Slice n (m - 1), (fiberCount hm U F : ℝ)) /
          (Fintype.card (Slice n (m - 1)) *
            ((Fintype.card (Fin n) - (m - 1)) : ℝ)) := by
  classical
  unfold mean Probability.avg indicator
  -- The numerator `∑_S 1_U(S)` is `|U|`.
  conv_lhs => arg 1; rw [Finset.sum_ite_mem]; simp

  have fiber_sum : (∑ F : Slice n (m - 1), (fiberCount hm U F : ℝ)) = (U.card * m : ℝ) := by
    have h := sum_fiberCount hm U
    norm_cast

  rw [fiber_sum, Fintype.card_fin]

  -- It remains to show `|U| / |Slice n m| = |U| m / (|Slice n (m-1)| (n - (m-1)))`, which is
  -- the binomial identity `|Slice n (m-1)| · (n - (m-1)) = m · |Slice n m|`.

  have binom_id := slice_card_mul_identity (n := n) hm

  have binom_real : (m : ℝ) * (Fintype.card (Slice n m)) =
                    ((Fintype.card (Slice n (m - 1))) : ℝ) * (↑n - (↑m - 1)) := by
    have hr1 : (↑m : ℝ) - 1 = ↑(m - 1) := by
      have : 1 ≤ m := hm
      rw [← Nat.cast_one, ← Nat.cast_sub this]
    rw [hr1]
    have := congrArg (Nat.cast (R := ℝ)) binom_id
    push_cast at this ⊢
    by_cases h : m - 1 ≤ n
    · convert this.symm using 2
      exact (Nat.cast_sub h).symm
    · -- Degenerate case `n < m - 1`: both slices are empty.
      push Not at h
      have isEmpty : IsEmpty (Slice n (m - 1)) := by
        constructor
        intro S
        have hcard : S.val.card = m - 1 := S.2
        have hbound : S.val.card ≤ n := by
          calc S.val.card ≤ Finset.univ.card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        omega
      have : Fintype.card (Slice n (m - 1)) = 0 := Fintype.card_eq_zero
      rw [this]
      simp only [Nat.cast_zero, zero_mul]
      rw [show Fintype.card (Slice n m) = 0 from by
        apply Fintype.card_eq_zero_iff.mpr
        constructor
        intro S
        have hcard : S.val.card = m := S.2
        have hbound : S.val.card ≤ n := by
          calc S.val.card ≤ Finset.univ.card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        omega]
      simp

  rw [← binom_real]
  field_simp
end Slice
