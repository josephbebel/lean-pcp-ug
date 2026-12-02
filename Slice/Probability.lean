import Slice.Basic
import Probability.Average.Basic
import Slice.Card
import Slice.Symmetry
import Mathlib.Algebra.BigOperators.Field

/-!
# Coordinate probabilities on the slice

A fixed coordinate lies in a uniformly random `r`-subset of `Fin n` with probability `r/n`
(`prob_coord_present`) and is absent with probability `(n-r)/n` (`prob_coord_absent`).
-/

namespace Slice


/--
The probability that coordinate `i` lies in a uniformly random `r`-subset of `Fin n` is `r/n`.

Summing the indicators of all `n` coordinates gives `r` on every slice, and by symmetry
(`slice_coordinate_symmetry`) every coordinate has the same probability.
-/
lemma prob_coord_present (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    (Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0)) = r / n := by

  -- `∑_j [j ∈ S] = r` for every slice `S`
  have h_sum_per_slice : ∀ S : Slice n r,
      (∑ j : Fin n, if j ∈ S.val then (1 : ℝ) else 0) = r := by
    intro S
    trans (S.val.card : ℝ)
    · rw [Finset.sum_boole]
      congr 1
      rw [Finset.filter_univ_mem]
    · rw [S.property]

  -- average over the slice
  have h_avg_sum : Probability.avg (fun S : Slice n r => ∑ j : Fin n, if j ∈ S.val then (1 : ℝ) else 0) = r := by
    unfold Probability.avg
    simp only [h_sum_per_slice]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : Fintype.card (Slice n r) = 0
    · exfalso
      rw [slice_card_eq_choose] at h
      have : n < r := Nat.choose_eq_zero_iff.mp h
      omega
    · field_simp [Nat.cast_ne_zero.mpr h]

  -- exchange the sum over `j` and the average
  have h_swap : (∑ j : Fin n, Probability.avg (fun S : Slice n r => if j ∈ S.val then (1 : ℝ) else 0)) = r := by
    unfold Probability.avg
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    exact h_avg_sum

  -- by symmetry all `n` terms are equal
  have h_symmetry : ∀ j : Fin n,
      Probability.avg (fun S : Slice n r => if j ∈ S.val then (1 : ℝ) else 0) =
      Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0) := by
    intro j
    exact slice_coordinate_symmetry j i

  have h_all_equal := h_symmetry i
  rw [← h_all_equal]
  have h_n_times : (Fintype.card (Fin n) : ℝ) * Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0) = r := by
    calc (Fintype.card (Fin n) : ℝ) * Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0)
        = (∑ j : Fin n, Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ j : Fin n, Probability.avg (fun S : Slice n r => if j ∈ S.val then (1 : ℝ) else 0)) := by
          congr 1; ext j; exact (h_symmetry j).symm
      _ = r := h_swap

  have h_card_n : (Fintype.card (Fin n) : ℝ) = n := by simp [Fintype.card_fin]
  rw [h_card_n] at h_n_times
  have hn_pos : (0 : ℝ) < n := by
    have : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    linarith
  field_simp [hn_pos.ne'] at h_n_times ⊢
  exact h_n_times

/-- The probability that coordinate `i` is absent from a random slice is `(n-r)/n`. -/
lemma prob_coord_absent (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    Probability.avg (fun S : Slice n r => if i ∉ S.val then (1 : ℝ) else 0) = (n - r) / n := by
  have h_complement : ∀ S : Slice n r,
      (if i ∈ S.val then (1 : ℝ) else 0) + (if i ∉ S.val then (1 : ℝ) else 0) = 1 := by
    intro S
    by_cases h : i ∈ S.val <;> simp [h]
  have h_avg_split :
      Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0)
      + Probability.avg (fun S : Slice n r => if i ∉ S.val then (1 : ℝ) else 0) = 1 := by
    simp only [Probability.avg]
    rw [← add_div, ← Finset.sum_add_distrib]
    have h_sum_eq : ∑ S : Slice n r, ((if i ∈ S.val then (1 : ℝ) else 0) + (if i ∉ S.val then (1 : ℝ) else 0))
                   = ∑ S : Slice n r, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro S _
      exact h_complement S
    rw [h_sum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      norm_cast
      rw [Fintype.card_finset_len, Fintype.card_fin]
      exact Nat.choose_pos hrn
    field_simp [ne_of_gt h_card_pos]
  have h_prob_in := prob_coord_present hr hrn i
  calc Probability.avg (fun S : Slice n r => if i ∉ S.val then (1 : ℝ) else 0)
       = 1 - Probability.avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0) := by linarith [h_avg_split]
     _ = 1 - (r : ℝ) / n := by rw [h_prob_in]
     _ = ((n - r) : ℝ) / n := by
         have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hr hrn)
         field_simp [ne_of_gt hn_pos]
end Slice
