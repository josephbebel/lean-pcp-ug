import Slice.Fourier.Connectivity

/-!
# Maximum principle for averages over a finset

The `Finset` form of the averaging maximum principle (`eq_of_avg_eq_max_finset`): if the average
of `f` over a nonempty finset equals its maximum there, `f` is constant on the finset.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Maximum principle for averages over a finset: if `f ≤ M` on a nonempty finset `s` and the
average of `f` over `s` equals `M`, then `f = M` on `s`. -/
lemma eq_of_avg_eq_max_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (M : ℝ)
    (h_avg : (∑ a ∈ s, f a) / s.card = M)
    (h_le : ∀ a ∈ s, f a ≤ M) :
    ∀ a ∈ s, f a = M := by
  intro a ha
  by_contra h_ne
  have h_lt : f a < M := lt_of_le_of_ne (h_le a ha) h_ne
  -- Sum of (M - f b) over s is positive since at least one term is positive
  have h_sum_pos : 0 < ∑ b ∈ s, (M - f b) := by
    have h_nonneg : ∀ b ∈ s, 0 ≤ M - f b := fun b hb => sub_nonneg.mpr (h_le b hb)
    have h_pos_a : 0 < M - f a := sub_pos.mpr h_lt
    calc ∑ b ∈ s, (M - f b) ≥ M - f a := Finset.single_le_sum h_nonneg ha
      _ > 0 := h_pos_a
  -- But sum of (M - f b) = |s| * M - sum f = |s| * M - |s| * M = 0
  have h_sum_zero : ∑ b ∈ s, (M - f b) = 0 := by
    have h_card_pos : 0 < (s.card : ℝ) := by
      exact Nat.cast_pos.mpr hs.card_pos
    have h_sum_eq : (∑ b ∈ s, f b) = (s.card : ℝ) * M := by
      field_simp at h_avg
      linarith
    calc ∑ b ∈ s, (M - f b)
      = (∑ b ∈ s, M) - (∑ b ∈ s, f b) := by rw [← Finset.sum_sub_distrib]
      _ = (s.card : ℝ) * M - ∑ b ∈ s, f b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (s.card : ℝ) * M - (s.card : ℝ) * M := by rw [h_sum_eq]
      _ = 0 := sub_self _
  linarith

end Slice.Fourier
