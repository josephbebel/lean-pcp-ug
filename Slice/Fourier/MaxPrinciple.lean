import Slice.Fourier.MaxPrincipleFinset

/-!
# Maximum principle for averages

If the average of finitely many real values equals their maximum, all of them equal the maximum
(`eq_of_avg_eq_max`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- Maximum principle for averages: if `f ≤ M` everywhere on a finite nonempty type and the
average of `f` equals `M`, then `f = M` everywhere. -/
lemma eq_of_avg_eq_max {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (M : ℝ)
    (h_avg : (∑ i, f i) / Fintype.card ι = M)
    (h_le : ∀ i, f i ≤ M) :
    ∀ i, f i = M := by
  intro i
  by_contra h_ne
  have h_lt : f i < M := lt_of_le_of_ne (h_le i) h_ne
  -- Sum of (M - f j) over all j is positive since at least one term is positive
  have h_sum_pos : 0 < ∑ j, (M - f j) := by
    have h_nonneg : ∀ j, 0 ≤ M - f j := fun j => sub_nonneg.mpr (h_le j)
    have h_pos_i : 0 < M - f i := sub_pos.mpr h_lt
    calc ∑ j, (M - f j) = ∑ j ∈ Finset.univ, (M - f j) := rfl
      _ ≥ M - f i := Finset.single_le_sum (fun j _ => h_nonneg j) (Finset.mem_univ i)
      _ > 0 := h_pos_i
  -- But sum of (M - f j) = n * M - sum f = n * M - n * M = 0
  have h_sum_zero : ∑ j, (M - f j) = 0 := by
    have h_card_pos : 0 < (Fintype.card ι : ℝ) := by
      simp only [Nat.cast_pos']
      exact Fintype.card_pos
    have h_sum_eq : (∑ j, f j) = (Fintype.card ι : ℝ) * M := by
      field_simp at h_avg
      linarith
    calc ∑ j, (M - f j)
      = ∑ j ∈ Finset.univ, (M - f j) := rfl
      _ = (∑ j ∈ Finset.univ, M) - (∑ j ∈ Finset.univ, f j) := by
        rw [Finset.sum_sub_distrib]
      _ = (Finset.univ.card : ℝ) * M - ∑ j, f j := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card ι : ℝ) * M - (Fintype.card ι : ℝ) * M := by
        rw [Finset.card_univ, h_sum_eq]
      _ = 0 := sub_self _
  linarith

end Slice.Fourier
