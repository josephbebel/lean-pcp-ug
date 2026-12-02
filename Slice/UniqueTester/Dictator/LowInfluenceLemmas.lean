import Slice.Dictator.Defs
import Slice.UniqueTester.Iteration.InfluenceBound
import Slice.Walk
open Finset

namespace Slice.UniqueTester
open Probability

open BigOperators

variable {n r : ℕ}

/-!
Basic bounds for `[0,1]`-valued functions on the slice: their mean is at most one,
and mean one forces pointwise equality to one. The file also records the corresponding
boundedness facts for `alignedStar`.
-/

theorem mean_le_one_of_bounded (hrn : r ≤ n) (f : Slice n r → ℝ)
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) :
    mean f ≤ 1 := by
  classical
  unfold mean avg
  have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    exact_mod_cast (card_slice_pos (n := n) (m := r) hrn)
  have h_sum_le : (∑ S : Slice n r, f S) ≤ ∑ _S : Slice n r, (1 : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro S _
    exact (hf S).2
  calc (∑ S : Slice n r, f S) / (Fintype.card (Slice n r) : ℝ)
      ≤ (∑ _S : Slice n r, (1 : ℝ)) / (Fintype.card (Slice n r) : ℝ) := by
        exact div_le_div_of_nonneg_right h_sum_le (le_of_lt h_card_pos)
    _ = 1 := by
        have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := ne_of_gt h_card_pos
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact div_self h_card_ne

theorem eq_one_of_mean_eq_one_of_bounded (hrn : r ≤ n) (g : Slice n r → ℝ)
    (hg : ∀ S, 0 ≤ g S ∧ g S ≤ 1) (hmean : mean g = 1) :
    ∀ S, g S = 1 := by
  classical
  intro S
  have h_le : g S ≤ 1 := (hg S).2
  by_contra hne
  have h_lt : g S < 1 := lt_of_le_of_ne h_le hne
  have h_sum_lt : (∑ T : Slice n r, g T) < ∑ _T : Slice n r, (1 : ℝ) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro T _
      exact (hg T).2
    · refine ⟨S, by simp, ?_⟩
      simpa using h_lt
  have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    exact_mod_cast (card_slice_pos (n := n) (m := r) hrn)
  have hmean_lt : mean g < 1 := by
    unfold mean avg
    have h_div_lt :
        (∑ T : Slice n r, g T) / (Fintype.card (Slice n r) : ℝ)
          < (∑ _T : Slice n r, (1 : ℝ)) / (Fintype.card (Slice n r) : ℝ) := by
        exact div_lt_div_of_pos_right h_sum_lt h_card_pos
    have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := ne_of_gt h_card_pos
    have h_rhs :
        (∑ _T : Slice n r, (1 : ℝ)) / (Fintype.card (Slice n r) : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self h_card_ne
    exact lt_of_lt_of_eq h_div_lt h_rhs
  linarith

theorem alignedStar_bounded (μ : ℝ) (j : Fin n) (θ : ℝ)
    (hμ_ge_θ : μ ≥ θ) (hμ_le_one : μ ≤ 1) (hθ_lt_one : θ < 1) :
    ∀ S : Slice n r,
      0 ≤ alignedStar (n := n) (r := r) μ j θ S ∧ alignedStar (n := n) (r := r) μ j θ S ≤ 1 := by
  classical
  intro S
  by_cases hj : j ∈ S.val
  · have h_one :
        (μ - θ) / (1 - θ) + (1 - (μ - θ) / (1 - θ)) = (1 : ℝ) := by
      ring
    simp [alignedStar, dictator, hj, h_one]
  · have h_denom_pos : 0 < 1 - θ := by linarith
    have h_lam_nonneg : 0 ≤ (μ - θ) / (1 - θ) := by
      apply div_nonneg <;> linarith
    have h_lam_le_one : (μ - θ) / (1 - θ) ≤ 1 := by
      have h_num_le_denom : μ - θ ≤ 1 - θ := by linarith
      exact (div_le_one h_denom_pos).2 h_num_le_denom
    simp [alignedStar, dictator, hj, h_lam_nonneg, h_lam_le_one]

theorem normalizedInfluence_alignedStar_le (hr : 0 < r) (hrn : r < n)
    (μ : ℝ) (j : Fin n) (θ : ℝ)
    (hμ_ge_θ : μ ≥ θ) (hμ_le_one : μ ≤ 1) (hθ_lt_one : θ < 1)
    (i : Fin n) :
    normalizedInfluence (alignedStar (n := n) (r := r) μ j θ) i ≤ 1 / n := by
  apply influence_bound_uniform (n := n) (r := r) hr hrn (f := alignedStar (n := n) (r := r) μ j θ)
  intro S
  exact alignedStar_bounded (n := n) (r := r) μ j θ hμ_ge_θ hμ_le_one hθ_lt_one S

end Slice.UniqueTester
