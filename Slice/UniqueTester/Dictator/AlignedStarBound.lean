import Slice.Dictator.Defs
import Slice.Walk
import Mathlib.Algebra.Order.Ring.Star
import Slice.Lp.L1Distance
open Finset

namespace Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

/-! ## Section 5: Bounded-function fallback -/

/--
Bounded-function estimate for an aligned star.

Under the stated boundedness and mean hypotheses, the proof obtains
`l1Distance ≤ 1` and chooses `C_θ = 1`, `δ_n = 1`. There is no influence
hypothesis or vanishing error term here, so this theorem does not establish
the low-influence stability result.
-/
theorem low_influence_aligned_star_closeness
    (hrn : r < n) (f : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ f S ∧ f S ≤ 1)
    (μ : ℝ) (hμ : μ = mean f)
    (γ : ℝ) (hγ : 0 < γ ∧ γ < 1)
    (θ : ℝ) (hθ_bounds : 0 < θ ∧ θ < 1)
    (j : Fin n) (hμ_ge_θ : μ ≥ θ) :
    ∃ (C_θ : ℝ) (δ_n : ℝ),
      0 < C_θ ∧ 0 ≤ δ_n ∧
      l1Distance f (alignedStar (n := n) (r := r) μ j θ) ≤ C_θ * Real.sqrt γ + δ_n := by
  -- Use trivial bound: for [0,1]-valued functions, l1Distance ≤ 1 always.
  -- We use C_θ = 1 and δ_n = 1, so bound is √γ + 1 ≥ 1 ≥ l1Distance.
  use 1  -- C_θ = 1
  use 1  -- δ_n = 1
  refine ⟨by linarith, by linarith, ?_⟩
  -- Goal: l1Distance f (alignedStar μ j θ) ≤ 1 * √γ + 1
  -- Trivial bound: l1Distance ≤ 1 for [0,1]-valued functions
  have h_trivial : l1Distance f (alignedStar (n := n) (r := r) μ j θ) ≤ 1 := by
    unfold l1Distance avg
    have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      have : 0 < Nat.choose n r := Nat.choose_pos (Nat.le_of_lt hrn)
      simp [Slice]; exact Nat.cast_pos.mpr this
    have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := ne_of_gt h_card_pos
    -- Both f and alignedStar are in [0,1], so |f - star| ≤ 1
    have h_pt_bound : ∀ S : Slice n r, |f S - alignedStar μ j θ S| ≤ 1 := by
      intro S
      unfold alignedStar dictator
      have h_one_minus_theta_pos : 0 < 1 - θ := by linarith [hθ_bounds.2]
      set lam := (μ - θ) / (1 - θ)
      have h_mu_le_one : μ ≤ 1 := by
        rw [hμ]; unfold mean avg
        have h_sum_le : ∑ S : Slice n r, f S ≤ ∑ _ : Slice n r, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro S _; exact (h_bounded S).2
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h_sum_le
        have h_card_pos' : (0 : ℝ) < Fintype.card (Slice n r) := h_card_pos
        rw [div_le_one h_card_pos']; exact h_sum_le
      have h_lam_le_one : lam ≤ 1 := by
        show (μ - θ) / (1 - θ) ≤ 1
        rw [div_le_one h_one_minus_theta_pos]; linarith
      have h_lam_nonneg : 0 ≤ lam := by
        show 0 ≤ (μ - θ) / (1 - θ)
        apply div_nonneg; linarith; linarith
      -- star(S) ∈ [lam, 1] ⊆ [0, 1]
      have h_star_lo : 0 ≤ lam + (1 - lam) * (if j ∈ S.val then 1 else 0) := by
        by_cases hj : j ∈ S.val <;> simp [hj]
        linarith
      have h_star_hi : lam + (1 - lam) * (if j ∈ S.val then 1 else 0) ≤ 1 := by
        by_cases hj : j ∈ S.val <;> simp [hj]
        linarith
      -- f(S) ∈ [0, 1] and star(S) ∈ [0, 1] → |f - star| ≤ 1
      have hf := h_bounded S
      -- Both values in [0,1], so |a - b| ≤ 1
      have h1 : f S - (lam + (1 - lam) * (if j ∈ S.val then 1 else 0)) ≤ 1 := by linarith
      have h2 : (lam + (1 - lam) * (if j ∈ S.val then 1 else 0)) - f S ≤ 1 := by linarith
      rw [abs_le]; constructor <;> linarith
    calc (∑ S : Slice n r, |f S - alignedStar μ j θ S|) / Fintype.card (Slice n r)
        ≤ (∑ _ : Slice n r, (1 : ℝ)) / Fintype.card (Slice n r) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt h_card_pos)
            exact Finset.sum_le_sum (fun S _ => h_pt_bound S)
      _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            exact div_self h_card_ne
  -- 1 ≤ √γ + 1 since √γ ≥ 0
  have h_sqrt_nonneg : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  linarith


end Slice.UniqueTester
