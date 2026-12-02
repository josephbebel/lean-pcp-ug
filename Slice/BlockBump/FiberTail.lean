import Probability.Events.SecondMoment
import Slice.BlockBump.AvgMinTail

/-!
# A lower bound on the density of large fibers

A fiber has size at most `N = n - r + 1` and mean size `μN`.
Splitting the uniform fiber space at `cμN` gives a tail density
of at least `(1-c)μ/(1-cμ)`.
-/

namespace Slice.UniqueTester

open Probability

noncomputable section

/-- For any family of density `μ`, many `(r-1)`-sets have at least
`cμ(n-r+1)` extensions in the family. -/
theorem fiberCount_tail_density {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (μ : ℝ) (hμ : μ = mean (indicator U))
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    (1 - c) * μ / (1 - c * μ) ≤ eventProb (fun F : Slice n (r - 1) =>
      c * μ * ((n - r + 1 : ℕ) : ℝ) ≤ (fiberCount hr U F : ℝ)) := by
  let N := n - r + 1
  let f (F : Slice n (r - 1)) : ℝ := fiberCount hr U F
  have : Nonempty (Slice n (r - 1)) := slice_r_minus_one_nonempty hrn.le
  have hN : (0 : ℝ) < N := N_pos_of_r_lt_n hrn rfl
  have hmean : avg f = μ * (N : ℝ) :=
    avg_fiberCount_eq_mean_times_N hr hrn U μ hμ N rfl
  have hcap (F : Slice n (r - 1)) : f F ≤ (N : ℝ) := by
    have hcount := fiberCount_le_N_cast hr U F
    simp only [Fintype.card_fin] at hcount
    have hsize : n - (r - 1) = N := by dsimp [N]; omega
    rwa [hsize] at hcount
  have hμ₁ : μ ≤ 1 := by
    have h := avg_le_avg hcap
    rw [hmean, avg_const] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) hN
  have hden : 0 < 1 - c * μ := by
    have h := mul_le_mul_of_nonneg_left hμ₁ hc₀
    linarith
  apply (div_le_iff₀ hden).2
  let p := eventProb (fun F : Slice n (r - 1) => c * μ * (N : ℝ) ≤ f F)
  change (1 - c) * μ ≤ p * (1 - c * μ)
  have hsplit := avg_sub_le_mul_eventProb_of_bounded f (t := c * μ * (N : ℝ)) hcap
  rw [hmean] at hsplit
  change μ * (N : ℝ) - c * μ * (N : ℝ) ≤ ((N : ℝ) - c * μ * (N : ℝ)) * p at hsplit
  apply le_of_mul_le_mul_right _ hN
  linarith only [hsplit]

end

end Slice.UniqueTester
