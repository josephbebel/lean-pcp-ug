import Slice.EnergyUpper.DPrimeExpansion

/-!
# Quadratic coefficient of the overlap-`(r - 2)` off-diagonal sum

`kr2_pairs_position_average` restates `offDiagonal_kr2_moments_with_formula` in terms of
`sumThresholdSq` and `∑ F, fiberCount U F`: the overlap-`(r - 2)` part of the off-diagonal sum
is an affine function of these two moments whose quadratic coefficient is `(r - 1) / (N - 1)`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For `1 < r < n` and `N = n - r + 1`, there are reals `c_quad`, `c_lin`, `c_const` with
`offDiagonalK U (r - 2) = c_quad · ∑ T² + c_lin · ∑ T + c_const` and
`c_quad = (r - 1) / (N - 1)`. The coefficients `c_lin` and `c_const` are existential and may
depend on `U`. -/
lemma _root_.Slice.UniqueTester.kr2_pairs_position_average
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let hr_pos : 0 < r := by omega
    let N := n - r + 1
    let sum_T_sq := sumThresholdSq hr_pos U
    let S_kr2 := offDiagonalK hr U (r - 2)
    -- The coefficient of `sum_T_sq` is `(r - 1) / (N - 1)`
    ∃ c_quad c_lin c_const : ℝ,
      S_kr2 = c_quad * sum_T_sq + c_lin * (∑ F, fiberCount hr_pos U F : ℝ) + c_const
      ∧ c_quad = ((r - 1) : ℝ) / ((N - 1) : ℝ)  
      -- `c_lin` and `c_const` may depend on `U`
      := by
  intro hr_pos N sum_T_sq S_kr2

  have h_sum_eq : sum_T_sq = sumT_sq hr U ∧ (∑ F, fiberCount hr_pos U F : ℝ) = sumT hr U := by
    constructor
    · unfold sum_T_sq sumT_sq fiberT
      rfl
    · unfold sumT fiberT
      rfl

  obtain ⟨A_kr2, B_kr2, D_kr2, h_decomp, h_A_formula, _h_D_formula⟩ :=
    offDiagonal_kr2_moments_with_formula hr hrn U

  use A_kr2, B_kr2, D_kr2

  constructor
  · rw [h_sum_eq.1, h_sum_eq.2]
    exact h_decomp

  · exact h_A_formula


end
end Slice
