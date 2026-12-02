import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Solving the `1/4`-power smallness condition

Several lemmas of the epigraph argument use the hypothesis

`(2 * δ / sqrt(1-ρ))^(1/4) ≤ ε0 / (4*C)`.

This file gives sufficient conditions for it: a fourth-power inequality
(`rpow_quarter_le_of_le_pow_four`) and a direct bound on `δ` after clearing denominators
(`route2_rpow_small_of_delta_le`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real

noncomputable section

namespace OneFunc

/-- For `x, y ≥ 0`, `x ≤ y⁴` implies `x^(1/4) ≤ y`. -/
lemma rpow_quarter_le_of_le_pow_four
    {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ (4 : ℕ)) :
    x ^ (1 / 4 : ℝ) ≤ y := by
  -- First reduce `y ^ (4:ℕ)` to `y ^ (4:ℝ)` for `Real.rpow`.
  have hy4 : y ^ (4 : ℕ) = y ^ (4 : ℝ) := by
    symm
    simp
  -- Apply monotonicity of `Real.rpow` for nonnegative exponent.
  have hpow : x ^ (1 / 4 : ℝ) ≤ (y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    have hxle : x ≤ y ^ (4 : ℝ) := h.trans_eq hy4
    exact Real.rpow_le_rpow hx hxle (by norm_num)
  -- Cancel the `4` and `1/4` using `Real.rpow_mul`.
  have hcancel : (y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = y := by
    have hy0 : 0 ≤ y := hy
    -- `(y^4)^(1/4) = y^(4*(1/4)) = y^1 = y`.
    calc
      (y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = y ^ ((4 : ℝ) * (1 / 4 : ℝ)) := by
        simpa using (Real.rpow_mul hy0 (4 : ℝ) (1 / 4 : ℝ)).symm
      _ = y ^ (1 : ℝ) := by
        have : ((4 : ℝ) * (1 / 4 : ℝ)) = (1 : ℝ) := by norm_num
        simp
      _ = y := by simp [Real.rpow_one]
  exact hpow.trans_eq hcancel

/-- If `ρ < 1`, `0 ≤ δ`, `ε0, C > 0` and `δ ≤ (ε0/(4C))⁴ · sqrt(1-ρ) / 2`, then
`(2δ / sqrt(1-ρ))^(1/4) ≤ ε0 / (4C)`. -/
lemma route2_rpow_small_of_delta_le
    {ρ δ ε0 C : ℝ}
    (hρ : ρ < 1)
    (hδ0 : 0 ≤ δ)
    (hε0 : 0 < ε0)
    (hC : 0 < C)
    (hδ :
      δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2) :
    (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) := by
  have hDpos : 0 < (1 - ρ).sqrt := by
    have : 0 < 1 - ρ := by linarith
    exact Real.sqrt_pos.2 this
  have hx0 : 0 ≤ 2 * δ / (1 - ρ).sqrt := by
    have : 0 ≤ (2 : ℝ) * δ := mul_nonneg (by norm_num) hδ0
    exact div_nonneg this (le_of_lt hDpos)

  have hy0 : 0 ≤ ε0 / (4 * C) := by
    have hden : 0 < 4 * C := mul_pos (by norm_num) hC
    exact div_nonneg (le_of_lt hε0) (le_of_lt hden)

  -- Reduce to a fourth-power inequality by clearing denominators in `hδ`.
  have hx_le :
      2 * δ / (1 - ρ).sqrt ≤ (ε0 / (4 * C)) ^ (4 : ℕ) := by
    set A : ℝ := (ε0 / (4 * C)) ^ (4 : ℕ) with hA
    have h2 : (2 : ℝ) * δ ≤ A * (1 - ρ).sqrt := by
      have : (2 : ℝ) * δ ≤ (2 : ℝ) * (A * (1 - ρ).sqrt / 2) :=
        mul_le_mul_of_nonneg_left hδ (by norm_num)
      -- `2 * (A*D/2) = A*D`
      simpa [A, hA, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this
    -- Divide by `sqrt(1-ρ)` (positive) via `div_le_iff₀`.
    have := (div_le_iff₀ hDpos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using h2)
    simpa [A, hA, mul_assoc, mul_left_comm, mul_comm] using this

  -- Apply the general lemma with `x := 2δ/sqrt(1-ρ)` and `y := ε0/(4C)`.
  have := rpow_quarter_le_of_le_pow_four (x := (2 * δ / (1 - ρ).sqrt))
    (y := (ε0 / (4 * C))) hx0 hy0 (by simpa using hx_le)
  simpa using this

end OneFunc

end

end Gaussian.RobustBorell
