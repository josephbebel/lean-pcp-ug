import Invariance.FKMW.Helpers.LinearArith

/-!
# Sign conditions in the slice-to-cube influence transfer

Nonnegativity and positivity of the factors in the affine slice-to-cube influence transfer bound
(the bracket `1 + 4d²/(p(1-p)n)`, the denominator `p(1-p)(n-d)` and the coefficients), under
`2d ≤ n`, `0 < n` and `0 < p < 1`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

lemma dLtNOfTwoMulLe
    {n d : ℕ}
    (hn_pos : 0 < n)
    (hd_small : 2 * d ≤ n) :
    d < n := by
  cases d with
  | zero =>
      simpa using hn_pos
  | succ d =>
      have hlt : Nat.succ d < 2 * Nat.succ d := by
        simp [two_mul]
      exact lt_of_lt_of_le hlt hd_small

lemma tauCubeBracketNonneg
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p)
    (hp_lt_one : p < 1) :
    0 ≤ (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) : ℝ) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hden_pos : 0 < p * (1 - p) * (n : ℝ) := mul_pos hp1p_pos hn_posR
  have hterm_nonneg : 0 ≤ 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) := by
    have : 0 ≤ (4 : ℝ) * (d ^ 2 : ℝ) := by positivity
    exact div_nonneg this (le_of_lt hden_pos)
  exact add_nonneg (by norm_num) hterm_nonneg

lemma tauCubeDenPos
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hd_small : 2 * d ≤ n)
    (hp_pos : 0 < p)
    (hp_lt_one : p < 1) :
    0 < p * (1 - p) * ((n - d : ℕ) : ℝ) := by
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hd_lt_n : d < n := dLtNOfTwoMulLe hn_pos hd_small
  have hn_sub_d_pos : 0 < ((n - d : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd_lt_n)
  exact mul_pos hp1p_pos hn_sub_d_pos

lemma tauCubeAffineCoeffNonneg
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hd_small : 2 * d ≤ n)
    (hp_pos : 0 < p)
    (hp_lt_one : p < 1) :
    0 ≤
      (2 * (n : ℝ) / (p * (1 - p) * ((n - d : ℕ) : ℝ))) *
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
  have hden_pos : 0 < p * (1 - p) * ((n - d : ℕ) : ℝ) :=
    tauCubeDenPos hn_pos hd_small hp_pos hp_lt_one
  have hfrac_nonneg : 0 ≤ (2 * (n : ℝ) / (p * (1 - p) * ((n - d : ℕ) : ℝ)) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hden_pos)
  exact mul_nonneg hfrac_nonneg (tauCubeBracketNonneg (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one)

lemma constantCoeffNonneg
    {n d : ℕ} {p c : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p)
    (hp_lt_one : p < 1)
    (hc_nonneg : 0 ≤ c) :
    0 ≤ c * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hden_pos : 0 < p * (1 - p) * n := by
    exact mul_pos (mul_pos hp_pos (sub_pos.mpr hp_lt_one)) hn_posR
  have hfrac_nonneg : 0 ≤ (d : ℝ) ^ 2 / (p * (1 - p) * n) := by
    exact div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
  exact mul_nonneg hc_nonneg hfrac_nonneg

end
end

end

end Invariance.FKMW
