import Invariance.FKMW.SmoothError.Main.Expr
open Finset

/-!
# The lower bound `n^{1/4} ≤ √(1/√n) · √(magTerm + n)`

Elementary `rpow` forms of `√√n`, `√(1/√n)` and `√(1/√n)·√n = n^{1/4}`, and the inequality
`n^{1/4} ≤ √(1/√n) · √(magTerm p τ d + n)` (from `magTerm ≥ 0`). An upper bound for the main
smooth-error term `EnSmooth` at `σ = sigmaPaper` that contains this product grows like `n^{1/4}`,
so it cannot be `O(δ)`. The main theorems do not use these lemmas: they bound `EnSmooth` through
the four-term split of `Invariance.FKMW.SmoothError.SplitTermAssemblyK120`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open LipschitzSmoothApprox1D

lemma sqrt_sqrt_natCast_eq_rpow_quarter {n : ℕ} :
    Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ ((4 : ℝ)⁻¹) := by
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  calc
    Real.sqrt (Real.sqrt (n : ℝ))
        = (Real.sqrt (n : ℝ)) ^ ((1 : ℝ) / 2) := by
            simp [Real.sqrt_eq_rpow]
    _ = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
          simp [Real.sqrt_eq_rpow]
    _ = (n : ℝ) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 2)) := by
          exact
            (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ))
              (y := ((1 : ℝ) / 2)) (z := ((1 : ℝ) / 2))).symm
    _ = (n : ℝ) ^ ((4 : ℝ)⁻¹) := by norm_num

lemma sqrt_one_div_sqrt_natCast_eq_rpow_neg_quarter {n : ℕ} (hn_pos : 0 < n) :
    Real.sqrt (1 / Real.sqrt (n : ℝ)) = (n : ℝ) ^ (-(4 : ℝ)⁻¹) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_posR
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  calc
    Real.sqrt (1 / Real.sqrt (n : ℝ))
        = Real.sqrt (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ)) := by
            exact Real.sqrt_div (x := (1 : ℝ)) (y := Real.sqrt (n : ℝ)) zero_le_one
    _ = (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by simp [one_div]
    _ = ((n : ℝ) ^ ((4 : ℝ)⁻¹))⁻¹ := by
          simp [sqrt_sqrt_natCast_eq_rpow_quarter]
    _ = (n : ℝ) ^ (-(4 : ℝ)⁻¹) := by
          have hneg :
              (n : ℝ) ^ (-(4 : ℝ)⁻¹) = ((n : ℝ) ^ ((4 : ℝ)⁻¹))⁻¹ := by
            simpa using (Real.rpow_neg (x := (n : ℝ)) (hx := hn_nonneg) ((4 : ℝ)⁻¹))
          simpa using hneg.symm

lemma sqrt_natCast_eq_rpow_half {n : ℕ} :
    Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
  simp [Real.sqrt_eq_rpow]

lemma sqrt_one_div_sqrt_mul_sqrt_natCast_eq_rpow_quarter {n : ℕ} (hn_pos : 0 < n) :
    Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [sqrt_one_div_sqrt_natCast_eq_rpow_neg_quarter (n := n) hn_pos, sqrt_natCast_eq_rpow_half (n := n)]
  have hmul :
      (n : ℝ) ^ (-(4 : ℝ)⁻¹) * (n : ℝ) ^ ((1 : ℝ) / 2) =
        (n : ℝ) ^ (-(4 : ℝ)⁻¹ + (1 : ℝ) / 2) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (Real.rpow_add hn_posR (-(4 : ℝ)⁻¹) ((1 : ℝ) / 2)).symm
  rw [hmul]
  have : (-(4 : ℝ)⁻¹ + (1 : ℝ) / 2) = (1 : ℝ) / 4 := by ring_nf
  rw [this]

/-- `n^{1/4} ≤ √(1/√n) · √(magTerm p τ d + n)` for `n > 0` and `0 < p < 1`. -/
lemma sqrt_one_div_sqrt_mul_sqrt_magTerm_add_natCast_ge_rpow_quarter
    {n : ℕ} {p τ : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    (n : ℝ) ^ ((1 : ℝ) / 4) ≤
      Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm p τ d + (n : ℝ)) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hmag_add_ge : (n : ℝ) ≤ magTerm p τ d + (n : ℝ) := by
    have hmag_nonneg : 0 ≤ magTerm p τ d :=
      magTerm_nonneg (p := p) (τ := τ) (d := d) hp_pos hp_lt_one
    linarith
  have hsqrt_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt (magTerm p τ d + (n : ℝ)) :=
    Real.sqrt_le_sqrt hmag_add_ge
  have hmul_ge :
      Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) ≤
        Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm p τ d + (n : ℝ)) := by
    have hfac_nonneg : 0 ≤ Real.sqrt (1 / Real.sqrt (n : ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_left hsqrt_ge hfac_nonneg
  have hL :
      (n : ℝ) ^ ((1 : ℝ) / 4) =
        Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
    (sqrt_one_div_sqrt_mul_sqrt_natCast_eq_rpow_quarter hn_pos).symm
  rw [hL]
  exact hmul_ge

end
end

end

end Invariance.FKMW
