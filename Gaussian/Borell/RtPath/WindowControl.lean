import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms

/-!
# Time-window bounds for the `R_t` path

For `s` in the window `|s - t| < t/2` around `t > 0` (so `s ≥ t/2`), bounds on `ρ_s = e^{-s}`,
`σ_s = √(1 - e^{-2s})` and `kmax_s = e^{-2s}/σ_s` that hold uniformly in `s`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- `|e^{-s}| ≤ e^{-t/2}` when `s ≥ t/2`. -/
lemma rho_s_le_rho_max (s t : ℝ) (hs_ge : t / 2 ≤ s) :
    |Real.exp (-s)| ≤ Real.exp (-t / 2) := by
  have h_exp : Real.exp (-s) ≤ Real.exp (-t / 2) := by
    have : -s ≤ -t / 2 := by linarith [hs_ge]
    exact Real.exp_le_exp.mpr this
  simpa [abs_of_pos (Real.exp_pos _)] using h_exp

/-- If `t > 0` and `|s - t| < t/2`, then `s > 0`. -/
lemma s_pos_of_ball (t s ε : ℝ) (ht : 0 < t) (hε : ε = t / 2) (hs : |s - t| < ε) : 0 < s := by
  have : s > t - t/2 := by linarith [abs_sub_lt_iff.mp hs]
  linarith

/-- If `|s - t| < t/2`, then `s ≥ t/2`. -/
lemma s_ge_half_t (t s ε : ℝ) (hε : ε = t / 2) (hs_ball : |s - t| < ε) : t / 2 ≤ s := by
  have hs_lower : t - ε < s := by
    have hs_lt : t - s < ε := (abs_sub_lt_iff.mp hs_ball).2
    linarith
  have hs_lower' : t - t / 2 < s := by simpa [hε] using hs_lower
  have h_half : t - t / 2 = t / 2 := by ring
  linarith

/-- `σ_min = √(1 - e^{-t})` is positive for `t > 0`. -/
lemma sigma_min_pos (t : ℝ) (ht : 0 < t) : 0 < Real.sqrt (1 - Real.exp (-t)) := by
  apply Real.sqrt_pos.mpr
  have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -t < 0)
  linarith

/-- `√(1 - e^{-t}) ≤ √(1 - e^{-2s})` when `s ≥ t/2`. -/
lemma sigma_min_le_sigma_s (s t : ℝ) (hs_ge : t / 2 ≤ s) :
    Real.sqrt (1 - Real.exp (-t)) ≤ Real.sqrt (1 - Real.exp (-2 * s)) := by
  have h_exp_le : Real.exp (-2 * s) ≤ Real.exp (-t) := by
    have : -2 * s ≤ -t := by linarith [hs_ge]
    exact Real.exp_le_exp.mpr this
  have h1 : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * s) := by linarith [h_exp_le]
  exact Real.sqrt_le_sqrt h1

/-- For `s ≥ t/2` and `s, t > 0`: `|e^{-2s}/√(1 - e^{-2s})| ≤ e^{-t}/√(1 - e^{-t})`. -/
lemma kmax_le_kmax_max (s t : ℝ) (hs_pos : 0 < s) (ht : 0 < t) (hs_ge : t / 2 ≤ s) :
    let σ_s := Real.sqrt (1 - Real.exp (-2 * s))
    let σ_min := Real.sqrt (1 - Real.exp (-t))
    |Real.exp (-2 * s) / σ_s| ≤ Real.exp (-t) / σ_min := by
  intro σ_s σ_min
  have hσ_s_pos : 0 < σ_s := by
    have h : 0 < 1 - Real.exp (-2 * s) := one_sub_exp_neg_two_t_pos s hs_pos
    simpa [σ_s] using Real.sqrt_pos.mpr h
  have hσ_min_pos : 0 < σ_min := sigma_min_pos t ht
  have hσ_min_le : σ_min ≤ σ_s := sigma_min_le_sigma_s s t hs_ge
  have h_exp_le : Real.exp (-2 * s) ≤ Real.exp (-t) := by
    have : -2 * s ≤ -t := by linarith [hs_ge]
    exact Real.exp_le_exp.mpr this
  have h_inv_le : (1 / σ_s) ≤ (1 / σ_min) := one_div_le_one_div_of_le hσ_min_pos hσ_min_le
  have h_div_le : Real.exp (-2 * s) / σ_s ≤ Real.exp (-t) / σ_min := by
    have h_mul_le : Real.exp (-2 * s) * (1 / σ_s) ≤ Real.exp (-t) * (1 / σ_min) :=
      mul_le_mul h_exp_le h_inv_le (one_div_nonneg.mpr (le_of_lt hσ_s_pos)) (le_of_lt (Real.exp_pos _))
    simpa [div_eq_mul_inv] using h_mul_le
  have hpos_div : 0 < Real.exp (-2 * s) / σ_s := div_pos (Real.exp_pos _) hσ_s_pos
  rw [abs_of_pos hpos_div]
  exact h_div_le

/-- `|e^{-s}| ≤ 1` for `s > 0`. -/
lemma rho_s_le_one (s : ℝ) (hs_pos : 0 < s) : |Real.exp (-s)| ≤ 1 := by
  have h_exp : Real.exp (-s) ≤ (1 : ℝ) := by
    have : -s ≤ 0 := by linarith [hs_pos]
    simpa using (Real.exp_le_exp.mpr this)
  simpa [abs_of_pos (Real.exp_pos _)] using h_exp


end Gaussian
