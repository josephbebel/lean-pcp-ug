import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Norm bounds on the Ornstein–Uhlenbeck path

Bounds on `‖ρ • x + σ • z‖` in a seminormed real space: the triangle bound
`|ρ| ‖x‖ + |σ| ‖z‖`, the bound `‖x‖ + ‖z‖` when `|ρ|, |σ| ≤ 1` (in particular for
`ρ = exp (-t)`, `σ = sqrt (1 - exp (-2t))`, `t ≥ 0`), and the elementary bounds
`exp (-r) ≤ 1`, `exp (-2r) ≤ 1` for `r ≥ 0`.
-/

namespace Gaussian
/-- Basic norm bound for affine combination: `‖a*x + b*z‖ ≤ |a|*‖x‖ + |b|*‖z‖`. -/
lemma norm_affine_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x z : E) : ‖a • x + b • z‖ ≤ |a| * ‖x‖ + |b| * ‖z‖ := by
  calc ‖a • x + b • z‖ ≤ ‖a • x‖ + ‖b • z‖ := norm_add_le _ _
    _ = ‖a‖ * ‖x‖ + ‖b‖ * ‖z‖ := by rw [norm_smul, norm_smul]
    _ = |a| * ‖x‖ + |b| * ‖z‖ := by simp only [Real.norm_eq_abs]

/-- If `|ρ| ≤ 1` and `|σ| ≤ 1`, then `‖ρx + σz‖ ≤ ‖x‖ + ‖z‖`. -/
lemma norm_ou_path_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1) (x z : E) :
    ‖ρ • x + σ • z‖ ≤ ‖x‖ + ‖z‖ := by
  calc ‖ρ • x + σ • z‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := norm_affine_combo_le ρ σ x z
    _ ≤ 1 * ‖x‖ + 1 * ‖z‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
    _ = ‖x‖ + ‖z‖ := by ring

/-- If `|ρ| ≤ 1` and `|σ| ≤ 1`, then `1 + ‖ρx + σz‖ ≤ 1 + ‖x‖ + ‖z‖`. -/
lemma one_add_norm_ou_path_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1) (x z : E) :
    1 + ‖ρ • x + σ • z‖ ≤ 1 + ‖x‖ + ‖z‖ := by
  linarith [norm_ou_path_le ρ σ hρ hσ x z]

/-- For `t ≥ 0`, the Ornstein–Uhlenbeck path with coefficients `exp(-t)` and
`sqrt(1 - exp(-2t))` satisfies `‖exp(-t) • x + sqrt(1-exp(-2t)) • z‖ ≤ ‖x‖ + ‖z‖`. -/
lemma norm_ou_exp_path_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : 0 ≤ t) (x z : E) :
    ‖Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-(2 * t))) • z‖ ≤ ‖x‖ + ‖z‖ := by
  apply norm_ou_path_le
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h_le : 1 - Real.exp (-(2 * t)) ≤ 1 := by linarith [Real.exp_pos (-(2 * t))]
    exact Real.sqrt_le_one.mpr h_le

/-- Triangle bound `‖ρ•x + σ•z‖ ≤ |ρ|*‖x‖ + |σ|*‖z‖` (the same statement as
`Gaussian.norm_affine_combo_le`, in the root namespace). -/
lemma _root_.norm_ou_affine_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ σ : ℝ) (x z : E) : ‖ρ • x + σ • z‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by
  calc ‖ρ • x + σ • z‖ ≤ ‖ρ • x‖ + ‖σ • z‖ := norm_add_le _ _
    _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- When `|ρ| ≤ 1` and `|σ| ≤ 1`, we have `‖ρ•x + σ•z‖ ≤ ‖x‖ + ‖z‖` (the same statement as
`norm_ou_path_le`). -/
lemma norm_ou_path_le_sum {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1) (x z : E) :
    ‖ρ • x + σ • z‖ ≤ ‖x‖ + ‖z‖ := by
  calc ‖ρ • x + σ • z‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := norm_ou_affine_le ρ σ x z
    _ ≤ 1 * ‖x‖ + 1 * ‖z‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
    _ = ‖x‖ + ‖z‖ := by ring

/-! ## Exponential bounds

For `r ≥ 0` (or `r > 0`), `exp(-r) ≤ 1` and `exp(-2r) ≤ 1`.
-/

/-- For 0 < r, we have exp(-r) ≤ 1. -/
lemma exp_neg_le_one_of_pos {r : ℝ} (hr : 0 < r) : Real.exp (-r) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- For 0 < r, we have exp(-2*r) ≤ 1. -/
lemma exp_neg_two_mul_le_one_of_pos {r : ℝ} (hr : 0 < r) : Real.exp (-2 * r) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- For 0 ≤ r, we have exp(-r) ≤ 1. -/
lemma exp_neg_le_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : Real.exp (-r) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- For 0 ≤ r, we have exp(-2*r) ≤ 1. -/
lemma exp_neg_two_mul_le_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : Real.exp (-2 * r) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)
end Gaussian
