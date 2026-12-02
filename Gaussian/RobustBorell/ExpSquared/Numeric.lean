import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary inequalities in `ρ` and `β`

Sign facts such as `1 + ρ > 0`, `ρ ≠ -1` and `4β/(1+ρ) ≥ 0`, used in the exponential-moment
argument of Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*.
-/

namespace Gaussian.RobustBorell

open Real

lemma rho_ne_neg_one_of_pos {ρ : ℝ} (hρ : 0 < ρ) : ρ ≠ -1 := by linarith

lemma one_add_rho_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < 1 + ρ := by linarith

lemma one_add_rho_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : (1 + ρ) ≠ 0 := (one_add_rho_pos hρ).ne'

lemma two_mul_beta_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ 2 * β := by nlinarith

lemma four_mul_beta_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ 4 * β := by nlinarith

lemma two_beta_div_one_add_rho_nonneg {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) : 0 ≤ 2 * β / (1 + ρ) := by
  exact div_nonneg (two_mul_beta_nonneg hβ) (one_add_rho_pos hρ).le

lemma four_beta_div_one_add_rho_nonneg {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) : 0 ≤ 4 * β / (1 + ρ) := by
  exact div_nonneg (four_mul_beta_nonneg hβ) (one_add_rho_pos hρ).le

end Gaussian.RobustBorell

