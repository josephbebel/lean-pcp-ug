import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Basic
import Gaussian.OU.Kernel

/-!
# Ornstein–Uhlenbeck parameters and polynomial growth bounds

`ou_params_basic` collects, for `t > 0`, the bounds `0 < ρ ≤ 1`, `|ρ| ≤ 1`, `0 ≤ σ ≤ 1` and
`|σ| ≤ 1` on `ρ = ouRho t = exp (-t)` and `σ = ouSigma t = sqrt (1 - exp (-2 * t))` into the
structure `OUParamsBundle t`. The file also proves the algebraic estimate
`poly_growth_final_algebra`, which turns a bound `C (1 + c_m ‖y‖^m) + C c_m K` into one of the
form `C' (1 + ‖y‖^m)`, and the bounds `|ρ^k| ≤ 1` for `|ρ| ≤ 1`. The power coefficient
`c_m = powerCoeff m` and the inequality `(a + b)^m ≤ c_m (a^m + b^m)` are in
`Gaussian.OU.PowerCoeff`.
-/

namespace Gaussian.OUParameterHelpers

open Real

noncomputable section

/-- The basic bounds on `ρ = ouRho t` and `σ = ouSigma t`: `0 < ρ ≤ 1`, `|ρ| ≤ 1`,
`0 ≤ σ ≤ 1` and `|σ| ≤ 1`. By `ou_params_basic` they hold for every `t > 0`. -/
structure OUParamsBundle (t : ℝ) where
  rho_pos : 0 < ouRho t
  rho_le_one : ouRho t ≤ 1
  rho_abs_le_one : |ouRho t| ≤ 1
  sigma_nonneg : 0 ≤ ouSigma t
  sigma_le_one : ouSigma t ≤ 1
  sigma_abs_le_one : |ouSigma t| ≤ 1

/-- For `t > 0`, `ouRho t` and `ouSigma t` satisfy all the bounds of `OUParamsBundle t`. -/
theorem ou_params_basic (t : ℝ) (ht : 0 < t) : OUParamsBundle t := by
  exact
    { rho_pos := ouRho_pos t
      rho_le_one := ouRho_le_one t ht
      rho_abs_le_one := ouRho_abs_le_one t ht
      sigma_nonneg := ouSigma_nonneg t
      sigma_le_one := ouSigma_le_one t (le_of_lt ht)
      sigma_abs_le_one := ouSigma_abs_le_one t (le_of_lt ht) }

/-! ## Polynomial growth algebra -/

/-- For `C > 0`, `c_m ≥ 1`, `K ≥ 0` and `pm ≥ 0`,
`C * (1 + c_m * pm) + C * c_m * K ≤ (C * c_m * (2 + K) + 1) * (1 + pm)`.

With `pm = ‖y‖^m` this absorbs an additive constant into a polynomial growth bound. -/
lemma poly_growth_final_algebra (C c_m K pm : ℝ)
    (hC : 0 < C) (hc_m_pos : 0 < c_m) (hc_m_ge_one : 1 ≤ c_m) (hK_nn : 0 ≤ K) (hpm_nn : 0 ≤ pm) :
    C * (1 + c_m * pm) + C * c_m * K ≤ (C * c_m * (2 + K) + 1) * (1 + pm) := by
  have hpm_ge_one : 1 ≤ 1 + pm := by linarith
  have h1 : C * (1 + c_m * pm) ≤ C * c_m * (1 + pm) := by
    have h_inner : 1 + c_m * pm ≤ c_m * (1 + pm) := by
      calc 1 + c_m * pm = 1 * 1 + c_m * pm := by ring
        _ ≤ c_m * 1 + c_m * pm := by nlinarith [hc_m_ge_one]
        _ = c_m * (1 + pm) := by ring
    calc C * (1 + c_m * pm) ≤ C * (c_m * (1 + pm)) :=
        mul_le_mul_of_nonneg_left h_inner (le_of_lt hC)
      _ = C * c_m * (1 + pm) := by ring
  have h2 : C * c_m * K ≤ C * c_m * K * (1 + pm) := by
    have h_prod_nn : 0 ≤ C * c_m * K := by positivity
    calc C * c_m * K = C * c_m * K * 1 := by ring
      _ ≤ C * c_m * K * (1 + pm) := mul_le_mul_of_nonneg_left hpm_ge_one h_prod_nn
  calc C * (1 + c_m * pm) + C * c_m * K
      ≤ C * c_m * (1 + pm) + C * c_m * K * (1 + pm) := by linarith
    _ = (C * c_m + C * c_m * K) * (1 + pm) := by ring
    _ = C * c_m * (1 + K) * (1 + pm) := by ring
    _ ≤ C * c_m * (2 + K) * (1 + pm) := by nlinarith [hC, hc_m_pos, hK_nn, hpm_ge_one]
    _ ≤ (C * c_m * (2 + K) + 1) * (1 + pm) := by nlinarith [hC, hc_m_pos, hK_nn, hpm_ge_one]

/-- `poly_growth_final_algebra` with `c_m = powerCoeff m` and `pm = y ^ m`, for `m ≥ 0` and
`y ≥ 0`. -/
lemma poly_growth_final_algebra' (C K m : ℝ) (y : ℝ)
    (hC : 0 < C) (hm : 0 ≤ m) (hK_nn : 0 ≤ K) (hy : 0 ≤ y) :
    let c_m := powerCoeff m
    let pm := y^m
    C * (1 + c_m * pm) + C * c_m * K ≤ (C * c_m * (2 + K) + 1) * (1 + pm) := by
  intro c_m pm
  have hc_m_pos := powerCoeff_pos m hm
  have hc_m_ge_one := powerCoeff_ge_one m hm
  have hpm_nn : 0 ≤ pm := Real.rpow_nonneg hy m
  exact poly_growth_final_algebra C c_m K pm hC hc_m_pos hc_m_ge_one hK_nn hpm_nn

/-! ## Higher power bounds for ρ -/

/-- `|ρ^k| ≤ 1` when `|ρ| ≤ 1` and `k ∈ ℕ`. -/
lemma abs_pow_le_one_of_abs_le_one (ρ : ℝ) (k : ℕ) (hρ : |ρ| ≤ 1) : |ρ^k| ≤ 1 := by
  rw [abs_pow]
  calc |ρ|^k ≤ 1^k := pow_le_pow_left₀ (abs_nonneg _) hρ k
    _ = 1 := by ring

/-- `|ρ³| ≤ 1` when `|ρ| ≤ 1`. -/
lemma abs_cube_le_one_of_abs_le_one (ρ : ℝ) (hρ : |ρ| ≤ 1) : |ρ^3| ≤ 1 :=
  abs_pow_le_one_of_abs_le_one ρ 3 hρ

/-- `|ρ⁴| ≤ 1` when `|ρ| ≤ 1`. -/
lemma abs_fourth_le_one_of_abs_le_one (ρ : ℝ) (hρ : |ρ| ≤ 1) : |ρ^4| ≤ 1 :=
  abs_pow_le_one_of_abs_le_one ρ 4 hρ

/-- `|ouRho t ^ k| ≤ 1` for `t > 0`. -/
lemma ouRho_pow_abs_le_one (t : ℝ) (ht : 0 < t) (k : ℕ) : |ouRho t ^ k| ≤ 1 :=
  abs_pow_le_one_of_abs_le_one (ouRho t) k (ouRho_abs_le_one t ht)

end

end Gaussian.OUParameterHelpers
