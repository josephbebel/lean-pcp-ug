import Mathlib.Tactic

/-!
# Square roots of even powers of `σ⁻¹`

`√(σ⁻¹ ^ (2m)) = σ⁻¹ ^ m` for `0 < σ`, and a variant divided by `σ`.
-/

namespace Invariance.FKMW

section

section

lemma sqrt_inv_pow_even
    {σ : ℝ} (hσ_pos : 0 < σ) (m : ℕ) :
    Real.sqrt ((σ⁻¹ : ℝ) ^ (2 * m : ℕ)) = (σ⁻¹ : ℝ) ^ m := by
  have hnonneg : 0 ≤ (σ⁻¹ : ℝ) ^ m := by
    positivity
  have hpow : (σ⁻¹ : ℝ) ^ (2 * m : ℕ) = ((σ⁻¹ : ℝ) ^ m) ^ (2 : ℕ) := by
    simp [pow_mul, Nat.mul_comm]
  calc
    Real.sqrt ((σ⁻¹ : ℝ) ^ (2 * m : ℕ))
        = Real.sqrt (((σ⁻¹ : ℝ) ^ m) ^ (2 : ℕ)) := by rw [hpow]
    _ = |(σ⁻¹ : ℝ) ^ m| := by
          simpa [pow_two] using (Real.sqrt_sq_eq_abs ((σ⁻¹ : ℝ) ^ m))
    _ = (σ⁻¹ : ℝ) ^ m := by
          rw [abs_of_nonneg hnonneg]

lemma sqrt_inv_pow_even_div_sigma
    {σ : ℝ} (hσ_pos : 0 < σ) (m : ℕ) :
    Real.sqrt ((σ⁻¹ : ℝ) ^ (2 * m : ℕ)) / σ = (σ⁻¹ : ℝ) ^ (m + 1) := by
  calc
    Real.sqrt ((σ⁻¹ : ℝ) ^ (2 * m : ℕ)) / σ = ((σ⁻¹ : ℝ) ^ m) / σ := by
      rw [sqrt_inv_pow_even hσ_pos m]
    _ = (σ⁻¹ : ℝ) ^ (m + 1) := by
      simp [div_eq_mul_inv, pow_succ, mul_comm]

end

end

end Invariance.FKMW
