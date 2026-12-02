import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.PolynomialBound

/-!
# Growth of composed multivariate Hermite polynomials

For fixed `ρ, σ` there is `C > 0` with `‖H_β(ρx + σz)‖ ≤ C ∏ᵢ (1 + (|xᵢ| + |zᵢ|)^{βᵢ})` for all
`x, z` (`hermiteMulti_composed_bound`).
-/

namespace Gaussian
open Polynomial

/-- **Composed Hermite polynomial bound**: for fixed `ρ, σ` there is `C > 0` with
`‖H_β(ρx + σz)‖ ≤ C ∏ᵢ (1 + (|xᵢ| + |zᵢ|)^{βᵢ})` for all `x, z`.

The proof combines the growth bound `‖H_β(y)‖ ≤ C₀ ∏ᵢ (1 + |yᵢ|^{βᵢ})` with
`|ρxᵢ + σzᵢ| ≤ M (|xᵢ| + |zᵢ|)` for `M = max(|ρ|, |σ|, 1)`, giving `C = C₀ (2M)^{|β|}`. -/
lemma hermiteMulti_composed_bound (β : Fin n → ℕ) (ρ σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z : Fin n → ℝ,
      ‖hermiteMulti β (fun i => ρ * x i + σ * z i)‖ ≤ C * ∏ i, (1 + (|x i| + |z i|)^(β i)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hermiteMulti_polynomial_bound β
  set M := max (max |ρ| |σ|) 1 with hM_def
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_ge_1 : 1 ≤ M := le_max_right _ _
  have hρ_le : |ρ| ≤ M := le_trans (le_max_left |ρ| |σ|) (le_max_left _ _)
  have hσ_le : |σ| ≤ M := le_trans (le_max_right |ρ| |σ|) (le_max_left _ _)
  use C₀ * (2 * M)^(∑ i, β i)
  constructor
  · positivity
  · intro x z
    -- `|ρxᵢ + σzᵢ| ≤ M (|xᵢ| + |zᵢ|)`
    have h_arg_bound : ∀ i, |ρ * x i + σ * z i| ≤ M * (|x i| + |z i|) := by
      intro i
      have h1 : |ρ * x i + σ * z i| ≤ |ρ| * |x i| + |σ| * |z i| := by
        calc |ρ * x i + σ * z i| ≤ |ρ * x i| + |σ * z i| := abs_add_le _ _
          _ = |ρ| * |x i| + |σ| * |z i| := by rw [abs_mul, abs_mul]
      calc |ρ * x i + σ * z i|
          ≤ |ρ| * |x i| + |σ| * |z i| := h1
        _ ≤ M * |x i| + M * |z i| := by
            have h2 : |ρ| * |x i| ≤ M * |x i| := mul_le_mul_of_nonneg_right hρ_le (abs_nonneg _)
            have h3 : |σ| * |z i| ≤ M * |z i| := mul_le_mul_of_nonneg_right hσ_le (abs_nonneg _)
            linarith
        _ = M * (|x i| + |z i|) := by ring
    calc ‖hermiteMulti β (fun i => ρ * x i + σ * z i)‖
        ≤ C₀ * ∏ i, (1 + |ρ * x i + σ * z i|^(β i)) := hC₀ _
      _ ≤ C₀ * ∏ i, (1 + (M * (|x i| + |z i|))^(β i)) := by
          gcongr with i _
          exact h_arg_bound i
      _ ≤ C₀ * ∏ i, ((2 * M)^(β i) * (1 + (|x i| + |z i|)^(β i))) := by
          gcongr with i _
          -- `1 + (Ma)^k ≤ (2M)^k (1 + a^k)` for `M ≥ 1`, `a ≥ 0`
          have ha : 0 ≤ |x i| + |z i| := by positivity
          calc 1 + (M * (|x i| + |z i|))^(β i)
              = 1 + M^(β i) * (|x i| + |z i|)^(β i) := by rw [mul_pow]
            _ ≤ M^(β i) + M^(β i) * (|x i| + |z i|)^(β i) := by
                have : (1 : ℝ) ≤ M^(β i) := one_le_pow₀ hM_ge_1
                linarith
            _ = M^(β i) * (1 + (|x i| + |z i|)^(β i)) := by ring
            _ ≤ (2 * M)^(β i) * (1 + (|x i| + |z i|)^(β i)) := by
                gcongr
                linarith
      _ = C₀ * (∏ i, (2 * M)^(β i)) * ∏ i, (1 + (|x i| + |z i|)^(β i)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = C₀ * (2 * M)^(∑ i, β i) * ∏ i, (1 + (|x i| + |z i|)^(β i)) := by
          rw [← Finset.prod_pow_eq_pow_sum]
end Gaussian
