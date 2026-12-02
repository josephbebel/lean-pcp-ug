import Gaussian.Borell.J.Basic
import Gaussian.Bivariate.Plackett.Monotonicity

/-!
# Lower bound `J(μ, μ; ρ) ≥ μ²`

For `0 < ρ < 1`, the Gaussian FKG inequality gives `μ² ≤ J(μ, μ; ρ)`.
-/

namespace Gaussian
open Gaussian
/-- `μ² ≤ J(μ, μ; ρ)` for `0 ≤ μ ≤ 1` and `0 < ρ < 1`.

For `0 < μ < 1` this says that two `ρ`-correlated standard Gaussians both fall below the
`μ`-quantile with probability at least the product `μ²` of the marginals: the Gaussian FKG
inequality for quadrants (`gaussian_fkg_rectangle`). The cases `μ = 0, 1` are direct. -/
lemma borellJ_ge_sq (μ ρ : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (hρ : 0 < ρ ∧ ρ < 1) :
    μ^2 ≤ borellJ μ μ ρ := by
  unfold borellJ
  by_cases hμ0 : μ ≤ 0
  · -- μ = 0 case: 0² = 0 ≤ 0
    have hμ_eq : μ = 0 := le_antisymm hμ0 hμ.1
    simp [hμ_eq]
  · push Not at hμ0
    by_cases hμ1 : 1 ≤ μ
    · -- μ = 1 case: 1² = 1 ≤ 1
      have hμ_eq : μ = 1 := le_antisymm hμ.2 hμ1
      subst hμ_eq
      norm_num
    · -- Case 0 < μ < 1
      have h1 : ¬(μ ≤ 0 ∨ μ ≤ 0) := by push Not; exact ⟨hμ0, hμ0⟩
      have h3 : ¬(1 ≤ μ) := hμ1
      simp only [h1, h3, ↓reduceIte]
      -- Gaussian FKG inequality for quadrants
      let t := stdNormalQuantile μ
      have h_cdf : stdNormalCDF t = μ := stdNormalQuantile_spec μ hμ0 (not_le.mp hμ1)
      calc μ^2 = μ * μ := sq μ
        _ = stdNormalCDF t * stdNormalCDF t := by rw [h_cdf]
        _ ≤ (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Iic t) :=
            gaussian_fkg_rectangle ρ t t hρ
end Gaussian
