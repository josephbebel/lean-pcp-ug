import Gaussian.CDF.Monotone

/-!
# Conditional CDF of the bivariate Gaussian

The conditional CDF `P[Y ≤ b | X = x] = Φ((b - ρx)/√(1-ρ²))` of the standard bivariate
Gaussian with correlation `ρ`, and its monotonicity in `x` for `ρ > 0`.
-/

namespace Gaussian
/-- The conditional CDF of the bivariate Gaussian, `Φ((b - ρx)/√(1-ρ²))`.

For the coupling `Y = ρX + √(1-ρ²)Z` with independent `X, Z ~ N(0,1)`:
  `P[Y ≤ b | X = x] = P[ρx + √(1-ρ²)Z ≤ b] = Φ((b - ρx)/√(1-ρ²))`. -/
noncomputable def conditionalCDF_bivariate (ρ b x : ℝ) : ℝ :=
  stdNormalCDF ((b - ρ * x) / Real.sqrt (1 - ρ^2))

/-- For `0 < ρ < 1`, the conditional CDF is antitone in `x`: a larger `x` gives a smaller
`(b - ρx)/√(1-ρ²)`. -/
lemma conditionalCDF_antitone (ρ b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Antitone (conditionalCDF_bivariate ρ b) := by
  intro x₁ x₂ hx
  unfold conditionalCDF_bivariate
  apply stdNormalCDF_strictMono.monotone
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  -- `b - ρ * x₂ ≤ b - ρ * x₁`, since `x₁ ≤ x₂` and `ρ > 0`
  have h1 : ρ * x₁ ≤ ρ * x₂ := mul_le_mul_of_nonneg_left hx (le_of_lt hρ.1)
  linarith
end Gaussian
