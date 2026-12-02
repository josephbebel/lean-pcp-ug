import Gaussian.Hypercontractivity.Contractions
import Gaussian.NoiseStability.Basic

/-!
# Gaussian noise stability: Cauchy–Schwarz bounds

For `ρ² ≤ 1` and `f ∈ L²(γⁿ)`, `|Stab_ρ(f)| ≤ ‖f‖₂²`, derived from the `L²` Cauchy–Schwarz
inequality for `gaussianExpectation`.
-/

namespace Gaussian

open scoped BigOperators ENNReal InnerProductSpace
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- Noise stability is the correlated-pair expectation of `f(x) f(y)`. -/
lemma gaussianNoiseStability_eq_gaussianExpectation
    (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) :
    gaussianNoiseStability n ρ f =
      gaussianExpectation (n := n) ρ (fun x y => f x * f y) := by
  simp [gaussianNoiseStability, gaussianExpectation]

lemma abs_gaussianNoiseStability_le_mul_norm
    (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    |gaussianNoiseStability n ρ f| ≤ ‖hf.toLp f‖ * ‖hf.toLp f‖ := by
  have hcs :=
    Gaussian.abs_gaussianExpectation_mul_le_mul_norm (n := n) (ρ := ρ) hρ f f hf hf
  simpa [gaussianNoiseStability_eq_gaussianExpectation (n := n) (ρ := ρ) f] using hcs

/-- For `ρ² ≤ 1` and `f ∈ L²(γⁿ)`, `|Stab_ρ(f)| ≤ ‖f‖₂²`. -/
lemma abs_gaussianNoiseStability_le_sq_norm
    (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    |gaussianNoiseStability n ρ f| ≤ ‖hf.toLp f‖ ^ (2 : ℕ) := by
  have h := abs_gaussianNoiseStability_le_mul_norm (n := n) (ρ := ρ) hρ f hf
  -- `‖f‖ * ‖f‖ = ‖f‖^2`.
  simpa [pow_two] using h

end
