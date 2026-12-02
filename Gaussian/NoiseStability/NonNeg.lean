import Gaussian.NoiseStability.Basic

/-!
# Nonnegativity of noise stability

`Stab_ρ(f) ≥ 0` when `f ≥ 0`.
-/

namespace Gaussian
/-- Gaussian noise stability is non-negative for non-negative functions. -/
lemma gaussianNoiseStability_nonneg (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ gaussianNoiseStability n ρ f := by
  unfold gaussianNoiseStability
  apply MeasureTheory.integral_nonneg
  intro xy
  apply mul_nonneg (hf _) (hf _)
end Gaussian
