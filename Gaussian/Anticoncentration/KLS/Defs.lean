import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-concave functions and lines

The predicates `IsLogConcaveFun` (on `ℝⁿ`) and `IsLogConcaveFunR` (on `ℝ`) for nonnegative
log-concave functions, and the parametrized line `lineMap`, used throughout the localization
(needle decomposition) argument.
-/

namespace Gaussian
section
namespace CarberyWright

noncomputable section

/-- A nonnegative log-concave function on `ℝⁿ`. -/
def IsLogConcaveFun {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧ ∀ (x y : Fin n → ℝ) (s t : ℝ), 0 < s → 0 < t → s + t = 1 →
    F x ^ s * F y ^ t ≤ F (s • x + t • y)

/-- A nonnegative log-concave function on `ℝ`. -/
def IsLogConcaveFunR (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ (x y s t : ℝ), 0 < s → 0 < t → s + t = 1 →
    f x ^ s * f y ^ t ≤ f (s * x + t * y)

/-- The parametrized line `τ ↦ p + τ • v` in `ℝⁿ`. -/
def lineMap {n : ℕ} (p v : Fin n → ℝ) (τ : ℝ) : Fin n → ℝ := p + τ • v

end

end CarberyWright
end
end Gaussian
