import Gaussian.Calculus.Gradient.Basic

/-!
# The Ornstein–Uhlenbeck generator

`L g = Δg - ⟨x, ∇g⟩`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- The Ornstein–Uhlenbeck generator applied to `g`:
`L g(x) = Δg(x) - ⟨x, ∇g(x)⟩ = Σᵢ (∂²g/∂xᵢ² - xᵢ · ∂g/∂xᵢ)`, with the second derivative taken as
`iteratedFDeriv ℝ 2 g x ![eᵢ, eᵢ]`. -/
noncomputable def ouGenerator {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] - x i * gradient' g x i)

end Gaussian
