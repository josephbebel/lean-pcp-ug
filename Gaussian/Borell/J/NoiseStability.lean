import Gaussian.Bivariate.Defs
import Gaussian.Borell.J.Basic

/-!
# Noise stability with the `J` functional

The two-function functional `E_ρ[J(f(X), g(Y); ρ)]` appearing on the left of the functional
Borell inequality (Theorem 1.2 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*).
-/

namespace Gaussian
/-- The two-function noise stability with Borell's `J`: `E[J(f(X), g(Y); ρ)]`, where
`(X, Y)` is a pair of `ρ`-correlated standard Gaussian vectors in `ℝⁿ` (coordinatewise
independent `ρ`-correlated pairs). -/
noncomputable def gaussianNoiseStabilityJ' (n : ℕ) (ρ : ℝ) (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  ∫ (xy : Fin n → ℝ × ℝ), borellJ (f (fun i => (xy i).1)) (g (fun i => (xy i).2)) ρ ∂μn

/-- `gaussianNoiseStabilityJ' n` with the dimension `n` implicit. -/
noncomputable abbrev gaussianNoiseStabilityJ {n : ℕ} := @gaussianNoiseStabilityJ' n
end Gaussian
