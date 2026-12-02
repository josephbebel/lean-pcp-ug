import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Gaussian.Bivariate.Defs

/-!
# Gaussian noise stability

The noise stability `Stab_ρ(f) = E[f(X) f(Y)]` of `f : ℝⁿ → ℝ` for `ρ`-correlated standard
Gaussians `(X, Y)`, and its version `gaussianNoiseStabilitySet'` for sets.
-/

namespace Gaussian
open Classical

/-- Gaussian noise stability of `f : ℝⁿ → ℝ`: `Stab_ρ(f) = E[f(X) f(Y)]`, where the coordinate
pairs `(Xᵢ, Yᵢ)` are independent and each is drawn from `bivariateGaussian ρ`, so that `X` and `Y`
are `ρ`-correlated standard Gaussians.

In the Hermite expansion, `Stab_ρ(f) = ∑_α ρ^|α| ⟨f, H_α⟩²` with `H_α` the normalized
multivariate Hermite polynomials. This is the Gaussian analogue of `booleanNoiseStability` and
`sliceNoiseStability`. -/
noncomputable def gaussianNoiseStability (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn

/-- The indicator `1_A : ℝⁿ → ℝ` of a set `A`, equal to `1` on `A` and `0` off it. -/
noncomputable def setIndicator' (A : Set (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  fun x => if x ∈ A then 1 else 0

/-- Noise stability of a set: `Stab_ρ(A) = Pr[X ∈ A, Y ∈ A]` for `ρ`-correlated standard
Gaussians `(X, Y)`, defined as `gaussianNoiseStability` of the indicator `setIndicator' A`. -/
noncomputable def gaussianNoiseStabilitySet' (n : ℕ) (A : Set (Fin n → ℝ)) (ρ : ℝ) : ℝ :=
  gaussianNoiseStability n ρ (setIndicator' A)

/-- Notation for `gaussianNoiseStabilitySet'`, with `n` implicit. -/
noncomputable abbrev gaussianNoiseStabilitySet {n : ℕ} := @gaussianNoiseStabilitySet' n
end Gaussian
