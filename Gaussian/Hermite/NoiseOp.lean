import Gaussian.Measure.Basic

/-! # The Gaussian noise operator

The noise (Ornstein–Uhlenbeck) operator `T_ρ f(x) = 𝔼_Z[f(ρx + √(1-ρ²)Z)]` on functions on
`ℝⁿ`, and its description as the conditional expectation of `f(Y)` given `X = x` for
`ρ`-correlated Gaussians. -/

namespace Gaussian
/-- The Gaussian noise operator `T_ρ` applied to a function `f`:
`T_ρ f(x) = 𝔼_Z[f(ρx + √(1-ρ²)Z)]` where `Z ~ N(0, I)`. -/
noncomputable def noiseOp (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ z, f (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i) ∂(_root_.gaussianPi n)

/-- The inner integral of the tower law for correlated Gaussians is the noise operator.

For `ρ`-correlated Gaussians `(X, Y)` with `Y = ρX + σZ`, where `σ = √(1-ρ²)` and `Z` is
independent of `X`, `𝔼_Z[g(Y) | X = x] = 𝔼_Z[g(ρx + σZ)] = T_ρ g(x)`. The statement holds by
definition of `noiseOp`. -/
lemma conditional_expectation_eq_noiseOp (g : (Fin n → ℝ) → ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    ∫ z, g (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i) ∂(_root_.gaussianPi n) = noiseOp ρ g x := by
  rfl
end Gaussian
