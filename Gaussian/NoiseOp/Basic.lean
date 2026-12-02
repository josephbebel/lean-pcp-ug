import Mathlib.Probability.Distributions.Gaussian.Real
import Gaussian.Measure.Basic
import Gaussian.Measure.Mean

/-!
# The Gaussian noise operator

`gaussianNoiseOp n ρ f x = E_Z[f(ρx + √(1-ρ²)Z)]` for `Z ~ γⁿ`, the Ornstein–Uhlenbeck
semigroup in the correlation parameterization `ρ = e^{-t}`.
-/

namespace Gaussian
/-- The Ornstein–Uhlenbeck noise operator `U_ρ` on Gaussian space:
  `U_ρ f(x) = E_Z[f(ρx + √(1-ρ²)Z)]`, where `Z ~ N(0,1)ⁿ`.

For `ρ ∈ (0,1]` this is the Ornstein–Uhlenbeck semigroup `P_t` at time `t` with `ρ = e^{-t}`.
It expresses Gaussian noise stability in operator form: `Stab_ρ(f) = E_X[f(X) · U_ρ f(X)]`. -/
noncomputable def gaussianNoiseOp (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∫ (z : Fin n → ℝ), f (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i) ∂_root_.gaussianPi n
end Gaussian
