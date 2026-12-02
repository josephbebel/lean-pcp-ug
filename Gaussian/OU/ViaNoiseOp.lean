import Gaussian.NoiseOp.Basic

/-!
# The Ornstein–Uhlenbeck operator via the noise operator

The Ornstein–Uhlenbeck semigroup is the Gaussian noise operator at correlation `e^{-t}`:
`ornsteinUhlenbeck t f = U_{e^{-t}} f`.
-/

namespace Gaussian

variable {n : ℕ}

/-- The Ornstein–Uhlenbeck operator `P_t`, equation (1.6) of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*: for `f : ℝⁿ → ℝ`,
`(P_t f)(x) = E_Z[f(e^{-t} x + √(1 - e^{-2t}) Z)]` with `Z` standard Gaussian, defined as the
noise operator `gaussianNoiseOp n (e^{-t}) f`. -/
noncomputable def ornsteinUhlenbeck (t : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  gaussianNoiseOp n (Real.exp (-t)) f x

end Gaussian
