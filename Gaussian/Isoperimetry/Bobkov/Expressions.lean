import Gaussian.BakryLedoux.Velocity
open Finset

/-!
# Named expressions for the Bobkov functional

Names for the integrand `sqrt(I(u)² + ‖∇u‖²)` of Bobkov's functional, its radicand, the weight
`1 / sqrt(I(u)² + ‖∇u‖²)`, the functional `F(t)` along the Ornstein–Uhlenbeck semigroup, and the
weighted velocity. Here `I` is the Gaussian isoperimetric profile. Stating theorems with these
names avoids repeating long `let` blocks.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n : ℕ}

/-- The radicand in the Bobkov functional integrand, `I(u)^2 + ‖∇u‖^2`. -/
noncomputable def bobkovRadicandEuc (u : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  (gaussianIsoProfile (u x)) ^ 2 + (eGradNorm u x) ^ 2

/-- The Bobkov functional integrand `sqrt (I(u)^2 + ‖∇u‖^2)`. -/
noncomputable def bobkovFunctionalIntegrandEuc
    (u : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  Real.sqrt (bobkovRadicandEuc u x)

/-- The Bobkov functional integrand `sqrt(I(P_t f)² + ‖∇P_t f‖²)` at Ornstein–Uhlenbeck time
`t`. -/
noncomputable def bobkovOUFunctionalIntegrandEuc
    (f : GaussianSpaceEuc n → ℝ) (t : ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  bobkovFunctionalIntegrandEuc (ornsteinUhlenbeckEuc n t f) x

/-- The Bobkov semigroup functional `F(t) = ∫ sqrt(I(P_t f)^2 + ‖∇P_t f‖^2) dγ`. -/
noncomputable def bobkovSemigroupFunctionalEuc
    (f : GaussianSpaceEuc n → ℝ) : ℝ → ℝ := fun t =>
  ∫ x, bobkovOUFunctionalIntegrandEuc f t x ∂gaussianMeasureEuc n

/-- The Bobkov weight `1 / sqrt(I(u)^2 + ‖∇u‖^2)`, with zero at the degenerate locus. -/
noncomputable def bobkovWeightEuc (u : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  if bobkovRadicandEuc u x > 0 then 1 / Real.sqrt (bobkovRadicandEuc u x) else 0

/-- The weighted Bobkov velocity at Ornstein–Uhlenbeck time `t`: `bobkovVelocity f t x` times the
weight `bobkovWeightEuc (P_t f) x`. -/
noncomputable def bobkovVelocityWeightEuc
    (f : GaussianSpaceEuc n → ℝ) (t : ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  bobkovVelocity f t x * bobkovWeightEuc (ornsteinUhlenbeckEuc n t f) x

end Gaussian
