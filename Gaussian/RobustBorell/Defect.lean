import Gaussian.Borell.J.NoiseStability

/-!
# The one-function Borell deficit `δ(f,f)`

The deficit of Mossel–Neeman, *Robust optimality of Gaussian noise stability*:

`δ(f,f; ρ) := J(1/2, 1/2; ρ) - E_ρ[J(f(X), f(Y); ρ)]`,

which expresses the near-optimality hypothesis of the robust theorem as a single quantity.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The one-function deficit `δ(f,f) = J(1/2, 1/2; ρ) - E_ρ[J(f(X), f(Y); ρ)]` at correlation `ρ`,
meaningful for `f` of Gaussian mean `1/2`. -/
noncomputable def borellDefect1Func (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  borellJ (1 / 2 : ℝ) (1 / 2 : ℝ) ρ - gaussianNoiseStabilityJ' n ρ f f

lemma near_opt_of_borellDefect1Func
    (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) :
    gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1 / 2 : ℝ) (1 / 2 : ℝ) ρ - borellDefect1Func n ρ f := by
  simp [borellDefect1Func, sub_eq_add_neg, add_left_comm, add_comm]

end

end OneFunc

end Gaussian.RobustBorell
