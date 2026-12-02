import Gaussian.OU.Basic

/-!
# Measurability of the Ornstein–Uhlenbeck semigroup

`P_t f` is measurable when `f` is.
-/

namespace Gaussian

/-- The Ornstein–Uhlenbeck semigroup preserves measurability: `P_t f` is measurable when `f` is. -/
lemma measurable_ornsteinUhlenbeck' {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) :
    Measurable (ornsteinUhlenbeck' n t f) :=
  Gaussian.measurable_ornsteinUhlenbeck'_core t f hf

end Gaussian
