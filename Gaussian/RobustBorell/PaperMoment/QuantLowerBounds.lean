import Gaussian.RobustBorell.PaperMoment.QuantArithmetic

/-!
# Simplified lower bound for `K(t)`

`section6_K_paperMoment_simplified_lower ρ r tLeft Vmin` is an explicit lower bound for the
Section 6 constant `K(t)` in terms of a lower bound `Vmin` on the variance.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The lower bound
`(ρ / (2π √(1-ρ²))) · (√6)^{-(1-r)/r} · (c · Vmin)^{E}` for the Section 6 constant
`section6_K_paperMoment`, where `c = reverseHolderConst`, `Vmin` is a lower bound for the
variance and `E = section6_paperMomentExponentUpper ρ tLeft` bounds the variance exponent. -/
noncomputable def section6_K_paperMoment_simplified_lower
    (ρ r tLeft Vmin : ℝ) : ℝ :=
  (ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    ((Real.sqrt 6) ^ (-(1 - r) / r) *
      (c * Vmin) ^ (section6_paperMomentExponentUpper ρ tLeft))


end

end Gaussian.RobustBorell
