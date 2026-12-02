import Gaussian.RobustBorell.PaperMoment.QuantArithmetic

/-!
# The Section 6 error quantities `Eclose` and `closeTR`

This file defines two error quantities from Section 6 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*. `section6_paperMomentEclose η ρ t r δ'` is the error
`√η + (2π)^{-1/2} · √(1/(4(1-ρ))) · √(((2 k_t t)²)^{1-r} · δ')` of the smoothed-halfspace
approximation produced by Section 6. The time-reversal closeness is
`closeTR = Eclose^(1/(1+α))` (`section6_paperMomentCloseTR_paper`), and
`section6_paperMomentCloseTR` is the larger variant `(Eclose + √Eclose)^(1/(1+α))`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The Section 6 approximation error
`√η + (2π)^{-1/2} · √(1/(4(1-ρ))) · √(((2 k_t t)²)^{1-r} · δ')`, where `η` is the
regularization error, `k_t t = (e^{2t} - 1)^{-1/2}` and `δ'` is the deficit parameter. -/
noncomputable def section6_paperMomentEclose
    (η ρ t r δPrime : ℝ) : ℝ :=
  Real.sqrt η +
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (1 / (4 * (1 - ρ))) *
        Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime))

/-- The coarse time-reversal closeness `(Eclose + √Eclose)^(1/(1+α))`, an upper bound for
`section6_paperMomentCloseTR_paper` when `Eclose ≥ 0`. -/
noncomputable def section6_paperMomentCloseTR
    (η ρ t r δPrime α : ℝ) : ℝ :=
  (section6_paperMomentEclose η ρ t r δPrime +
      Real.sqrt (section6_paperMomentEclose η ρ t r δPrime)) ^ (1 / (1 + α))

/-- The time-reversal closeness `Eclose^(1/(1+α))` of Section 6. It comes from the partial
pull-back step, which bounds one `L²`-squared error by another as `ε_t ≤ ε_s^(1/(1+α))`. -/
noncomputable def section6_paperMomentCloseTR_paper
    (η ρ t r δPrime α : ℝ) : ℝ :=
  (section6_paperMomentEclose η ρ t r δPrime) ^ (1 / (1 + α))

end

end Gaussian.RobustBorell
