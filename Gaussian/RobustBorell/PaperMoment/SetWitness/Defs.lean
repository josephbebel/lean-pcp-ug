import Gaussian.RobustBorell.PaperMoment.QuantArithmetic
import Gaussian.RobustBorell.PaperMoment.QuantLowerBounds
import Gaussian.RobustBorell.PaperMoment.CloseTRDefs
import Gaussian.RobustBorell.PaperMoment.CloseTRLower
import Gaussian.RobustBorell.PaperMoment.CloseTRMonotone

/-!
# Parameter choices for the set theorem

The parameters of the paper's proof of the set robust theorem: the base time `t₀ = -log ρ`, the
top time `(1+α) t₀`, `β = 1/(6 k_t(t₀)²)`, `r = β/(1+β)`, the transferred deficit
`Δ = (δ + η)/(t₁ - t₀)`, and the deficit parameter `δ' = (Δ / K_min)^r` with the explicit lower
bound `K_min` for `K(t)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The base time `t₀ = -log ρ`, at which `e^{-t₀} = ρ`. -/
noncomputable def section6_paperBaseTime (ρ : ℝ) : ℝ :=
  -Real.log ρ

/-- The top time `(1 + α) t₀` of the time interval used in Section 6. -/
noncomputable def section6_paperTopTime (α ρ : ℝ) : ℝ :=
  (1 + α) * section6_paperBaseTime ρ

/-- The parameter `β = 1 / (6 k_t(t₀)²)` at the base time `t₀`. -/
noncomputable def section6_paperBeta (ρ : ℝ) : ℝ :=
  1 / (6 * (k_t (section6_paperBaseTime ρ)) ^ 2)

/-- The exponent `r = β / (1 + β)` used in the deficit parameter `δ' = (Δ / K)^r`. -/
noncomputable def section6_paperR (ρ : ℝ) : ℝ :=
  section6_paperBeta ρ / (1 + section6_paperBeta ρ)

/-- The transferred deficit `Δ = (δ + η) / (t₁ - t₀)`, with `t₁ = (1+α) t₀` the top time. -/
noncomputable def section6_paperDelta (α ρ δ η : ℝ) : ℝ :=
  (δ + η) / (section6_paperTopTime α ρ - section6_paperBaseTime ρ)

/-- The deficit parameter `δ' = (Δ / K_min)^r`, where `K_min` is the lower bound
`section6_K_paperMoment_simplified_lower` with variance bound `Vmin = (1/2 - η)²` (the mean-`1/2`
case). -/
noncomputable def section6_paperMomentDeltaPrimeKmin
    (ρ r tLeft η Δ : ℝ) : ℝ :=
  (Δ / section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2)) ^ r

/-- The deficit parameter `δ' = (Δ / K_min)^r` for mean `μ`, with variance bound
`Vmin = (2μ(1-μ) - η)²`. -/
noncomputable def section6_paperMomentDeltaPrimeKmin_of_mean
    (ρ r tLeft μ η Δ : ℝ) : ℝ :=
  (Δ / section6_K_paperMoment_simplified_lower ρ r tLeft ((2 * μ * (1 - μ) - η) ^ 2)) ^ r

end

end Gaussian.RobustBorell
