import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities
import Gaussian.RobustBorell.PaperMoment.Witness.Shared
import Gaussian.RobustBorell.TimeReversal.SmallS.SetFinish
import Gaussian.Measure.L2Distance
import Gaussian.NoiseStability.Basic

/-!
# The explicit time-reversal witness

`ExplicitTimeReversalWitness A ρ α t₀ η δ` (and its general-mean form) records the output of the
time-reversal argument for sets in Mossel–Neeman, *Robust optimality of Gaussian noise
stability*: a halfspace `H = {⟨a,x⟩ ≥ b}` of the same Gaussian measure as `A`, a time
`t₀ ∈ (t_base, t_top)` and a shift `s ≥ 0` such that one of three cases holds, where
`t = t_base`:

* `s = 0`: `P_t 1_A` and `P_{t+s} 1_H` are `εcloseTR`-close in `L²`, and
  `γ(A △ H) ≤ 8 max(εcloseTR, (e^{2t}-1)^{1/4} √εcloseTR)` (Proposition 5.1 of the paper);
* `0 < s`: the same `L²` bound, and the symmetric-difference bound with `εcloseTR` replaced by the
  small-`s` quantity `smallSSetWitness` (Proposition 5.3);
* the noise stability of `A` is at most `J + εcloseTR`, with only the trivial bound `γ(A △ H) ≤ 1`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The time-reversal witness for a set `A` of Gaussian measure `μ`: a halfspace
`H = {⟨a,x⟩ ≥ b}` with `γ(H) = μ`, a time `t₀` in
`(section6_paperBaseTime ρ, section6_paperTopTime α ρ)`, a shift `s ≥ 0` and a number `εcloseTR`
satisfying one of the three cases of the module docstring (with `J = J(μ, μ; ρ)`). Here
`εcloseTR` is existentially quantified and unconstrained, so the third case holds for any large
`εcloseTR`; and `η` is unused. -/
abbrev ExplicitTimeReversalWitnessOfMean
    (A : Set (Fin n → ℝ)) (μ ρ α t₀ η δ : ℝ) : Prop :=
  let _η := η
  ∃ (a : Fin n → ℝ) (b s εcloseTR : ℝ),
    section6_paperBaseTime ρ < t₀ ∧
    t₀ < section6_paperTopTime α ρ ∧
    0 ≤ s ∧
    gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = μ ∧
    ((s = 0 ∧
        l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
          εcloseTR ∧
        gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
          8 * max εcloseTR
            ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt εcloseTR)) ∨
      ((0 < s ∧
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
            εcloseTR ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
            8 * max
              (smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ)
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt (smallSSetWitness (section6_paperBaseTime ρ) μ μ εcloseTR δ)))) ∨
        (gaussianNoiseStabilitySet (n := n) A ρ ≤ borellJ μ μ ρ + εcloseTR ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1))

/-- The time-reversal witness for a set `A` of Gaussian measure `1/2`: as
`ExplicitTimeReversalWitnessOfMean` with `μ = 1/2`, except that `εcloseTR` is fixed to
`section6SameTimePrefactor t₀ s α * section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ`, and
the third case reads `S_ρ(A) ≤ 1/4 + εcloseTR/2`. -/
abbrev ExplicitTimeReversalWitness
    (A : Set (Fin n → ℝ)) (ρ α t₀ η δ : ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (b s εcloseTR : ℝ),
    section6_paperBaseTime ρ < t₀ ∧
    t₀ < section6_paperTopTime α ρ ∧
    0 ≤ s ∧
    gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = (1 / 2 : ℝ) ∧
    εcloseTR =
        section6SameTimePrefactor t₀ s α *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ ∧
    ((s = 0 ∧
        l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
          εcloseTR ∧
        gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
          8 * max εcloseTR
            ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
              Real.sqrt εcloseTR)) ∨
      ((0 < s ∧
          l2Dist (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n ((section6_paperBaseTime ρ) + s)
                (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
            εcloseTR ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
            8 * max
              (smallSSetWitness (section6_paperBaseTime ρ) (1 / 2 : ℝ) (1 / 2 : ℝ) εcloseTR δ)
              ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
                Real.sqrt
                  (smallSSetWitness
                    (section6_paperBaseTime ρ) (1 / 2 : ℝ) (1 / 2 : ℝ) εcloseTR δ)))) ∨
        (gaussianNoiseStabilitySet (n := n) A ρ ≤ (1 / 4 : ℝ) + εcloseTR / 2 ∧
          gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ 1))

end

end Gaussian.RobustBorell
