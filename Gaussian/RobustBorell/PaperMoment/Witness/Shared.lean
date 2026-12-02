import Gaussian.RobustBorell.PaperMoment.SetWitness.Defs
import Gaussian.RobustBorell.PaperMoment.SetWitness.Lower
import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities
import Gaussian.RobustBorell.PaperMoment.SetWitness.Bridge
import Gaussian.RobustBorell.TimeReversal.SmallS.SetFinish

/-!
# Shared deterministic witness expressions for the set theorem

This file names the deterministic expressions that occur repeatedly in the last steps of the
proof of the set version of the robust noise stability theorem in Mossel–Neeman:

* the same-time prefactor multiplying the Section 6 witness,
* the time-reversal right-hand side `8 * max ...`,
* the small-`s` time-reversal right-hand side,
* and basic nonnegativity lemmas for these quantities.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- The prefactor `(1 + max (8 (2π)^{-1/2} / √(1 - e^{-2(t₀+s)})) 8)^(1/(1+α))` that multiplies
the Section 6 witness in the same-time bound. -/
abbrev section6SameTimePrefactor
    (t₀ s α : ℝ) : ℝ :=
  (1 + max
        ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α))

/-- The time-reversal bound `8 · max ε ((e^{2t₀} - 1)^{1/4} · √ε)` for a closeness `ε`, with
`t₀ = -log ρ` the base time. -/
abbrev section6TimeRevRHS
    (ρ εcloseTR : ℝ) : ℝ :=
  8 * max εcloseTR
    ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
      Real.sqrt εcloseTR)

/-- The time-reversal bound `8 · max w ((e^{2t₀} - 1)^{1/4} · √w)` applied to the small-`s`
witness `w = smallSSetWitnessMeanHalf t₀ ε δ` for sets of measure `1/2`. -/
abbrev section6SmallSTimeRevRHS
    (ρ εcloseTR δ : ℝ) : ℝ :=
  8 * max
      (smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ)
      ((Real.exp (2 * section6_paperBaseTime ρ) - 1) ^ ((1 : ℝ) / 4) *
        Real.sqrt (smallSSetWitnessMeanHalf (section6_paperBaseTime ρ) εcloseTR δ))

lemma section6SameTimePrefactor_nonneg
    (t₀ s α : ℝ) :
    0 ≤ section6SameTimePrefactor t₀ s α := by
  dsimp [section6SameTimePrefactor]
  exact Real.rpow_nonneg (by positivity) _

lemma section6_paperSameTimeWitnessKminMixed_paper_nonneg
    (η ρ t₀ α δ : ℝ) :
    0 ≤ section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  unfold section6_paperSameTimeWitnessKminMixed_paper
    section6_paperMomentCloseTRKmin_paper section6_paperMomentCloseTR_paper
  exact Real.rpow_nonneg
    (section6_paperMomentEclose_nonneg (η := min η (1 / 4 : ℝ)) (ρ := ρ)
      (t := t₀) (r := section6_paperR ρ)
      (δPrime := section6_paperMomentDeltaPrimeKmin ρ (section6_paperR ρ)
        (section6_paperBaseTime ρ) (min η (1 / 4 : ℝ))
        (section6_paperDelta α ρ δ η))) _

end
