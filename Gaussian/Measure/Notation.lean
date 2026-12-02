import Gaussian.Measure.Basic

/-!
# Notation for standard Gaussian measures

This file defines the abbreviations `Gaussian.γ` for the standard Gaussian measure on `ℝ` and
`Gaussian.γn n` for the standard Gaussian measure on `Fin n → ℝ`, used throughout the Borell and
noise-operator files.
-/

namespace Gaussian

open _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-- The one-dimensional standard Gaussian measure `γ = N(0, 1)` on `ℝ`. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The n-dimensional standard Gaussian measure `γⁿ`. -/
abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := gaussianPi n

end

end Gaussian
