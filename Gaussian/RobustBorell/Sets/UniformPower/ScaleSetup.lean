import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The normalized deficit scale

`NormalizedScaleData ρ δ` records `X = δ/√(1-ρ)` and its positivity, and `normalizedScaleData`
constructs it for `ρ ∈ (0,1)` and `δ > 0`.
-/

namespace Gaussian.RobustBorell

open Real

noncomputable section

namespace BorellTexUniform

/-- The normalized deficit `X = δ/√(1-ρ)`, together with `0 ≤ X` and `0 < X`. -/
structure NormalizedScaleData (ρ δ : ℝ) where
  X : ℝ
  hX_def : X = δ / Real.sqrt (1 - ρ)
  hX0 : 0 ≤ X
  hXpos : 0 < X

/-- The normalized deficit data for `0 < ρ < 1` and `δ > 0`. -/
def normalizedScaleData
    {ρ δ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 < δ) :
    NormalizedScaleData ρ δ := by
  let X : ℝ := δ / Real.sqrt (1 - ρ)
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ) := by
    have : 0 < (1 - ρ : ℝ) := by linarith [hρ.2]
    exact Real.sqrt_pos.2 this
  have hX0 : 0 ≤ X := by
    exact div_nonneg (le_of_lt hδ) (le_of_lt hsqrt_pos)
  have hXpos : 0 < X := by
    exact div_pos hδ hsqrt_pos
  exact
    { X := X
      hX_def := rfl
      hX0 := hX0
      hXpos := hXpos }

end BorellTexUniform

end

end Gaussian.RobustBorell
