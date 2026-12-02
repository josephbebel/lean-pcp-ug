import Slice.Basic
import Probability.Average.Basic

/-!
# L² distance on the slice

The L² distance `l2Distance f g = √(avg((f - g)²))` between functions on `Slice n r`.
-/

namespace Slice


/-- The L² distance between functions: `‖f - g‖₂ = √(avg((f - g)²))`. -/
noncomputable def l2Distance {n r : ℕ} (f g : Slice n r → ℝ) : ℝ :=
  Real.sqrt (Probability.avg (fun S => (f S - g S)^2))
end Slice
