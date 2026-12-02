import Gaussian.CDF.Basic
import Gaussian.CDF.NegLinearBound

/-!
# A max-form linear bound on `Φ(-y)`

For `y ≥ 0` there is `c > 0` with `Φ(-y) ≤ max (1/2 - c·y) (1/4)`.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- For `y ≥ 0` there is `c > 0` with `Φ(-y) ≤ max (1/2 - c·y) (1/4)`; it follows from
`stdNormalCDF_neg_le`. -/
lemma stdNormalCDF_neg_le_max (y : ℝ) (hy : 0 ≤ y) :
    ∃ (c : ℝ), 0 < c ∧ stdNormalCDF (-y) ≤ max (1/2 - c * y) (1/4) := by
  -- Use stdNormalCDF_neg_le: Φ(-y) ≤ 1/2 - c*y ≤ max(1/2 - c*y, 1/4)
  obtain ⟨c, hc_pos, hc_bound⟩ := stdNormalCDF_neg_le y hy
  use c
  constructor
  · exact hc_pos
  · calc stdNormalCDF (-y) ≤ 1/2 - c * y := hc_bound
      _ ≤ max (1/2 - c * y) (1/4) := le_max_left _ _


end Gaussian
