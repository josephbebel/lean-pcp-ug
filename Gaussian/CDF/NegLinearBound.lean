import Gaussian.CDF.Monotone
import Gaussian.CDF.Zero

/-!
# A linear bound on `Φ(-y)`

For each `y ≥ 0` there is `c > 0` with `Φ(-y) ≤ 1/2 - c·y`.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- For `y ≥ 0` there is `c > 0` with `Φ(-y) ≤ 1/2 - c·y`.

The constant `c` depends on `y`; for `y > 0` the proof takes `c = (1/2 - Φ(-y)) / (2y)`, which is
positive because `Φ` is strictly increasing and `Φ(0) = 1/2`. -/
lemma stdNormalCDF_neg_le (y : ℝ) (hy : 0 ≤ y) :
    ∃ (c : ℝ), 0 < c ∧ stdNormalCDF (-y) ≤ 1/2 - c * y := by
  by_cases hy0 : y = 0
  · -- Case y = 0: Φ(0) = 1/2 ≤ 1/2 - c*0 for any c
    use 1
    simp [hy0, stdNormalCDF_zero]
  · -- Case y > 0: Φ(-y) < 1/2, so we can find c > 0 with Φ(-y) ≤ 1/2 - c*y
    have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    -- Φ(-y) < Φ(0) = 1/2 by strict monotonicity
    have h_lt : stdNormalCDF (-y) < 1/2 := by
      rw [← stdNormalCDF_zero]
      apply stdNormalCDF_strictMono
      linarith
    have h_pos : 0 < 1/2 - stdNormalCDF (-y) := by linarith
    -- Choose c = (1/2 - Φ(-y)) / (2*y)
    use (1/2 - stdNormalCDF (-y)) / (2 * y)
    constructor
    · positivity
    · -- c·y = (1/2 - Φ(-y))/2
      have h_eq : (1/2 - stdNormalCDF (-y)) / (2 * y) * y = (1/2 - stdNormalCDF (-y)) / 2 := by
        field_simp
      rw [h_eq]
      linarith


end Gaussian
