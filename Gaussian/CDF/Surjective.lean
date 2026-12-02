import Gaussian.CDF.Basic
import Gaussian.CDF.Continuous

/-!
# Surjectivity of the standard normal CDF onto `(0, 1)`

Every `p ∈ (0, 1)` is a value of `Φ`, by the intermediate value theorem: `Φ` is continuous and
tends to `0` at `-∞` and to `1` at `+∞`.
-/

namespace Gaussian
/-- Every `p ∈ (0, 1)` is a value `Φ(x)` of the standard normal CDF.
Follows from continuity and the limits at `±∞` by the intermediate value theorem. -/
lemma stdNormalCDF_surjective_unitInterval :
    ∀ p : ℝ, 0 < p → p < 1 → ∃ x : ℝ, stdNormalCDF x = p := by
  intro p hp0 hp1
  -- Use IVT: need witness a with f(a) ≤ p and witness b with p ≤ f(b)
  -- Get witness from tendsto at -∞: eventually f(x) ≤ p (since f → 0 and 0 < p)
  have h_le : ∀ᶠ x in Filter.atBot, stdNormalCDF x ≤ p :=
    stdNormalCDF_tendsto_atBot.eventually_le_const hp0
  -- Get witness from tendsto at +∞: eventually p ≤ f(x) (since f → 1 and p < 1)
  have h_ge : ∀ᶠ x in Filter.atTop, p ≤ stdNormalCDF x :=
    stdNormalCDF_tendsto_atTop.eventually_const_le hp1
  obtain ⟨a, ha⟩ := h_le.exists
  obtain ⟨b, hb⟩ := h_ge.exists
  -- Apply IVT: since ℝ is connected and stdNormalCDF is continuous, p is in range
  exact Set.mem_range.mp (mem_range_of_exists_le_of_exists_ge
    stdNormalCDF_continuous ⟨a, ha⟩ ⟨b, hb⟩)
end Gaussian
