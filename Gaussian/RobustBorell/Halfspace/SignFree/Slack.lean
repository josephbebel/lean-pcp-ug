import Gaussian.RobustBorell.Halfspace.SignFree.Nonpos
import Gaussian.RobustBorell.Halfspace.SignFree.Pos

/-!
# Zero-shift affine CDF approximation from a median halfspace, any head sign

If the epigraph `E(f)` of `0 < f < 1` is within Gaussian symmetric difference `ε` of a halfspace
of measure `1/2`, then for every `τ > 0`, `f` is within `L¹` distance `ε + τ` of some
`x ↦ Φ(⟨a,x⟩)`. The proof splits on the sign of the head coefficient `w 0` and applies
`exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_nonpos` or
`exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_pos`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

namespace SignFreeSlack

/-- Let `0 < f < 1` be measurable and let `{⟨w,y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian
measure `1/2` whose symmetric difference with the epigraph `E(f)` has measure at most `ε`. Then for
every `τ > 0` there is `a` with `‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ ε + τ`. No sign condition on `w 0` is
assumed. -/
theorem exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack
    {n : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε τ : ℝ) (hτ : 0 < τ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε + τ := by
  by_cases hw0 : w 0 ≤ 0
  · exact
      exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_nonpos
        (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
        (w := w) (c := c) hw0 (hμ := hμ) (ε := ε) (τ := τ) hτ h_symm
  · have hw0' : 0 < w 0 := lt_of_not_ge hw0
    exact
      exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_pos
        (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
        (w := w) (c := c) hw0' (hμ := hμ) (ε := ε) (τ := τ) hτ h_symm

end SignFreeSlack

end OneFunc

end

end Gaussian.RobustBorell
