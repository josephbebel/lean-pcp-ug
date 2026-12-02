import Gaussian.RobustBorell.Halfspace.SymmDiffToL1
import Gaussian.RobustBorell.Halfspace.ShiftZero

/-!
# Epigraph symmetric difference bounds `L¹` distance to `Φ(⟨a,x⟩)`

If the epigraph `E(f) ⊆ ℝⁿ⁺¹` is within Gaussian symmetric difference `ε` of a halfspace
`H(w,c)` with negative head coefficient (`w 0 < 0`) and Gaussian measure `1/2`, then the threshold
`c` is `0`, so the affine CDF given by
`gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff` has zero shift and `f` is within
`L¹` distance `ε` of `x ↦ Φ(⟨a,x⟩)`, the form in the conclusion of Theorem 1.5 of Mossel–Neeman.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- Let `0 < f < 1` be measurable, `w 0 < 0`, and let `{y | ⟨w,y⟩ ≥ c}` have Gaussian measure
`1/2`. If its symmetric difference with the epigraph `E(f)` has measure at most `ε`, then
`‖f - Φ(⟨epigraphA_ofHalfspace w, ·⟩)‖_{L¹} ≤ ε`. -/
theorem gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 < 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε : ℝ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          0) ≤ ε := by
  have hL1 :
      gaussianL1Distance' n f
          (cdfAffine (n := n)
            (epigraphA_ofHalfspace (n := n) w)
            (epigraphB_ofHalfspace (n := n) w c)) ≤ ε :=
    gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff (n := n)
      (f := f) (hf := hf_meas) (hf_strict := hf_strict)
      (w := w) (c := c) (hw0 := hw0) (ε := ε) h_symm
  have hEq :
      cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c)
        =
      cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          0 :=
    cdfAffine_epigraphB_eq_zero_of_gaussianMeasure'_halfspace_eq_half (n := n)
      (w := w) (c := c) hw0 hμ
  simpa [hEq] using hL1

end OneFunc

end

end Gaussian.RobustBorell
