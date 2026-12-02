import Gaussian.RobustBorell.Route2.ToEpigraph.Basic
import Gaussian.RobustBorell.Halfspace.SymmDiffToL1

/-!
# Epigraph argument: the case of a negative head coefficient

The robust theorem for sets, applied to the epigraph `E(f) ⊆ ℝⁿ⁺¹` of `f`, gives a half-space
`H(w, c)` close to `E(f)` in Gaussian symmetric difference. If the head coefficient `w 0` is
negative, `H` is the epigraph of an affine function, and
`gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff` turns the symmetric-difference
bound into an `L¹` bound between `f` and a `cdfAffine` function. This file records that step for
strictly `(0,1)`-valued `f`.

That the head coefficient is negative is proved separately
(`OneFunc.head_coeff_neg_of_epigraph_symmDiff_small`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/--
For strictly `(0,1)`-valued measurable `f` and a half-space `H(w, c) ⊆ ℝⁿ⁺¹` with `w 0 < 0`: if
`γ(E(f) △ H(w, c)) ≤ ε`, then `‖f - cdfAffine a b‖_{L¹} ≤ ε` for the coefficients
`a = epigraphA_ofHalfspace w`, `b = epigraphB_ofHalfspace w c` of `H` as an epigraph.

This is the paper's conversion from the robust statement for sets to the one for functions.
-/
theorem robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_headNeg
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 < 0)
    (ε : ℝ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c)) ≤ ε := by
  classical
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff (n := n)
    (f := f) (hf := hf_meas) (hf_strict := hf_strict) (w := w) (c := c) (hw0 := hw0)
    (ε := ε) h_symm

end OneFunc

end

end Gaussian.RobustBorell
