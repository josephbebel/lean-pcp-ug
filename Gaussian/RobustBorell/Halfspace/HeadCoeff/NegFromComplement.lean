import Gaussian.RobustBorell.Halfspace.HeadCoeff.Neg
import Gaussian.RobustBorell.Halfspace.HeadCoeff.NegStrict

/-!
# Epigraph argument: the head coefficient is negative

The epigraph argument applies the robust theorem for sets in dimension `n+1` to the epigraph
`E(f) = {(z, x) | z ≤ Φ⁻¹(f(x))}`. Converting an approximating half-space into a `cdfAffine`
approximation needs the normal to have negative head coefficient `w 0 < 0`.

This file restates `OneFunc.head_coeff_neg_of_epigraph_symmDiff_small` in existential form: if
`f` takes values in `[ε0, 1 - ε0]` and `E(f)` is within symmetric difference `ε < ε0` of a
half-space, then that half-space has `w 0 < 0`; likewise when `ε < ∫ min(f, 1-f)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/--
Head-coefficient sign, uniform-margin form: if `f` takes values in `[ε0, 1 - ε0]` and
`γ(E(f) △ H(w,c)) ≤ ε < ε0`, then there is a half-space `H(w', c')` with `w' 0 < 0` and
`γ(E(f) △ H(w', c')) ≤ ε`; namely `H(w, c)` itself.
-/
theorem exists_headNeg_halfspace_of_epigraph_close
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ) (hε : ε < ε0)
    (hclose :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ (w' : Fin (n + 1) → ℝ) (c' : ℝ), w' 0 < 0 ∧
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w' c')) ≤ ε := by
  refine ⟨w, c, ?_, hclose⟩
  exact head_coeff_neg_of_epigraph_symmDiff_small (n := n)
    (ε0 := ε0) hε0 (f := f) hf_meas hf_interior (w := w) (c := c) (ε := ε) hε hclose

/--
Head-coefficient sign without a uniform margin: for strictly `(0,1)`-valued `f`, if
`γ(E(f) △ H(w,c)) ≤ ε < ∫ min(f, 1-f)`, then there is a half-space `H(w', c')` with `w' 0 < 0`
and `γ(E(f) △ H(w', c')) ≤ ε`; namely `H(w, c)` itself.
-/
theorem exists_headNeg_halfspace_of_epigraph_close_lt_integral_min
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ)
    (hε : ε < ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn)
    (hclose :
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ (w' : Fin (n + 1) → ℝ) (c' : ℝ), w' 0 < 0 ∧
      gaussianMeasure' (n + 1)
        (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w' c')) ≤ ε := by
  refine ⟨w, c, ?_, hclose⟩
  exact head_coeff_neg_of_epigraph_symmDiff_lt_integral_min (n := n)
    (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
    (w := w) (c := c) (ε := ε) hε hclose

end OneFunc

end

end Gaussian.RobustBorell
