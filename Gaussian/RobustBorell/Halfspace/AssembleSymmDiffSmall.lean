import Gaussian.RobustBorell.Halfspace.AssembleHeadNeg
import Gaussian.RobustBorell.Halfspace.HeadCoeff.Neg
import Gaussian.RobustBorell.Halfspace.HeadCoeff.NegStrict

/-!
# Epigraph argument: a small symmetric difference gives `L¹` closeness to `cdfAffine`

If `f` takes values in `[ε0, 1 - ε0]` (as it does after regularization) and its epigraph `E(f)`
is within Gaussian symmetric difference `ε < ε0` of a half-space `H(w,c)`, then `w 0 < 0`, so `H`
is the epigraph of an affine function and `f` is within `ε` in `L¹` of a `cdfAffine` function
(`gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff`). The same holds without the
margin `ε0` when `ε < ∫ min(f, 1-f)`.

The smallness `ε < ε0` is a hypothesis here; in the main theorems it follows from the choice of
the parameters.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/--
For measurable `f` with values in `[ε0, 1 - ε0]` (and in `(0,1)`) and a half-space
`H(w, c) ⊆ ℝⁿ⁺¹`: if `γ(E(f) △ H(w, c)) ≤ ε < ε0`, then
`‖f - cdfAffine a b‖_{L¹} ≤ ε` with `a = epigraphA_ofHalfspace w`,
`b = epigraphB_ofHalfspace w c`.

The head coefficient is negative by `OneFunc.head_coeff_neg_of_epigraph_symmDiff_small`, and
`OneFunc.robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_headNeg` concludes.
-/
theorem robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_symmDiff_small
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ) (hε : ε < ε0)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c)) ≤ ε := by
  have hw0 : w 0 < 0 :=
    head_coeff_neg_of_epigraph_symmDiff_small (n := n)
      (ε0 := ε0) hε0 (f := f) hf_meas hf_interior (w := w) (c := c) (ε := ε) hε h_symm
  exact robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_headNeg (n := n)
    (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (w := w) (c := c) (hw0 := hw0) (ε := ε) h_symm

/--
Version of `robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_symmDiff_small`
without a uniform margin: if `γ(E(f) △ H(w,c)) ≤ ε` and `ε < ∫ min(f, 1-f) dγ`, then
`f` is within `ε` in `L¹` of the same `cdfAffine` function.
-/
theorem robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_symmDiff_lt_integral_min
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ)
    (hε : ε < ∫ x : Fin n → ℝ, Gaussian.RobustBorell.OneFunc.min01 (f x) ∂γn)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          (epigraphB_ofHalfspace (n := n) w c)) ≤ ε := by
  have hw0 : w 0 < 0 :=
    head_coeff_neg_of_epigraph_symmDiff_lt_integral_min (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
      (w := w) (c := c) (ε := ε) hε h_symm
  exact robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_headNeg (n := n)
    (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (w := w) (c := c) (hw0 := hw0) (ε := ε) h_symm

/--
Existential form: if `γ(E(f) △ H) ≤ ε < ε0` for some half-space `H`, and `f` takes values in
`[ε0, 1 - ε0]`, then `‖f - cdfAffine a b‖_{L¹} ≤ ε` for some `a`, `b`. This is the form
applied after the robust theorem for sets produces `H`.
-/
theorem exists_cdfAffine_of_epigraph_halfspace_symmDiff_small
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (ε : ℝ) (hε : ε < ε0)
    (h_symm :
      ∃ (w : Fin (n + 1) → ℝ) (c : ℝ),
        gaussianMeasure' (n + 1)
            (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ ε := by
  rcases h_symm with ⟨w, c, h_symm⟩
  refine ⟨epigraphA_ofHalfspace (n := n) w, epigraphB_ofHalfspace (n := n) w c, ?_⟩
  exact robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_symmDiff_small (n := n)
    (ε0 := ε0) hε0 (f := f) hf_meas hf_strict hf_interior (w := w) (c := c) (ε := ε) hε h_symm

end OneFunc

end

end Gaussian.RobustBorell
