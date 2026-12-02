import Gaussian.RobustBorell.Halfspace.AssembleSymmDiffSmall

/-!
# From an epigraph half-space bound to a `cdfAffine` approximation

Given `γ(E(f) △ H(w,c)) ≤ ε` for the epigraph `E(f)` and a half-space `H(w,c)`, together with
either the range condition `ε0 ≤ f ≤ 1 - ε0` and `ε < ε0`, or `ε < ∫ min(f, 1-f)`, this file
concludes that `f` is within `ε` in `L¹` of a `cdfAffine` function.

These are applied after the robust theorem for sets has been applied to the epigraph (the
modules under `Gaussian.RobustBorell.Route2.ToEpigraph`), which gives a half-space `H(w,c)` and
an error bound `ε` of the form `η + C * (...)`. Since `C` comes out of that theorem, `ε` is an
explicit parameter here.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-- Values in `[ε0, 1 - ε0]` with `ε0 > 0` lie in `(0,1)`. -/
lemma strict_of_interior
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0) :
    ∀ x, 0 < f x ∧ f x < 1 := by
  intro x
  have hx := hf_interior x
  refine ⟨lt_of_lt_of_le hε0 hx.1, ?_⟩
  have : 1 - ε0 < 1 := by linarith [hε0]
  exact lt_of_le_of_lt hx.2 this

/--
If `f` takes values in `[ε0, 1 - ε0]` and `γ(E(f) △ H(w,c)) ≤ ε < ε0` for some half-space
`H(w,c)`, then `‖f - cdfAffine a b‖_{L¹} ≤ ε` for some `a`, `b`.
-/
theorem exists_cdfAffine_of_epigraph_halfspace_symmDiff_of_interior_small
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (ε : ℝ) (hε : ε < ε0)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ ε := by
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 :=
    strict_of_interior (n := n) (ε0 := ε0) hε0 (f := f) hf_interior
  exact exists_cdfAffine_of_epigraph_halfspace_symmDiff_small (n := n)
    (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (hf_interior := hf_interior) (ε := ε) hε ⟨w, c, h_symm⟩

/--
Version without a uniform margin: for strictly `(0,1)`-valued `f`, if
`γ(E(f) △ H(w,c)) ≤ ε < ∫ min(f, 1-f)`, then `‖f - cdfAffine a b‖_{L¹} ≤ ε` for some `a`, `b`.
-/
theorem exists_cdfAffine_of_epigraph_halfspace_symmDiff_lt_integral_min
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
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ ε := by
  refine ⟨epigraphA_ofHalfspace (n := n) w, epigraphB_ofHalfspace (n := n) w c, ?_⟩
  exact robust_gaussian_stability_1_func_route2_from_epigraph_halfspace_symmDiff_lt_integral_min (n := n)
    (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
    (w := w) (c := c) (ε := ε) hε h_symm

end OneFunc

end

end Gaussian.RobustBorell
