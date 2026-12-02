import Gaussian.RobustBorell.Halfspace.AssembleSymmDiffSmall
import Gaussian.RobustBorell.Halfspace.SymmDiffToL1ShiftZero

/-!
# From a median halfspace close to the epigraph to a zero-shift affine CDF

Let `0 < f < 1` and let `E(f) = {x | x₀ ≤ Φ⁻¹(f(x₁, …, xₙ))}` be its epigraph. If `E(f)` is within
Gaussian symmetric difference `ε < ∫ min(f, 1-f)` of a halfspace `H(w,c) = {⟨w,y⟩ ≥ c}` of
measure `1/2`, then `f` is within `L¹` distance `ε` of an affine CDF `x ↦ Φ(⟨a,x⟩)`. No sign
condition on the head coefficient `w 0` is assumed. The proof combines two facts:

* if `γ(E(f) △ H(w,c)) < ∫ min(f, 1-f)`, then `w 0 < 0`
  (`head_coeff_neg_of_epigraph_symmDiff_lt_integral_min`);
* if `w 0 < 0` and `γ(H(w,c)) = 1/2`, then `H(w,c)` is the epigraph of a zero-shift affine CDF
  (`gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero`).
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
Let `0 < f < 1` be measurable, and let `H = {⟨w,y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian
measure `1/2` with `γ(E(f) △ H) ≤ ε`, where `ε < ∫ min(f, 1-f)`. Then
`‖f - Φ(⟨epigraphA_ofHalfspace w, ·⟩)‖_{L¹} ≤ ε`. No sign condition on `w 0` is assumed.
-/
theorem gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero_lt_integral_min
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε : ℝ)
    (hε : ε < ∫ x : Fin n → ℝ, min01 (f x) ∂γn)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          0) ≤ ε := by
  have hw0 : w 0 < 0 :=
    head_coeff_neg_of_epigraph_symmDiff_lt_integral_min (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
      (w := w) (c := c) (ε := ε) hε h_symm
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero (n := n)
    (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (w := w) (c := c) (hw0 := hw0) (hμ := hμ) (ε := ε) h_symm

/--
Existential form of
`gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero_lt_integral_min`: if some
halfspace of Gaussian measure `1/2` is within symmetric difference `ε < ∫ min(f, 1-f)` of the
epigraph `E(f)`, then `‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ ε` for some `a`.
-/
theorem exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_lt_integral_min
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (ε : ℝ)
    (hε : ε < ∫ x : Fin n → ℝ, min01 (f x) ∂γn)
    (h_symm :
      ∃ (w : Fin (n + 1) → ℝ) (c : ℝ),
        gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ) ∧
        gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε := by
  rcases h_symm with ⟨w, c, hμ, hclose⟩
  refine ⟨epigraphA_ofHalfspace (n := n) w, ?_⟩
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero_lt_integral_min
    (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
    (w := w) (c := c) (hμ := hμ) (ε := ε) hε hclose

end OneFunc

end

end Gaussian.RobustBorell
