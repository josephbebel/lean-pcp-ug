import Gaussian.RobustBorell.Halfspace.HeadCoeff.Neg
import Gaussian.RobustBorell.Halfspace.SignFree.Basic
import Gaussian.RobustBorell.Halfspace.SymmDiffToL1ShiftZero
import Gaussian.RobustBorell.Route2.ToEpigraph.Basic

/-!
# From an epigraph halfspace to a `Φ(⟨a,x⟩)` approximation

This module proves the last geometric step of the one-function robustness theorem of
Mossel–Neeman, *Robust optimality of Gaussian noise stability* (Theorem 1.5 there):

* start from a bound on the Gaussian measure of the symmetric difference between the epigraph
  set `E(f) ⊆ ℝⁿ⁺¹` and a halfspace `H(w,c)`;
* if the bound is smaller than a uniform interior margin `ε0` (`ε0 ≤ f ≤ 1 - ε0`), then
  `w 0 < 0`, so `H(w,c)` is the epigraph of an affine function;
* if moreover `γ(H(w,c)) = 1/2`, the corresponding `cdfAffine` model has shift `b = 0`, which
  gives the conclusion `‖f - Φ(⟨a,·⟩)‖₁ ≤ ε` in the form printed in the paper.

The time-reversal argument supplies the halfspace and the symmetric-difference bound
`8 * max εTR ((e^{2 log(1/ρ)} - 1)^{1/4} * sqrt εTR)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- If `ε0 ≤ f ≤ 1 - ε0`, the halfspace `H(w,c)` has Gaussian measure `1/2`, and
`γ(E(f) △ H(w,c)) ≤ ε < ε0`, then `‖f - Φ(⟨a,·⟩)‖₁ ≤ ε` for the slope `a` read off from `w`. -/
theorem gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_timeRev_shiftZero_of_interior_small
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε : ℝ) (hε : ε < ε0)
    (hclose :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          0) ≤ ε := by
  have hw0 : w 0 < 0 :=
    head_coeff_neg_of_epigraph_symmDiff_small (n := n)
      (ε0 := ε0) hε0_pos (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (w := w) (c := c) (ε := ε) hε hclose
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_interior x
    refine ⟨lt_of_lt_of_le hε0_pos hx.1, ?_⟩
    have hlt : (1 - ε0 : ℝ) < 1 := by linarith [hε0_pos]
    exact lt_of_le_of_lt hx.2 hlt
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero (n := n)
    (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
    (w := w) (c := c) (hw0 := hw0) (hμ := hμ) (ε := ε) hclose

/--
Shift-zero conclusion from the time-reversal bound, assuming an interior margin. Let `f` have
mean `1/2`, satisfy `ε0 ≤ f ≤ 1 - ε0`, and have noise stability at correlation `ρ ∈ (0,1)` within
`δ` of Borell's optimum. Then there is a halfspace `H(w,c)` of Gaussian measure `1/2` and `εTR`
such that `γ(E(f) △ H(w,c)) ≤ B := 8 * max εTR ((e^{2 log(1/ρ)} - 1)^{1/4} * sqrt εTR)`, and if
`B < ε0` then `‖f - Φ(⟨a,·⟩)‖₁ ≤ B` for some `a`. The statement does not bound `εTR` in terms of
`δ`.
-/
theorem exists_cdfAffine_shiftZero_of_near_opt_of_eta_timeRev_assuming_small
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (w : Fin (n + 1) → ℝ) (c εTR : ℝ),
      gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ) ∧
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
        8 * max εTR
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) ∧
      (8 * max εTR
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) < ε0 →
        ∃ a : Fin n → ℝ,
          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
            8 * max εTR
              ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)) := by
  classical
  have hf_strict : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_interior x
    refine ⟨lt_of_lt_of_le hε0_pos hx.1, ?_⟩
    have hlt : (1 - ε0 : ℝ) < 1 := by linarith [hε0_pos]
    exact lt_of_le_of_lt hx.2 hlt

  rcases robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev (n := n)
      (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη with
    ⟨w, c, εTR, hμH, hsymm⟩

  refine ⟨w, c, εTR, hμH, hsymm, ?_⟩
  intro hsmall
  have hε :
      (8 * max εTR
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)) < ε0 := hsmall
  -- The halfspace has negative head coefficient, so it is an epigraph halfspace with shift zero.
  refine ⟨epigraphA_ofHalfspace (n := n) w, ?_⟩
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_timeRev_shiftZero_of_interior_small
    (n := n) (ε0 := ε0) hε0_pos (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
    (w := w) (c := c) (hμ := hμH)
    (ε := 8 * max εTR
      ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR))
    (hε := hε) (hclose := hsymm)

/--
Variant of `exists_cdfAffine_shiftZero_of_near_opt_of_eta_timeRev_assuming_small` without an
interior margin: for `0 < f < 1` of mean `1/2`, the same halfspace and bound `B` exist, and if
`B < ∫ min(f, 1-f) dγ` then `‖f - Φ(⟨a,·⟩)‖₁ ≤ B` for some `a`.
-/
theorem exists_cdfAffine_shiftZero_of_near_opt_of_eta_timeRev_assuming_lt_integral_min
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (w : Fin (n + 1) → ℝ) (c εTR : ℝ),
      gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ) ∧
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤
        8 * max εTR
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) ∧
      (8 * max εTR
          ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) <
          ∫ x : Fin n → ℝ, min01 (f x) ∂gaussianPi n →
        ∃ a : Fin n → ℝ,
          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
            8 * max εTR
              ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR)) := by
  rcases robust_epigraphSet_halfspace_paperSharp_of_eta_timeRev (n := n)
      (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη with
    ⟨w, c, εTR, hμH, hsymm⟩
  refine ⟨w, c, εTR, hμH, hsymm, ?_⟩
  intro hsmall
  refine ⟨epigraphA_ofHalfspace (n := n) w, ?_⟩
  exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero_lt_integral_min
    (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (hf_strict := hf_strict)
    (w := w) (c := c) (hμ := hμH)
    (ε := 8 * max εTR
      ((Real.exp (2 * (-Real.log ρ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR))
    (hε := hsmall) (h_symm := hsymm)

end OneFunc

end

end Gaussian.RobustBorell
