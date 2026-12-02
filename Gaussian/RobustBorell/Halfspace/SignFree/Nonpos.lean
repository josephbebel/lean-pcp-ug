import Gaussian.RobustBorell.Halfspace.SymmDiffToL1ShiftZero
import Gaussian.RobustBorell.Halfspace.VerticalPerturb
import Gaussian.Halfspace.StrictNonstrict

/-!
# Zero-shift affine CDF approximation: nonpositive head coefficient

Let `0 < f < 1` and let `H = {⟨w,y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian measure `1/2`
within symmetric difference `ε` of the epigraph `E(f)`, with head coefficient `w 0 ≤ 0`. This file
shows that `f` is within `L¹` distance `ε + τ` of some `x ↦ Φ(⟨a,x⟩)`, for every `τ > 0`:

* if `w 0 < 0`, `gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero` applies
  directly;
* if `w 0 = 0` (a vertical halfspace), the head coefficient is perturbed slightly in the negative
  direction and the triangle inequality is used.

The case `w 0 > 0` is
`exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_pos`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- Let `0 < f < 1` be measurable and let `{⟨w,y⟩ ≥ c}` be a halfspace in `ℝⁿ⁺¹` of Gaussian
measure `1/2` with `w 0 ≤ 0` and symmetric difference at most `ε` with the epigraph `E(f)`. Then
for every `τ > 0` there is `a` with `‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ ε + τ`. -/
theorem exists_cdfAffine_shiftZero_of_epigraph_halfspace_symmDiff_slack_of_head_nonpos
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hw0 : w 0 ≤ 0)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε τ : ℝ) (hτ : 0 < τ)
    (h_symm :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    ∃ a : Fin n → ℝ,
      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ ε + τ := by
  by_cases hw0_lt : w 0 < 0
  · refine ⟨epigraphA_ofHalfspace (n := n) w, ?_⟩
    have hL1 :
        gaussianL1Distance' n f
            (cdfAffine (n := n) (epigraphA_ofHalfspace (n := n) w) 0) ≤ ε := by
      exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero
        (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
        (w := w) (c := c) (hw0 := hw0_lt) (hμ := hμ) (ε := ε) h_symm
    exact le_trans hL1 (by linarith [le_of_lt hτ])
  · have hw0_eq : w 0 = 0 := by
      linarith
    have hw_ne : w ≠ 0 := by
      intro hw
      subst hw
      by_cases hc : c ≤ 0
      · have huniv : halfspaceSet (n := n + 1) (0 : Fin (n + 1) → ℝ) c = Set.univ := by
          ext x
          simp [halfspaceSet, hc]
        have : (1 : ℝ) = (1 / 2 : ℝ) := by
          simp [huniv, gaussianMeasure'] at hμ
        linarith
      · have hc' : 0 < c := by linarith
        have hempty : halfspaceSet (n := n + 1) (0 : Fin (n + 1) → ℝ) c = ∅ := by
          ext x
          simp [halfspaceSet, not_le_of_gt hc']
        have : (0 : ℝ) = (1 / 2 : ℝ) := by
          simp [hempty, gaussianMeasure'] at hμ
        linarith
    have hc0 : c = 0 := by
      have hσ_pos : 0 < ∑ i : Fin (n + 1), (w i) ^ 2 := by
        simpa [pow_two] using sum_sq_pos_of_ne_zero (n := n + 1) w hw_ne
      have hlin :
          ({y : Fin (n + 1) → ℝ | GaussianHalfspace.linearForm (n := n + 1) w y ≥ c}
            : Set (Fin (n + 1) → ℝ)) =
            halfspaceSet (n := n + 1) w c := by
        ext y
        simp [GaussianHalfspace.linearForm, halfspaceSet]
      exact GaussianHalfspace.threshold_eq_zero_of_gaussianMeasure'_halfspace_eq_half
        (n := n + 1) (a := w) (b := c) hσ_pos (by simpa [hlin] using hμ)
    have htend :=
      tendsto_gaussianMeasure'_symmDiff_halfspaceSet_update_head
        (n := n) (w := w) (c := 0) (s := (-1 : ℝ)) hw0_eq hw_ne
    have hτ2 : 0 < τ / 2 := by linarith
    have h_event :
        ∀ᶠ k : ℕ in Filter.atTop,
          gaussianMeasure' (n + 1)
            (symmDiff
              (halfspaceSet (n := n + 1) w 0)
              (halfspaceSet (n := n + 1)
                (Function.update w 0 ((-1 : ℝ) * (((k : ℝ) + 1)⁻¹))) 0)) < τ / 2 := by
      simpa using htend.eventually (Iio_mem_nhds hτ2)
    rcases (Filter.eventually_atTop.1 h_event) with ⟨K, hK⟩
    let w' : Fin (n + 1) → ℝ := Function.update w 0 ((-1 : ℝ) * (((K : ℝ) + 1)⁻¹))
    have hKpos : 0 < (K : ℝ) + 1 := by positivity
    have hw'0 : w' 0 < 0 := by
      simpa [w'] using neg_neg_of_pos (inv_pos.mpr hKpos)
    have hσ'_pos : 0 < ∑ i : Fin (n + 1), (w' i) ^ 2 := by
      have hw'_ne : w' ≠ 0 := by
        intro hw'
        have : w' 0 = 0 := by simp [hw']
        linarith
      simpa [pow_two] using sum_sq_pos_of_ne_zero (n := n + 1) w' hw'_ne
    have hμ' : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w' 0) = (1 / 2 : ℝ) := by
      have hlin' :
          ({y : Fin (n + 1) → ℝ | GaussianHalfspace.linearForm (n := n + 1) w' y ≥ (0 : ℝ)}
            : Set (Fin (n + 1) → ℝ)) =
            halfspaceSet (n := n + 1) w' 0 := by
        ext y
        simp [GaussianHalfspace.linearForm, halfspaceSet]
      have hmeas :=
        GaussianHalfspace.gaussianMeasure'_halfspace_linearForm
          (n := n + 1) (a := w') (b := (0 : ℝ)) hσ'_pos
      calc
        gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w' 0)
            = 1 - stdNormalCDF (0 / GaussianHalfspace.sigma (n := n + 1) w') := by
                simpa [hlin'] using hmeas
        _ = 1 - stdNormalCDF 0 := by simp
        _ = (1 / 2 : ℝ) := by rw [stdNormalCDF_zero]; ring
    have hsymm0 :
        gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w 0)) ≤ ε := by
      simpa [hc0] using h_symm
    have hpert :
        gaussianMeasure' (n + 1)
          (symmDiff (halfspaceSet (n := n + 1) w 0) (halfspaceSet (n := n + 1) w' 0)) ≤ τ / 2 := by
      exact le_of_lt (by simpa [w'] using hK K le_rfl)
    have htri :=
      gaussianMeasure'_symmDiff_le_add (n := n + 1)
        (A := epigraphSet (n := n) f)
        (B := halfspaceSet (n := n + 1) w 0)
        (C := halfspaceSet (n := n + 1) w' 0)
    have hsymm' :
        gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w' 0)) ≤ ε + τ / 2 := by
      exact le_trans htri (by linarith [hsymm0, hpert])
    refine ⟨epigraphA_ofHalfspace (n := n) w', ?_⟩
    have hL1 :
        gaussianL1Distance' n f
            (cdfAffine (n := n) (epigraphA_ofHalfspace (n := n) w') 0) ≤ ε + τ / 2 := by
      exact gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_shiftZero
        (n := n) (f := f) (hf_meas := hf_meas) (hf_strict := hf_strict)
        (w := w') (c := 0) (hw0 := hw'0) (hμ := hμ') (ε := ε + τ / 2) hsymm'
    linarith

end OneFunc

end

end Gaussian.RobustBorell
