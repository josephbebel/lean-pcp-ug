import Gaussian.OU.ProductGaussian

/-!
# Integrability of polynomial growth against `γⁿ`

`z ↦ C (1 + ‖z‖^m)` is integrable under the standard Gaussian for every `m ≥ 0`.
-/

namespace Gaussian
open _root_.MeasureTheory
/-- For `m ≥ 0`, `z ↦ C * (1 + ‖z‖^m)` is integrable under the standard Gaussian measure `γⁿ` on
`Fin n → ℝ`.

The proof uses that `γⁿ` is Gaussian (`isGaussian_gaussianReal_pi`), so it has finite moments of
all orders (`ProbabilityTheory.IsGaussian.memLp_id`). -/
lemma polynomial_times_gaussian_integrable {n : ℕ} (C m : ℝ) (hm_nn : 0 ≤ m) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z => C * (1 + ‖z‖^m)) γn := by
  intro γn
  refine Integrable.const_mul (f := fun z : Fin n → ℝ => 1 + ‖z‖ ^ m) ?_ C
  refine Integrable.add (g := fun z : Fin n → ℝ => ‖z‖ ^ m) ?_ ?_
  · -- 1 is integrable (γn is a probability measure)
    exact integrable_const 1
  · -- ‖z‖^m is integrable under product Gaussian
    have : ProbabilityTheory.IsGaussian γn := isGaussian_gaussianReal_pi n

    by_cases hm_pos : m = 0
    · -- Case m = 0: ‖z‖^0 = 1 is integrable
      have : IsProbabilityMeasure γn := by infer_instance
      simpa only [hm_pos, Real.rpow_zero] using
        (integrable_const (μ := γn) (1 : ℝ))
    · -- Case m > 0: `MemLp id p γn` with `p = ofReal m` gives integrability of `‖·‖^m`.
      have hm_pos' : 0 < m := hm_nn.lt_of_ne' hm_pos
      set p := ENNReal.ofReal m with hp_def
      have hp_ne_zero : p ≠ 0 := by simp [hp_def, hm_pos']
      have hp_ne_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_memLp := ProbabilityTheory.IsGaussian.memLp_id γn p hp_ne_top
      have h_int := h_memLp.integrable_norm_rpow hp_ne_zero hp_ne_top
      -- p.toReal = m since m ≥ 0
      have hp_toReal : p.toReal = m := ENNReal.toReal_ofReal hm_nn
      simp only [hp_toReal, id_eq] at h_int
      exact h_int
end Gaussian
