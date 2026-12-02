import Mathlib.MeasureTheory.Constructions.Pi
import Gaussian.RobustBorell.DerivativeBound.ConcentrationRouteA
import Gaussian.RobustBorell.Vt.SharpLipschitz
import Gaussian.OU.Measurable

/-!
# Medians of `v_t`

Measurability of `v_t t f = Φ⁻¹ ∘ P_t f` and the existence of a median of `v_t t f` under the
standard Gaussian product measure.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace DerivativeLowerBound

/-- The standard Gaussian product measure on `ℝⁿ`. -/
private def γn (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

lemma measurable_v_t {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) :
    Measurable (v_t t f) := by
  -- `v_t t f = stdNormalQuantile ∘ ornsteinUhlenbeck' n t f`.
  change Measurable (fun x => stdNormalQuantile (ornsteinUhlenbeck' n t f x))
  exact measurable_stdNormalQuantile.comp (measurable_ornsteinUhlenbeck' (n := n) t f hf_meas)

/-- A median exists for `v_t t f` under the standard Gaussian product measure. -/
lemma exists_median_half_v_t {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤ (γn n) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤ (γn n) {x : Fin n → ℝ | v_t t f x ≥ M} := by
  have hv : Measurable (v_t t f) := measurable_v_t (n := n) t f hf_meas
  have : IsProbabilityMeasure (γn n) := by
    -- `gaussianReal 0 1` is a probability measure, so its product is too.
    classical
    dsimp [γn]
    infer_instance
  simpa [γn] using (exists_median_half (μ := γn n) (v := v_t t f) hv)

/-- A median exists for `v_t t f` under the standard Gaussian product measure
`Measure.pi (fun _ => gaussianReal 0 1)`.

This is `exists_median_half_v_t` stated without the private `γn` abbreviation. -/
lemma exists_median_half_v_t_gaussianPi {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} := by
  simpa [γn] using exists_median_half_v_t (n := n) (t := t) (f := f) hf_meas

end DerivativeLowerBound

end

end Gaussian.RobustBorell
