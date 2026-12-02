import Gaussian.NoiseStability.BorellDefs
import Gaussian.Measure.Basic

/-!
# Basic `v_t` and Ornstein–Uhlenbeck lemmas

For `v_t t f = Φ⁻¹ ∘ P_t f`, this file proves the pointwise identity `P_t f = Φ(v_t t f)` when
`P_t f` takes values in `(0, 1)`, and deduces that `P_t f` is measurable and Gaussian-integrable
when `v_t t f` is measurable. These are used in the Section 6 argument of Mossel–Neeman.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- If `P_t f` takes values in `(0, 1)`, then `P_t f = Φ ∘ v_t t f`. -/
lemma ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior
    (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    ornsteinUhlenbeck' n t f = fun x => stdNormalCDF (v_t t f x) := by
  funext x
  have hx := hPt_interior x
  simpa [v_t, v_t', Function.comp_apply] using
    (stdNormalQuantile_spec _ hx.1 hx.2).symm

/--
If `P_t f` takes values in `(0, 1)` and `v_t t f` is measurable, then `P_t f` is measurable and
integrable for the standard Gaussian measure.
-/
lemma measurable_integrable_ornsteinUhlenbeck_of_v_t
    (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (hv_meas : Measurable (v_t t f)) :
    Measurable (ornsteinUhlenbeck' n t f) ∧
      Integrable (ornsteinUhlenbeck' n t f) (gaussianPi n) := by
  have hPt_eq :
      ornsteinUhlenbeck' n t f = fun x => stdNormalCDF (v_t t f x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t hPt_interior
  have hPt_meas : Measurable (ornsteinUhlenbeck' n t f) := by
    have hcdf : Measurable (fun x => stdNormalCDF (v_t t f x)) :=
      stdNormalCDF_continuous.measurable.comp hv_meas
    simpa [hPt_eq] using hcdf
  refine ⟨hPt_meas, ?_⟩
  have : IsFiniteMeasure (gaussianPi n) := by infer_instance
  refine Integrable.of_bound (μ := gaussianPi n)
    (hf := hPt_meas.aestronglyMeasurable) (C := (1 : ℝ)) ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have hx := hPt_interior x
  have hx0 : 0 ≤ ornsteinUhlenbeck' n t f x := le_of_lt hx.1
  have hx1 : ornsteinUhlenbeck' n t f x ≤ 1 := le_of_lt hx.2
  simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1

end

end Gaussian.RobustBorell
