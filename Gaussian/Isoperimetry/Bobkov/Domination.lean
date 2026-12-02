import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.BakryLedoux.Velocity
import Gaussian.Isoperimetry.Bobkov.Expressions
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n : ℕ}

/-!
# Uniform-in-time local domination for the Bobkov functional

These lemmas supply the domination hypothesis on a time neighbourhood needed to apply
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` to the Bobkov functional.

The main result, `bobkovVelocityWeight_bound_on_ball`, has the shape of the `h_bound` hypothesis
of `Gaussian.bobkov_functional_deriv_eq_velocity_integral`.
-/

/-- The sup norm of the coordinates is at most the Euclidean norm: `‖x.ofLp‖ ≤ ‖x‖`. -/
lemma GaussianSpaceEuc_norm_ofLp_le (x : GaussianSpaceEuc n) : ‖x.ofLp‖ ≤ ‖x‖ := by
  -- `‖x‖` is the L2 norm and `‖x.ofLp‖` is the sup norm of coordinates.
  have h_each : ∀ i : Fin n, ‖x.ofLp i‖ ≤ ‖x‖ := fun i => PiLp.norm_apply_le x i
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.2) h_each

/-- `1 + ‖x‖^m` (sup norm of coordinates) is integrable for the standard Gaussian measure on
`GaussianSpaceEuc n`, for every `m ≥ 0`. -/
lemma integrable_one_add_norm_ofLp_rpow_gaussianMeasureEuc {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun x : GaussianSpaceEuc n => (1 : ℝ) + ‖x.ofLp‖ ^ m) (gaussianMeasureEuc n) := by
  have h_int_one : Integrable (fun _ : GaussianSpaceEuc n => (1 : ℝ)) (gaussianMeasureEuc n) := by
    -- `1 = ‖x‖^0` and Gaussian moments are integrable.
    simpa [Real.rpow_zero] using
      (integrable_norm_rpow_gaussianMeasureEuc (n := n) (m := (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ (0 : ℝ)))
  have h_int_L2 : Integrable (fun x : GaussianSpaceEuc n => ‖x‖ ^ m) (gaussianMeasureEuc n) :=
    integrable_norm_rpow_gaussianMeasureEuc (n := n) hm
  have h_meas_sup :
      AEStronglyMeasurable (fun x : GaussianSpaceEuc n => ‖x.ofLp‖ ^ m) (gaussianMeasureEuc n) := by
    have : Measurable (fun x : GaussianSpaceEuc n => ‖x.ofLp‖ ^ m) := by
      fun_prop
    exact this.aestronglyMeasurable
  have h_le : ∀ x : GaussianSpaceEuc n, ‖‖x.ofLp‖ ^ m‖ ≤ ‖x‖ ^ m := fun x => by
    -- Both sides are nonnegative, so norms are redundant.
    have hsup_le : ‖x.ofLp‖ ^ m ≤ ‖x‖ ^ m :=
      Real.rpow_le_rpow (norm_nonneg _) (GaussianSpaceEuc_norm_ofLp_le (n := n) x) hm
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) m)] using hsup_le
  have h_int_sup : Integrable (fun x : GaussianSpaceEuc n => ‖x.ofLp‖ ^ m) (gaussianMeasureEuc n) := by
    refine h_int_L2.mono' h_meas_sup ?_
    exact ae_of_all _ h_le
  exact (h_int_one.add h_int_sup).congr (by
    filter_upwards with x
    rfl)

/-- Domination on a time neighbourhood: if `‖bobkovVelocityWeightEuc f s x‖ ≤ C (1 + ‖x‖^m)`
(sup norm of coordinates) for all `x` and all `s ∈ ball t (t/2)`, then there is a
Gaussian-integrable `bound` with `‖bobkovVelocityWeightEuc f s x‖ ≤ bound x` for a.e. `x` and
all such `s`. The dominator is `C (1 + ‖x‖^m)` itself. -/

lemma bobkovVelocityWeight_bound_on_ball {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (t : ℝ) (_ht : 0 < t)
    (C m : ℝ) (_hC : 0 < C) (hm : 0 ≤ m)
    (h_poly :
      ∀ x : GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (t / 2),
        ‖bobkovVelocityWeightEuc f s x‖ ≤ C * (1 + ‖x.ofLp‖ ^ m)) :
    ∃ bound : GaussianSpaceEuc n → ℝ,
      Integrable bound (gaussianMeasureEuc n) ∧
        (∀ᵐ x ∂gaussianMeasureEuc n, ∀ s ∈ Metric.ball t (t / 2),
          ‖bobkovVelocityWeightEuc f s x‖ ≤ bound x) := by
  refine ⟨fun x => C * (1 + ‖x.ofLp‖ ^ m), ?_, ?_⟩
  · -- Integrability of the dominator.
    have h_int : Integrable (fun x : GaussianSpaceEuc n => (1 : ℝ) + ‖x.ofLp‖ ^ m) (gaussianMeasureEuc n) :=
      integrable_one_add_norm_ofLp_rpow_gaussianMeasureEuc (n := n) hm
    simpa [mul_add] using h_int.const_mul C
  · -- the bound holds everywhere
    refine ae_of_all _ (fun x s hs => ?_)
    exact h_poly x s hs

end Gaussian
