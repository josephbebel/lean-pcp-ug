import Gaussian.RobustBorell.Slope.AffineBridge
import Gaussian.RobustBorell.Poincare.VtHermiteData

/-!
# From the Poincaré step to a smoothed halfspace

The lemmas `cdfAffine_to_smoothedHalfspace_at_timeOfSlope` and
`cdfAffine_to_smoothedHalfspace_via_timeShift`, with the CDF-affine approximation supplied by the
Poincaré inequality for `ρ`-correlated Gaussians (`poincare_to_cdf_affineApprox`). If the
expected squared gradient difference `E[‖∇v_t(X) - ∇v_t(Y)‖²]` over a `ρ`-correlated pair is at
most `η`, then `P_t f` is close in `L²` to a smoothed halfspace at the matching-slope time
`timeOfSlope ‖E[∇v_t]‖₂`, or at time `t` when the time shift is small.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- Let `P_t f` take values in `(0,1)`, `0 < ρ < 1`, let `v_t` satisfy the regularity conditions
`VtHermiteAffineData`, and let `E[‖∇v_t(X) - ∇v_t(Y)‖²] ≤ η` for a `ρ`-correlated Gaussian pair
`(X, Y)`. If `g = E[∇v_t] ≠ 0`, there is a halfspace `{⟨a, x⟩ ≥ b}` with
`‖P_t f - P_{t'} 1_{⟨a, x⟩ ≥ b}‖₂ ≤ (2π)^{-1/2} · √(1 / (4(1 - ρ))) · √η` at the matching-slope
time `t' = timeOfSlope ‖g‖₂`. -/
lemma poincare_to_smoothedHalfspace_at_timeOfSlope
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvtData : VtHermiteAffineData n t f)
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ η)
    (hg_nonzero : (expectedGradient (n := n) (v_t t f)) ≠ 0) :
    ∃ (t' : ℝ) (a : Fin n → ℝ) (b : ℝ),
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t f))) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t' (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
  classical
  have hPt_eq : ornsteinUhlenbeck' n t f = fun x => stdNormalCDF ((v_t t f) x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t hPt_interior
  have h_cdf_close_vt :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) :=
    poincare_to_cdf_affineApprox (n := n) (v := v_t t f) (ρ := ρ) hρ
      hvtData η hgrad
  have h_cdf_close :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
    simpa [hPt_eq] using h_cdf_close_vt
  rcases
      cdfAffine_to_smoothedHalfspace_at_timeOfSlope (n := n)
        (f := f) (t := t)
        (ε := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η))
        (h_cdf_close := h_cdf_close)
        (hg_nonzero := hg_nonzero) with
    ⟨t', a, b, _ha_norm, ht', hclose⟩
  exact ⟨t', a, b, ht', hclose⟩

/-- The version of `poincare_to_smoothedHalfspace_at_timeOfSlope` at time `t`: if moreover
`0 < t` and `t' = timeOfSlope ‖E[∇v_t]‖₂` satisfies `|t' - t| ≤ min (t/2) (1/2)`, then for some
halfspace the `L²` distance from `P_t f` to `P_t 1_{⟨a, x⟩ ≥ b}` is at most the Poincaré error
`(2π)^{-1/2} · √(1 / (4(1 - ρ))) · √η` plus the time-shift error of
`cdfAffine_to_smoothedHalfspace_via_timeShift`. -/
lemma poincare_to_smoothedHalfspace_via_timeShift
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvtData : VtHermiteAffineData n t f)
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤ η)
    (hg_nonzero : (expectedGradient (n := n) (v_t t f)) ≠ 0)
    (ht_shift_small :
      ∀ t' : ℝ, t' = timeOfSlope (slopeNorm (expectedGradient (n := n) (v_t t f))) →
        |t' - t| ≤ min (t / 2) (1 / 2)) :
    ∃ (a : Fin n → ℝ) (b : ℝ),
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) +
          ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) *
            |(timeOfSlope (slopeNorm (expectedGradient (n := n) (v_t t f)))) - t| := by
  classical
  have hPt_eq : ornsteinUhlenbeck' n t f = fun x => stdNormalCDF ((v_t t f) x) :=
    ornsteinUhlenbeck'_eq_stdNormalCDF_v_t_of_interior (n := n) f t hPt_interior
  have h_cdf_close_vt :
      gaussianL2Distance' n
          (fun x => stdNormalCDF ((v_t t f) x))
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) :=
    poincare_to_cdf_affineApprox (n := n) (v := v_t t f) (ρ := ρ) hρ
      hvtData η hgrad
  have h_cdf_close :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t f) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
    simpa [hPt_eq] using h_cdf_close_vt

  simpa using
    (cdfAffine_to_smoothedHalfspace_via_timeShift (n := n)
      (f := f) (t := t) (ht := ht) (hPt_interior := hPt_interior)
      (hv_meas := hvtData.measurable)
      (ε := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η))
      (h_cdf_close := h_cdf_close)
      (hg_nonzero := hg_nonzero) (ht_shift_small := ht_shift_small))


end
end Gaussian.RobustBorell
