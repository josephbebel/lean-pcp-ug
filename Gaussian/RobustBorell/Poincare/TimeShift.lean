import Gaussian.RobustBorell.Slope.PoincareBridge
import Gaussian.RobustBorell.Poincare.VtHermiteData
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# From the Poincaré step to a smoothed halfspace, by a time shift

`poincare_to_smoothedHalfspace_of_expectedGradient_norm` identifies `Φ(affine)` as `P_t 1_B`
under the exact normalization `‖E[∇v_t]‖₂ = k_t(t)`. In Section 6 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*, one instead introduces the time
`t' := timeOfSlope ‖E[∇v_t]‖₂` and compares `P_{t'}` with `P_t` using a quantitative time-shift
bound for halfspaces. This file states that version, which needs no normalization hypothesis.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- Time-shift form of the Poincaré step. Suppose `P_t f` takes values in `(0,1)`, `v_t t f`
satisfies `VtHermiteAffineData`, `E_ρ[|∇v_t(X) - ∇v_t(Y)|²] ≤ η`, `E[∇v_t] ≠ 0`, and
`t' = timeOfSlope ‖E[∇v_t]‖₂` satisfies `|t' - t| ≤ min (t/2) (1/2)`. Then some halfspace
`B = {⟨a,x⟩ ≥ b}` has `‖P_t f - P_t 1_B‖₂` at most the Poincaré error
`(2π)^{-1/2} √(1/(4(1-ρ))) √η` plus the time-shift error
`(2π)^{-1/2} (2e^{2t} / (e^t - 1)^{3/2} + |τ| · 2 / (1 - e^{-t})^{3/2}) · |t' - t|`, where
`τ = halfspaceThreshold a b`. It restates `poincare_to_smoothedHalfspace_via_timeShift`. -/
lemma poincare_to_smoothedHalfspace_via_timeShift'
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
  simpa using
    (poincare_to_smoothedHalfspace_via_timeShift (n := n) (f := f) (t := t) ht
      (hPt_interior := hPt_interior) (ρ := ρ) hρ
      (hvtData := hvtData)
      (η := η) (hgrad := hgrad)
      (hg_nonzero := hg_nonzero) (ht_shift_small := ht_shift_small))

end

end Gaussian.RobustBorell
