import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperSharp
import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize

/-!
# Norm/noise sensitivity for halfspaces with a nonzero normal

`l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp_min` bounds
`‖P_t 1_B - P_{t+s} 1_B‖₂` by a multiple of `|s|` for halfspaces with a unit normal
(`∑ i, (a i)^2 = 1`). Mossel–Neeman, *Robust optimality of Gaussian noise stability*, often give
halfspaces only up to scaling of the normal vector. This file normalizes a nonzero normal `a` and
transfers the bound along the equality of the underlying halfspaces.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/--
Time-shift bound for the halfspace `B = {⟨a, x⟩ ≥ b}` with a nonzero normal `a`: for `t > 0` and
`|s| ≤ min (t/2) (1/2)`, `‖P_t 1_B - P_{t+s} 1_B‖₂` is at most
`(2π)^{-1/2} (2e^{2t} / (e^t - 1)^{3/2} + |bN| · 2 / (1 - e^{-t})^{3/2}) |s|`,
where `bN = b / √(∑ a_i^2)` is the normalized threshold (`halfspaceThreshold a b`).

The halfspace is unchanged by scaling `(a,b)` by a positive constant, so the proof applies the
unit-normal bound to `(a / √(∑ a_i^2), bN)`.
-/
theorem l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_of_nonzero
    (a : Fin n → ℝ) (b t s : ℝ) (ha : a ≠ 0) (ht : 0 < t)
    (hs : |s| ≤ min (t / 2) (1 / 2)) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (halfspaceSet (n := n) a b)))
      (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (halfspaceSet (n := n) a b))) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
            |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s| := by
  -- `bN` is a `let`, so it is definitionally `halfspaceThreshold a b`.
  let aN := halfspaceNormal (n := n) a
  let bN := halfspaceThreshold (n := n) a b
  have haN_norm : ∑ i : Fin n, (aN i) ^ 2 = 1 := halfspaceNormal_sum_sq (n := n) a ha
  have hEq : halfspaceSet (n := n) aN bN = halfspaceSet (n := n) a b :=
    halfspaceSet_normalize_eq (n := n) a b ha
  -- Apply the normalized bound to the normalized presentation.
  have h_main :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (halfspaceSet (n := n) aN bN)))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (halfspaceSet (n := n) aN bN))) ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ *
            ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
              |bN| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s| := by
    simpa [halfspaceSet] using
      (l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp_min (n := n)
        (a := aN) (ha_norm := haN_norm) (b := bN) (t := t) (s := s) ht hs)
  simpa [hEq] using h_main

/--
If `B = {x | ∑ i, a i * x i ≥ b}` for some `a ≠ 0`, then for `t > 0` and
`|s| ≤ min (t/2) (1/2)` there is `C ≥ 0` with `‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ C |s|` (the constant
of `l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_of_nonzero`).
-/
theorem l2Dist_ornsteinUhlenbeck'_gaussianIndicator_halfspace_timeShift_le_of_IsHalfspace
    (B : Set (Fin n → ℝ)) (hB : IsHalfspace B)
    (t s : ℝ) (ht : 0 < t) (hs : |s| ≤ min (t / 2) (1 / 2))
    (hB_nontriv : ∃ (a : Fin n → ℝ) (b : ℝ), a ≠ 0 ∧ B = {x | ∑ i : Fin n, a i * x i ≥ b}) :
    ∃ C : ℝ, 0 ≤ C ∧
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator B))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ C * |s| := by
  rcases hB_nontriv with ⟨a, b, ha, rfl⟩
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ *
      ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
        |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ))), ?_, ?_⟩
  · -- `e^t - 1 > 0` and `1 - e^{-t} > 0`, for `positivity`.
    have h1 : 0 < rexp t - 1 := by
      have : 1 < rexp t := Real.one_lt_exp_iff.2 ht
      linarith
    have h2 : 0 < 1 - rexp (-t) := by
      have : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
      linarith
    positivity
  · -- rewrite `{x | ∑ i, a i * x i ≥ b}` as `halfspaceSet a b`
    simpa [halfspaceSet, mul_assoc, mul_left_comm, mul_comm] using
      (l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_of_nonzero (n := n)
        (a := a) (b := b) (t := t) (s := s) ha ht hs)
end
end Gaussian.RobustBorell
