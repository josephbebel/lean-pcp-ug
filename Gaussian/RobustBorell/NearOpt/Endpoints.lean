import Gaussian.RobustBorell.NearOpt.Genuine

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Section 6 outputs with the explicit error term

The Section 6 smoothed-halfspace approximation, with the explicit error `η` of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*, and the time-reversal input derived from
`Section6SharpSymmDiffHypothesis`. The versions with coarser bounds are in the namespace
`Gaussian.RobustBorell.Coarse`. Both statements take `S : Section6Context n`, which has no
instances, so they hold vacuously.
-/

/--
Smoothed-halfspace approximation in Section 6: under `S : Section6Context n` there are
`t ∈ (0,1)`, a halfspace `{⟨a,x⟩ ≥ b}` and the explicit error
`η = (2π)^{-1/2} √(1/(4(1-ρ))) √(((2 k_t)²)^{1-r} (δ/K(t))^r)` (`K = section6_K_paperMoment`) with
`‖P_t f - P_{t'} 1_{⟨a,x⟩ ≥ b}‖₂ ≤ η`, where `t'` is the time attached to the slope norm of the
expected gradient of `v_t f`.
-/
lemma near_opt_to_smoothed_halfspace_l2
    (S : Section6Context n) :
    ∃ (t : ℝ) (t' : ℝ) (a : Fin n → ℝ) (b : ℝ) (η : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ η ∧
      t' = timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t S.F.f))) ∧
      η =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - S.ρ))) *
            Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - S.r)) *
              ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t S.r) ^ S.r))) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t S.F.f)
          (ornsteinUhlenbeck' n t'
            (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ η := by
  obtain ⟨t, htIoo, t', a, b, ht'_eq, hclose⟩ :=
    section6_smoothed_halfspace_l2_from_scaledD0 (n := n)
      (S := S)
  let η : ℝ :=
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (1 / (4 * (1 - S.ρ))) *
        Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - S.r)) *
          ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t S.r) ^ S.r)))
  have hη0 : 0 ≤ η := by
    have h1 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h : 0 < Real.sqrt (2 * Real.pi) := by
        have : 0 < (2 * Real.pi : ℝ) := by nlinarith [Real.pi_pos]
        exact Real.sqrt_pos.2 this
      exact (inv_pos.2 h).le
    refine mul_nonneg h1 ?_
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨t, t', a, b, η, htIoo, hη0, ht'_eq, rfl, ?_⟩
  simpa [η, ht'_eq] using hclose

/--
Section 6 time-reversal input: under `S : Section6Context n` and
`Section6SharpSymmDiffHypothesis f ρ δ r`, `RegularNearOptTimeReversalInputConclusion f ρ δ` holds.
The version with coarser bounds is
`Gaussian.RobustBorell.Coarse.regular_near_opt_to_time_reversal_input`.
-/
theorem regular_near_opt_to_time_reversal_input
    (S : Section6Context n)
    (hsymm_sharp : Section6SharpSymmDiffHypothesis (n := n) S.F.f S.ρ S.δ S.r) :
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  exact regular_near_opt_to_time_reversal_input_genuine_sharp (n := n)
    (S := S)
    (hsymm_sharp := hsymm_sharp)

end Gaussian.RobustBorell
