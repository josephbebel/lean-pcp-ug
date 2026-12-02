import Gaussian.RobustBorell.NearOpt.PerLevel

/-!
# Section 6 time-reversal input from the integrated per-level bound

The *time-reversal input* (`RegularNearOptTimeReversalInputConclusion`) is the conclusion of
Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*: a time `t > 0`, a
halfspace `B = {⟨a,x⟩ ≥ b}` and an error `η` such that the smoothed level sets `P_t 1_{f > u}` are
close in `L²` to `P_t 1_B`, integrated over `u ∈ (0,1]`, with error at most `η`.

* `regular_near_opt_to_time_reversal_input_genuine_of_integrated_perlevel` derives it from an
  integrated per-level `L²` bound for every `t ∈ (0,1)` and every halfspace;
* `regular_near_opt_to_time_reversal_input_genuine_sharp` derives it from the symmetric-difference
  hypothesis `Section6SharpSymmDiffHypothesis`.

Both take `S : Section6Context n`, which has no instances, so they hold vacuously.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- Under `S : Section6Context n`, if for every `t ∈ (0,1)` and every halfspace `B` the integrated
per-level distance `∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du` is at most the explicit Section 6 error
`(2π)^{-1/2} √(1/(4(1-ρ))) √(((2 k_t)²)^{1-r} (δ/K(t))^r)`, then the time-reversal input holds,
with `t` and `B` given by `section6_smoothed_halfspace_l2_from_scaledD0`. -/
theorem regular_near_opt_to_time_reversal_input_genuine_of_integrated_perlevel
    (S : Section6Context n)
    (hδ2_int_sharp :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin n → ℝ, ∀ b : ℝ,
        (∫ u in Set.Ioc (0 : ℝ) 1,
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) S.F.f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (1 / (4 * (1 - S.ρ))) *
              Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - S.r)) *
                ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t S.r) ^ S.r)))) :
    ∃ (t : ℝ) (a : Fin n → ℝ) (b : ℝ) (η : ℝ),
      0 < t ∧ 0 ≤ η ∧
      (∃ K : ℝ, 0 < K ∧ η ≤ K * (S.δ / (1 - S.ρ).sqrt) ^ (1/2 : ℝ)) ∧
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) S.F.f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) S.F.f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) S.F.f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η := by
  rcases section6_smoothed_halfspace_l2_from_scaledD0 (n := n)
      (S := S) with
    ⟨t, ht⟩
  rcases ht with ⟨htIoo, ht⟩
  rcases ht with ⟨t', a, b, ht'_eq, hclose⟩
  have hclose' :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t S.F.f)
          (ornsteinUhlenbeck' n
            (timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t S.F.f))))
            (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - S.ρ))) *
            Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - S.r)) *
              ((S.δ / section6_K_paperMoment (n := n) S.ρ S.F.f t S.r) ^ S.r))) := by
    simpa [ht'_eq] using hclose
  exact
    time_reversal_input_of_scaledD0_and_integrated_perlevel (n := n)
      (f := S.F.f) (hf_meas := S.F.measurable)
      (ρ := S.ρ) (hρ := S.hρ) (δ := S.δ) (hδ := S.hδ) (r := S.r)
      (t := t) (a := a) (b := b) (htIoo := htIoo)
      (_hclose := hclose')
      (hδ2_int := hδ2_int_sharp t htIoo a b)

/-- Under `S : Section6Context n` and `Section6SharpSymmDiffHypothesis f ρ δ r`, the time-reversal
input `RegularNearOptTimeReversalInputConclusion f ρ δ` holds. The symmetric-difference bound is
converted into the integrated per-level `L²` bound by
`section6_integrated_perlevel_l2_from_section6Eta_symmDiff`. -/
theorem regular_near_opt_to_time_reversal_input_genuine_sharp
    (S : Section6Context n)
    (hsymm_sharp : Section6SharpSymmDiffHypothesis (n := n) S.F.f S.ρ S.δ S.r) :
    RegularNearOptTimeReversalInputConclusion (n := n) S.F.f S.ρ S.δ := by
  refine regular_near_opt_to_time_reversal_input_genuine_of_integrated_perlevel (n := n)
    (S := S) ?_
  intro t htIoo a b
  exact section6_integrated_perlevel_l2_from_section6Eta_symmDiff (n := n)
    (f := S.F.f) (ρ := S.ρ) (δ := S.δ) (r := S.r) (t := t) (ht := le_of_lt htIoo.1)
    (hf_meas := S.F.measurable) (a := a) (b := b) (hsymm := hsymm_sharp t htIoo a b)

end Gaussian.RobustBorell
