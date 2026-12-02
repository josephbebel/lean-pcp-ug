import Gaussian.RobustBorell.NearOpt.SmoothedHalfspace

/-!
# Section 6 time-reversal input from an integrated per-level bound

`time_reversal_input_of_scaledD0_and_integrated_perlevel` turns an integrated per-level `L²` bound
for one time `t ∈ (0,1)` and one halfspace into the time-reversal input of Section 6 of
Mossel–Neeman (`RegularNearOptTimeReversalInputConclusion`). `aestronglyMeasurable_perlevel_l1_l2`
gives the measurability in the level `u` of the per-level `L¹` and `L²` distances.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- For measurable `f`, the per-level distances `u ↦ ‖P_t 1_{f>u} - P_t 1_B‖` in `L¹` and in `L²`
are a.e.-strongly measurable on `(0,1]`. -/
lemma aestronglyMeasurable_perlevel_l1_l2
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) :
    MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine ⟨?_, ?_⟩
  · exact aestronglyMeasurable_perlevel_l1Dist (n := n) (f := f) hf_meas a b t
  · exact aestronglyMeasurable_perlevel_l2Dist (n := n) (f := f) hf_meas a b t

/-- If `t ∈ (0,1)` and the integrated per-level distance `∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du` for
`B = {⟨a,x⟩ ≥ b}` is at most the explicit Section 6 error
`η = (2π)^{-1/2} √(1/(4(1-ρ))) √(((2 k_t)²)^{1-r} (δ/K(t))^r)`, then the conclusion of
`RegularNearOptTimeReversalInputConclusion` holds with this `t`, `B` and `η`. The clause
`∃ K > 0, η ≤ K (δ/√(1-ρ))^{1/2}` is witnessed by `K = 1 + η / (δ/√(1-ρ))^{1/2}`, which depends on
`η`. The hypothesis `_hclose` is not used. -/
lemma time_reversal_input_of_scaledD0_and_integrated_perlevel
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (r : ℝ)
    (t : ℝ) (a : Fin n → ℝ) (b : ℝ)
    (htIoo : t ∈ Set.Ioo (0 : ℝ) 1)
    (_hclose :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t f)
          (ornsteinUhlenbeck' n
            (timeOfSlope (slopeNorm (n := n) (expectedGradient (n := n) (v_t t f))))
            (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
              ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r))))
    (hδ2_int :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
              ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r)))) :
    ∃ (t0 : ℝ) (a0 : Fin n → ℝ) (b0 : ℝ) (η : ℝ),
      0 < t0 ∧ 0 ≤ η ∧
      (∃ K : ℝ, 0 < K ∧ η ≤ K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)) ∧
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l1Dist
            (ornsteinUhlenbeck' n t0 (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t0 (gaussianIndicator {x | ∑ i : Fin n, a0 i * x i ≥ b0})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l2Dist
            (ornsteinUhlenbeck' n t0 (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t0 (gaussianIndicator {x | ∑ i : Fin n, a0 i * x i ≥ b0})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t0 (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t0 (gaussianIndicator {x | ∑ i : Fin n, a0 i * x i ≥ b0}))) ≤ η := by
  let η : ℝ :=
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (1 / (4 * (1 - ρ))) *
        Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) *
          ((δ / section6_K_paperMoment (n := n) ρ f t r) ^ r)))
  have hη0 : 0 ≤ η := by
    have h1 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h : 0 < Real.sqrt (2 * Real.pi) := by
        have : 0 < (2 * Real.pi : ℝ) := by nlinarith [Real.pi_pos]
        exact Real.sqrt_pos.2 this
      exact (inv_pos.2 h).le
    refine mul_nonneg h1 ?_
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hηδ :
      ∃ K : ℝ, 0 < K ∧ η ≤ K * (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ) := by
    have h1mρ : 0 < 1 - ρ := by linarith [hρ.2]
    have hsqrt : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ
    have hδ' : 0 < δ / (1 - ρ).sqrt := div_pos hδ hsqrt
    have hs : 0 < (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ) :=
      Real.rpow_pos_of_pos hδ' (1/2 : ℝ)
    let s : ℝ := (δ / (1 - ρ).sqrt) ^ (1/2 : ℝ)
    have hs0 : 0 < s := by simpa [s] using hs
    refine ⟨1 + η / s, by positivity, ?_⟩
    have hs_ne : s ≠ 0 := hs0.ne'
    calc
      η ≤ η + s := by linarith [hs0.le]
      _ = (1 + η / s) * s := by
            field_simp [hs_ne]
            ring
  obtain ⟨hδ1_meas, hδ2_meas⟩ :=
    aestronglyMeasurable_perlevel_l1_l2 (n := n) (f := f) hf_meas (a := a) (b := b) (t := t)
  refine ⟨t, a, b, η, htIoo.1, hη0, hηδ, hδ1_meas, hδ2_meas, ?_⟩
  simpa [η] using hδ2_int

end Gaussian.RobustBorell
