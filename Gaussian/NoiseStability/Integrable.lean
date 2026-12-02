import Gaussian.NoiseStability.Basic

/-!
# Integrability of the noise-stability integrand

For bounded measurable `f`, the integrand `f(X) f(ρX + √(1-ρ²)Z)` is integrable on `γⁿ ⊗ γⁿ`.
-/

namespace Gaussian
/-- For bounded measurable `f`, the integrand `(z₁, z₂) ↦ f(z₁) f(ρz₁ + √(1-ρ²) z₂)` is
integrable on `γⁿ ⊗ γⁿ`; this is the integrability hypothesis needed to apply Fubini to the
noise-stability integral. -/
lemma gaussianNoiseStability_integrable (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    MeasureTheory.Integrable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i))
        ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).prod
         (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) := by
  -- The integrand is bounded by `M²`, and bounded measurable functions are integrable on a
  -- probability space.
  obtain ⟨M, hM⟩ := hf_bdd
  have hbdd : ∀ z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ),
      ‖f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i)‖ ≤ M * M := by
    intro z₁z₂
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |f z₁z₂.1| ≤ M := hM _
    have h2 : |f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i)| ≤ M := hM _
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) h1
    exact mul_le_mul h1 h2 (abs_nonneg _) hM_nn
  have hmeas : Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
      f z₁z₂.1 * f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i)) := by
    apply Measurable.mul
    · exact hf_meas.comp measurable_fst
    · apply hf_meas.comp
      apply Measurable.of_eval
      intro i
      exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
            (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (M * M)
    (Filter.Eventually.of_forall hbdd)
end Gaussian
