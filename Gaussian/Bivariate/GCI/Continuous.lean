import Gaussian.Bivariate.GCI.Basic
import Gaussian.Bivariate.GCI.Gap

/-!
# Continuity of the GCI gap at zero correlation

The rectangle gap `gciGap ρ a b = P[X ≤ a, Y ≤ b] - Φ(a)Φ(b)` of the bivariate Gaussian (whose
nonnegativity for `ρ ≥ 0` is the quadrant correlation inequality) is continuous in `ρ` at
`ρ = 0`.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- The rectangle gap `ρ ↦ gciGap ρ a b` is continuous at `ρ = 0`.

Writing `(X, Y) = (Z₁, ρZ₁ + √(1-ρ²)Z₂)` with `Z₁, Z₂` independent standard Gaussians, the
joint CDF is the integral of the indicator of `{z₁ ≤ a, ρz₁ + √(1-ρ²)z₂ ≤ b}`. For `z₂ ≠ b` this
indicator is locally constant in `ρ` near `0`, and `{z₂ = b}` is a null set, so dominated
convergence (with bound `1`) gives continuity. -/
lemma gciGap_continuousAt_zero (a b : ℝ) : ContinuousAt (fun ρ => gciGap ρ a b) 0 := by
  unfold gciGap
  apply ContinuousAt.sub
  · -- Continuity of ρ ↦ (bivariateGaussian ρ).real (Iic a ×ˢ Iic b) at ρ = 0
    let μ := ProbabilityTheory.gaussianReal 0 1
    let S := Set.Iic a ×ˢ Set.Iic b
    -- Step 1: (bivariateGaussian ρ).real S = (μ.prod μ).real ((gaussianCoupling ρ)⁻¹' S)
    have h_rewrite : ∀ ρ, (bivariateGaussian ρ).real S =
        (μ.prod μ).real ((gaussianCoupling ρ) ⁻¹' S) := by
      intro ρ
      unfold bivariateGaussian MeasureTheory.Measure.real
      rw [MeasureTheory.Measure.map_apply (gaussianCoupling ρ).measurable
          (measurableSet_Iic.prod measurableSet_Iic)]
    -- Step 2: write the measure as the integral of an indicator
    have h_as_integral : ∀ ρ, (μ.prod μ).real ((gaussianCoupling ρ) ⁻¹' S) =
        ∫ z, ((gaussianCoupling ρ) ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ) z ∂(μ.prod μ) := by
      intro ρ
      rw [← MeasureTheory.integral_indicator_one]
      exact (gaussianCoupling ρ).measurable (measurableSet_Iic.prod measurableSet_Iic)
    -- Step 3: dominated convergence. For z.2 ≠ b the indicator is locally constant in ρ near 0,
    -- and {z | z.2 = b} is null since the Gaussian has no atoms.
    have h_jointCDF_cont : ContinuousAt
        (fun ρ => (bivariateGaussian ρ).real S) 0 := by
      simp_rw [h_rewrite, h_as_integral]
      apply MeasureTheory.continuousAt_of_dominated (bound := fun _ => 1)
      · -- Measurability
        filter_upwards with ρ
        exact MeasureTheory.AEStronglyMeasurable.indicator aestronglyMeasurable_const
            ((gaussianCoupling ρ).measurable (measurableSet_Iic.prod measurableSet_Iic))
      · -- ‖indicator‖ ≤ 1
        filter_upwards with ρ
        filter_upwards with z
        classical
        rw [Set.indicator_apply]
        split_ifs with h
        · norm_num
        · norm_num
      · -- The constant bound is integrable
        exact MeasureTheory.integrable_const 1
      · -- A.e. continuity at ρ = 0
        have h_noAtoms : MeasureTheory.NullSingletonClass μ := by
          have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
          exact ProbabilityTheory.nullSingletonClass_gaussianReal h1
        have h_meas_zero : (μ.prod μ) {z : ℝ × ℝ | z.2 = b} = 0 := by
          have h_eq : {z : ℝ × ℝ | z.2 = b} = Prod.snd ⁻¹' {b} := by ext; simp
          rw [h_eq]
          rw [← MeasureTheory.Measure.map_apply measurable_snd (MeasurableSet.singleton b)]
          -- (μ.prod μ).map Prod.snd = μ
          rw [MeasureTheory.Measure.map_snd_prod]
          simp only [MeasureTheory.measure_univ, one_smul]
          -- μ {b} = 0 since Gaussian has no atoms
          exact MeasureTheory.measure_singleton b
        filter_upwards [compl_mem_ae_iff.mpr h_meas_zero] with z hz
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
        -- At ρ = 0, gaussianCoupling 0 z = z, so the condition is z.1 ≤ a ∧ z.2 ≤ b
        by_cases hz1 : z.1 ≤ a
        · -- z.1 ≤ a: the indicator depends only on the second condition
          by_cases hz2 : z.2 < b
          · -- z.2 < b: the indicator is eventually 1 near ρ = 0
            have h_cont_expr : Continuous (fun ρ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) :=
              continuous_id.mul continuous_const |>.add <|
                (continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const
            have h_eventually_lt : ∀ᶠ ρ in nhds (0 : ℝ),
                ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2 < b := by
              have hcont : ContinuousAt (fun ρ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) 0 :=
                h_cont_expr.continuousAt
              have h_val : (fun ρ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) 0 < b := by
                simp only [sq, mul_zero, sub_zero, Real.sqrt_one, one_mul, zero_mul, zero_add]
                exact hz2
              exact hcont.eventually_lt continuousAt_const h_val
            apply continuousAt_const.congr
            filter_upwards [h_eventually_lt] with ρ hρ
            classical
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, gaussianCoupling_apply]
            rw [ite_eq_left]
            exact ⟨hz1, le_of_lt hρ⟩
          · -- z.2 > b: the indicator is eventually 0 near ρ = 0
            push Not at hz2
            have hz2_gt : z.2 > b := lt_of_le_of_ne hz2 (Ne.symm hz)
            have h_cont_expr : Continuous (fun ρ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) :=
              continuous_id.mul continuous_const |>.add <|
                (continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const
            have h_eventually_gt : ∀ᶠ ρ in nhds (0 : ℝ),
                ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2 > b := by
              have hcont : ContinuousAt (fun ρ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) 0 :=
                h_cont_expr.continuousAt
              have h_val : b < (fun ρ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) 0 := by
                simp only [sq, mul_zero, sub_zero, Real.sqrt_one, one_mul, zero_mul, zero_add]
                exact hz2_gt
              exact continuousAt_const.eventually_lt hcont h_val
            apply continuousAt_const.congr
            filter_upwards [h_eventually_gt] with ρ hρ
            classical
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, gaussianCoupling_apply]
            rw [ite_eq_right]
            intro ⟨_, h_le⟩
            simp only [Set.mem_Iic] at h_le
            linarith
        · -- z.1 > a: the indicator is 0 for every ρ
          apply continuousAt_const.congr
          filter_upwards with ρ
          classical
          simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, gaussianCoupling_apply]
          rw [ite_eq_right]
          intro ⟨h, _⟩
          simp only [Set.mem_Iic] at h
          exact hz1 h
    exact h_jointCDF_cont
  · -- The second term stdNormalCDF a * stdNormalCDF b is constant in ρ
    exact continuousAt_const
end Gaussian
