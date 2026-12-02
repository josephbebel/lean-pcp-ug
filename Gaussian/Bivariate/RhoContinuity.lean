import Gaussian.Bivariate.GCI.PlackettGap

/-!
# Continuity in the bivariate Gaussian correlation parameter

For fixed thresholds, the rectangle probability `P[X ≤ a, Y ≤ b]` under
`bivariateGaussian ρ` is continuous in `ρ` on `(0, 1)`, by dominated convergence.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/--
For fixed rectangle thresholds, the bivariate Gaussian rectangle probability is
continuous as a function of the correlation parameter on `(0,1)`.
-/
theorem bivariateGaussian_rectangleCDF_continuousOn_rho_Ioo
    (a b : ℝ) :
    ContinuousOn
      (fun ρ : ℝ =>
        (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b))
      (Set.Ioo (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_continuousAt]
  intro ⟨ρ, hρ⟩
  let μ := ProbabilityTheory.gaussianReal 0 1
  let S := Set.Iic a ×ˢ Set.Iic b
  have h_rewrite :
      ∀ t : ℝ, (bivariateGaussian t).real S =
        (μ.prod μ).real ((gaussianCoupling t) ⁻¹' S) := by
    intro t
    unfold bivariateGaussian Measure.real
    rw [Measure.map_apply (gaussianCoupling t).measurable
      (measurableSet_Iic.prod measurableSet_Iic)]
  have h_as_integral :
      ∀ t : ℝ, (μ.prod μ).real ((gaussianCoupling t) ⁻¹' S) =
        ∫ z, ((gaussianCoupling t) ⁻¹' S).indicator
          (1 : ℝ × ℝ → ℝ) z ∂(μ.prod μ) := by
    intro t
    rw [← integral_indicator_one]
    exact (gaussianCoupling t).measurable
      (measurableSet_Iic.prod measurableSet_Iic)
  show ContinuousAt
    ((fun t : ℝ => (bivariateGaussian t).real S) ∘
      Subtype.val) ⟨ρ, hρ⟩
  have h_integral_eq :
      (fun t : ℝ => (bivariateGaussian t).real S) =
        fun t : ℝ =>
          ∫ z, ((gaussianCoupling t) ⁻¹' S).indicator
            (1 : ℝ × ℝ → ℝ) z ∂(μ.prod μ) := by
    ext t
    rw [h_rewrite, h_as_integral]
  rw [h_integral_eq]
  have h_val_cont :
      ContinuousAt (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⟨ρ, hρ⟩ :=
    continuous_subtype_val.continuousAt
  apply ContinuousAt.comp _ h_val_cont
  apply MeasureTheory.continuousAt_of_dominated (bound := fun _ => 1)
  · filter_upwards with t
    exact AEStronglyMeasurable.indicator aestronglyMeasurable_const
      ((gaussianCoupling t).measurable
        (measurableSet_Iic.prod measurableSet_Iic))
  · filter_upwards with t
    filter_upwards with z
    classical
    rw [Set.indicator_apply]
    split_ifs with h
    · simp
    · norm_num
  · exact integrable_const 1
  · have h_noAtoms : MeasureTheory.NullSingletonClass μ := by
      have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
      exact ProbabilityTheory.nullSingletonClass_gaussianReal h1
    have h_meas_zero :
        (μ.prod μ)
            {z : ℝ × ℝ |
              ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2 = b}
          = 0 := by
      have h_line_eq :
          {z : ℝ × ℝ |
              ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2 = b}
            =
          (fun z : ℝ × ℝ =>
            ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2) ⁻¹' {b} := by
        ext z
        simp
      rw [h_line_eq]
      have h_measurable :
          Measurable
            (fun z : ℝ × ℝ =>
              ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2) :=
        (measurable_fst.const_mul ρ).add
          (measurable_snd.const_mul (Real.sqrt (1 - ρ ^ (2 : ℕ))))
      rw [← Measure.map_apply h_measurable (MeasurableSet.singleton b)]
      have h_sq_sum :
          ρ ^ (2 : ℕ) + Real.sqrt (1 - ρ ^ (2 : ℕ)) ^ (2 : ℕ) = 1 := by
        rw [Real.sq_sqrt]
        · ring
        · have : ρ ^ (2 : ℕ) < 1 := by
            nlinarith [sq_nonneg ρ, sq_nonneg (1 - ρ), hρ.1, hρ.2]
          linarith
      have h_pushforward_noAtoms : MeasureTheory.NullSingletonClass
          (Measure.map
            (fun z : ℝ × ℝ =>
              ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2)
            (μ.prod μ)) := by
        have h_nonzero :
            ρ ^ (2 : ℕ) + Real.sqrt (1 - ρ ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 0 := by
          rw [h_sq_sum]
          exact one_ne_zero
        exact noAtoms_gaussianLinearCombination h_nonzero
      exact measure_singleton b
    filter_upwards [compl_mem_ae_iff.mpr h_meas_zero] with z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
    have h_cont_expr :
        Continuous
          (fun t : ℝ =>
            t * z.1 + Real.sqrt (1 - t ^ (2 : ℕ)) * z.2) :=
      continuous_id.mul continuous_const |>.add <|
        (continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const
    by_cases hz1 : z.1 ≤ a
    · by_cases h_lt :
          ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2 < b
      · have h_eventually_lt : ∀ᶠ t in nhds ρ,
            t * z.1 + Real.sqrt (1 - t ^ (2 : ℕ)) * z.2 < b :=
          h_cont_expr.continuousAt.eventually_lt continuousAt_const h_lt
        apply continuousAt_const.congr
        filter_upwards [h_eventually_lt] with t ht
        classical
        simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage,
          gaussianCoupling]
        rw [ite_eq_left]
        exact ⟨hz1, le_of_lt ht⟩
      · push Not at h_lt
        have h_gt :
            b < ρ * z.1 + Real.sqrt (1 - ρ ^ (2 : ℕ)) * z.2 :=
          lt_of_le_of_ne h_lt (Ne.symm hz)
        have h_eventually_gt : ∀ᶠ t in nhds ρ,
            b < t * z.1 + Real.sqrt (1 - t ^ (2 : ℕ)) * z.2 :=
          continuousAt_const.eventually_lt h_cont_expr.continuousAt h_gt
        apply continuousAt_const.congr
        filter_upwards [h_eventually_gt] with t ht
        classical
        simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage,
          gaussianCoupling]
        rw [ite_eq_right]
        intro hmem
        exact not_lt.mpr hmem.2 ht
    · apply continuousAt_const.congr
      filter_upwards with t
      classical
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage,
        gaussianCoupling]
      rw [ite_eq_right]
      intro hmem
      exact hz1 hmem.1

/--
For `0 < ρ < 1`, the rectangle probability `t ↦ P[X ≤ a, Y ≤ b]` under `bivariateGaussian t`
is continuous at `ρ`.
-/
theorem bivariateGaussian_rectangleCDF_continuousAt_rho
    {a b ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousAt
      (fun t : ℝ =>
        (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b)) ρ := by
  exact
    (bivariateGaussian_rectangleCDF_continuousOn_rho_Ioo a b).continuousAt
      (isOpen_Ioo.mem_nhds hρ)

end

end Gaussian
