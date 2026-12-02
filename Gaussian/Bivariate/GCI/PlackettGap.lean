import Gaussian.CDF.Basic
import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Plackett.Formula
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Plackett.Coupling
import Gaussian.Bivariate.GCI.Gap
import Gaussian.Bivariate.Density.PDFProperties

/-!
# Plackett's formula for the rectangle gap

The rectangle gap `gciGap ρ a b = P[X ≤ a, Y ≤ b] - Φ(a)Φ(b)` is differentiable in `ρ ∈ (0, 1)`
with derivative the density at the corner, `bivariateGaussianPDF ρ a b` (Plackett's formula).
Hence it is strictly increasing in `ρ`; `gciGap_strictMonoOn` states this on `(0, 299/300)`.
The file also shows that a nondegenerate linear combination of two independent standard Gaussians
has no atoms (`noAtoms_gaussianLinearCombination`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- For `0 < ρ < 1`, `t ↦ gciGap t a b` is differentiable at `ρ`. -/
lemma gciGap_differentiableAt (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℝ (fun t => gciGap t a b) ρ := by
  unfold gciGap
  -- gciGap = jointCDF - const, so differentiability follows from jointCDF differentiability
  have h_const_diff : DifferentiableAt ℝ (fun _ : ℝ => stdNormalCDF a * stdNormalCDF b) ρ :=
    differentiableAt_const _
  -- The joint CDF is differentiable by Plackett's formula (`plackett_hasDerivAt`)
  have h_jointCDF_diff : DifferentiableAt ℝ
      (fun t => (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b)) ρ :=
    (plackett_hasDerivAt ρ a b hρ hρ1).differentiableAt
  exact h_jointCDF_diff.sub h_const_diff

/-- Plackett's formula for the gap: for `0 < ρ < 1`,
`d/dρ gciGap ρ a b = bivariateGaussianPDF ρ a b`. -/
lemma gciGap_deriv (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    deriv (fun t => gciGap t a b) ρ = bivariateGaussianPDF ρ a b := by
  -- gciGap = joint CDF - constant
  have h_eq : (fun t => gciGap t a b) = (fun t => (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b))
      - (fun _ => stdNormalCDF a * stdNormalCDF b) := by
    ext t; simp only [Pi.sub_apply]; unfold gciGap; rfl
  rw [h_eq]
  have h_diff_cdf : DifferentiableAt ℝ (fun t => (bivariateGaussian t).real (Set.Iic a ×ˢ Set.Iic b)) ρ := by
    exact (plackett_hasDerivAt ρ a b hρ hρ1).differentiableAt
  rw [deriv_sub h_diff_cdf (differentiableAt_const _)]
  simp only [deriv_const, sub_zero]
  exact plackett_formula ρ a b hρ hρ1

/-- If `a² + b² ≠ 0`, the law of `aZ₁ + bZ₂` for independent `Z₁, Z₂ ~ N(0,1)` has no atoms: it
is `N(0, a² + b²)`. -/
lemma noAtoms_gaussianLinearCombination {a b : ℝ} (h : a^2 + b^2 ≠ 0) :
    MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.map (fun z : ℝ × ℝ => a * z.1 + b * z.2)
        ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  have h_nonneg : (0 : ℝ) ≤ a^2 + b^2 := by positivity
  set v : NNReal := ⟨a^2 + b^2, h_nonneg⟩ with hv_def
  have h_ne : v ≠ 0 := by
    rw [ne_eq, NNReal.eq_iff, hv_def]
    simp only [NNReal.coe_zero]
    exact h
  -- The pushforward is gaussianReal 0 (a² + b²), by `gaussianReal_add_gaussianReal_of_indepFun`
  have h_law : MeasureTheory.Measure.map (fun z : ℝ × ℝ => a * z.1 + b * z.2)
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) =
      ProbabilityTheory.gaussianReal 0 v := by
    -- X := a * z.1, Y := b * z.2
    let μ' := ProbabilityTheory.gaussianReal 0 1
    let P' := μ'.prod μ'
    let X : ℝ × ℝ → ℝ := fun z => a * z.1
    let Y : ℝ × ℝ → ℝ := fun z => b * z.2
    -- Independence of X and Y
    have hXY : ProbabilityTheory.IndepFun X Y P' := by
      have h_fst : AEMeasurable (fun x : ℝ => x) μ' := aemeasurable_id
      have h_snd : AEMeasurable (fun x : ℝ => x) μ' := aemeasurable_id
      have h_indep := ProbabilityTheory.indepFun_prod₀ h_fst h_snd
      exact h_indep.comp (measurable_const_mul a) (measurable_const_mul b)
    -- Distribution of X = a * Z₁
    have hX : P'.map X = ProbabilityTheory.gaussianReal 0 ⟨a^2, sq_nonneg a⟩ := by
      have h_prob : μ' Set.univ = 1 := MeasureTheory.measure_univ
      calc P'.map X
        _ = (μ'.prod μ').map ((fun x => a * x) ∘ Prod.fst) := rfl
        _ = (Measure.map Prod.fst (μ'.prod μ')).map (fun x => a * x) := by
            rw [MeasureTheory.Measure.map_map (measurable_const_mul a) measurable_fst]
        _ = (μ' Set.univ • μ').map (fun x => a * x) := by rw [MeasureTheory.Measure.map_fst_prod]
        _ = μ'.map (fun x => a * x) := by rw [h_prob, one_smul]
        _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a)) := by
            rw [ProbabilityTheory.gaussianReal_map_const_mul]
            simp only [mul_zero, mul_one]
        _ = ProbabilityTheory.gaussianReal 0 ⟨a^2, sq_nonneg a⟩ := by
            rw [show (NNReal.mk (a ^ 2) (sq_nonneg a)) = (⟨a ^ 2, sq_nonneg a⟩ : NNReal) by rfl]
    -- Distribution of Y = b * Z₂
    have hY : P'.map Y = ProbabilityTheory.gaussianReal 0 ⟨b^2, sq_nonneg b⟩ := by
      have h_prob : μ' Set.univ = 1 := MeasureTheory.measure_univ
      calc P'.map Y
        _ = (μ'.prod μ').map ((fun x => b * x) ∘ Prod.snd) := rfl
        _ = (Measure.map Prod.snd (μ'.prod μ')).map (fun x => b * x) := by
            rw [MeasureTheory.Measure.map_map (measurable_const_mul b) measurable_snd]
        _ = (μ' Set.univ • μ').map (fun x => b * x) := by rw [MeasureTheory.Measure.map_snd_prod]
        _ = μ'.map (fun x => b * x) := by rw [h_prob, one_smul]
        _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b)) := by
            rw [ProbabilityTheory.gaussianReal_map_const_mul]
            simp only [mul_zero, mul_one]
        _ = ProbabilityTheory.gaussianReal 0 ⟨b^2, sq_nonneg b⟩ := by
            rw [show (NNReal.mk (b ^ 2) (sq_nonneg b)) = (⟨b ^ 2, sq_nonneg b⟩ : NNReal) by rfl]
    have hX_meas : Measurable X := (measurable_const_mul a).comp measurable_fst
    have hY_meas : Measurable Y := (measurable_const_mul b).comp measurable_snd
    have hX_law : ProbabilityTheory.HasLaw X
        (ProbabilityTheory.gaussianReal 0 ⟨a ^ 2, sq_nonneg a⟩) P' :=
      ⟨hX_meas.aemeasurable, hX⟩
    have hY_law : ProbabilityTheory.HasLaw Y
        (ProbabilityTheory.gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩) P' :=
      ⟨hY_meas.aemeasurable, hY⟩
    have h_sum := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      hXY hX_law hY_law
    simp only [add_zero] at h_sum
    change P'.map (X + Y) = ProbabilityTheory.gaussianReal 0 v
    rw [h_sum]
    congr 1
  rw [h_law]
  exact ProbabilityTheory.nullSingletonClass_gaussianReal h_ne

/-- For all `a, b`, `ρ ↦ gciGap ρ a b` is strictly increasing on `(0, 299/300)`: it is continuous
there and its derivative `bivariateGaussianPDF ρ a b` (`gciGap_deriv`) is positive. -/
lemma gciGap_strictMonoOn (a b : ℝ) :
    StrictMonoOn (fun ρ => gciGap ρ a b) (Set.Ioo 0 (299/300)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (299/300))
  · -- Continuity: the joint CDF is the integral of the indicator of
    -- (gaussianCoupling ρ)⁻¹' S, which is continuous in ρ off the null line
    -- {ρz₁ + √(1-ρ²)z₂ = b}; apply dominated convergence with bound 1.
    have h_const_cont : ContinuousOn (fun _ : ℝ => stdNormalCDF a * stdNormalCDF b) (Set.Ioo 0 (299/300)) :=
      continuousOn_const
    -- Continuity on Ioo 0 1, restricted below to Ioo 0 (299/300)
    have h_jointCDF_cont_large : ContinuousOn
        (fun ρ => (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b)) (Set.Ioo 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [continuous_iff_continuousAt]
      intro ⟨ρ, hρ⟩
      let μ := ProbabilityTheory.gaussianReal 0 1
      let S := Set.Iic a ×ˢ Set.Iic b
      have h_rewrite : ∀ t, (bivariateGaussian t).real S =
          (μ.prod μ).real ((gaussianCoupling t) ⁻¹' S) := by
        intro t
        unfold bivariateGaussian MeasureTheory.Measure.real
        rw [MeasureTheory.Measure.map_apply (gaussianCoupling t).measurable
            (measurableSet_Iic.prod measurableSet_Iic)]
      have h_as_integral : ∀ t, (μ.prod μ).real ((gaussianCoupling t) ⁻¹' S) =
          ∫ z, ((gaussianCoupling t) ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ) z ∂(μ.prod μ) := by
        intro t
        rw [← MeasureTheory.integral_indicator_one]
        exact (gaussianCoupling t).measurable (measurableSet_Iic.prod measurableSet_Iic)
      show ContinuousAt ((fun t => (bivariateGaussian t).real S) ∘ Subtype.val) ⟨ρ, hρ⟩
      have h_integral_eq : (fun t => (bivariateGaussian t).real S) =
          (fun t => ∫ z, ((gaussianCoupling t) ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ) z ∂(μ.prod μ)) := by
        ext t; rw [h_rewrite, h_as_integral]
      rw [h_integral_eq]
      have h_val_cont : ContinuousAt (Subtype.val : Set.Ioo (0:ℝ) 1 → ℝ) ⟨ρ, hρ⟩ :=
        continuous_subtype_val.continuousAt
      apply ContinuousAt.comp _ h_val_cont
      apply MeasureTheory.continuousAt_of_dominated (bound := fun _ => 1)
      · -- Measurability
        filter_upwards with t
        exact MeasureTheory.AEStronglyMeasurable.indicator aestronglyMeasurable_const
            ((gaussianCoupling t).measurable (measurableSet_Iic.prod measurableSet_Iic))
      · -- ‖indicator‖ ≤ 1
        filter_upwards with t
        filter_upwards with z
        classical
        rw [Set.indicator_apply]
        split_ifs with h
        · simp only [Pi.one_apply, norm_one, le_refl]
        · norm_num
      · -- The constant bound is integrable
        exact MeasureTheory.integrable_const 1
      · -- A.e. continuity at ρ
        have h_noAtoms : MeasureTheory.NullSingletonClass μ := by
          have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
          exact ProbabilityTheory.nullSingletonClass_gaussianReal h1
        -- The discontinuity set {z : ρ*z.1 + √(1-ρ²)*z.2 = b} is null
        have h_meas_zero : (μ.prod μ) {z : ℝ × ℝ | ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2 = b} = 0 := by
          have h_line_eq : {z : ℝ × ℝ | ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2 = b} =
              (fun z => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) ⁻¹' {b} := by ext; simp
          rw [h_line_eq]
          have h_measurable : Measurable (fun z : ℝ × ℝ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) :=
            (measurable_fst.const_mul ρ).add (measurable_snd.const_mul (Real.sqrt (1 - ρ^2)))
          rw [← MeasureTheory.Measure.map_apply h_measurable (MeasurableSet.singleton b)]
          -- The pushforward under z ↦ ρz₁ + √(1-ρ²)z₂ is N(0, ρ² + (1-ρ²)) = N(0, 1)
          have h_sq_sum : ρ^2 + (Real.sqrt (1 - ρ^2))^2 = 1 := by
            rw [Real.sq_sqrt]
            · ring
            · -- 1 - ρ² ≥ 0
              have hρ_pos := hρ.1
              have hρ_lt := hρ.2
              have : ρ^2 < 1 := by nlinarith [sq_nonneg ρ, sq_nonneg (1 - ρ)]
              linarith
          have h_pushforward_noAtoms : MeasureTheory.NullSingletonClass
              (MeasureTheory.Measure.map (fun z : ℝ × ℝ => ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2)
                (μ.prod μ)) := by
            have h_nonzero : ρ^2 + Real.sqrt (1 - ρ^2)^2 ≠ 0 := by rw [h_sq_sum]; exact one_ne_zero
            exact noAtoms_gaussianLinearCombination h_nonzero
          exact MeasureTheory.measure_singleton b
        filter_upwards [compl_mem_ae_iff.mpr h_meas_zero] with z hz
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
        -- Off the null line the indicator is locally constant near ρ
        have h_cont_expr : Continuous (fun t => t * z.1 + Real.sqrt (1 - t^2) * z.2) :=
          continuous_id.mul continuous_const |>.add <|
            (continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const
        by_cases hz1 : z.1 ≤ a
        · -- z.1 ≤ a: the indicator depends only on the second condition
          by_cases h_lt : ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2 < b
          · -- below the line: the indicator is eventually 1
            have h_eventually_lt : ∀ᶠ t in nhds ρ,
                t * z.1 + Real.sqrt (1 - t^2) * z.2 < b :=
              h_cont_expr.continuousAt.eventually_lt continuousAt_const h_lt
            apply continuousAt_const.congr
            filter_upwards [h_eventually_lt] with t ht
            classical
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, gaussianCoupling_apply]
            rw [ite_eq_left]
            exact ⟨hz1, le_of_lt ht⟩
          · -- above the line: the indicator is eventually 0
            push Not at h_lt
            have h_gt : ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2 > b := lt_of_le_of_ne h_lt (Ne.symm hz)
            have h_eventually_gt : ∀ᶠ t in nhds ρ,
                t * z.1 + Real.sqrt (1 - t^2) * z.2 > b :=
              continuousAt_const.eventually_lt h_cont_expr.continuousAt h_gt
            apply continuousAt_const.congr
            filter_upwards [h_eventually_gt] with t ht
            classical
            simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, gaussianCoupling_apply]
            rw [ite_eq_right]
            intro ⟨_, h_le⟩
            simp only [Set.mem_Iic] at h_le
            linarith
        · -- z.1 > a: the indicator is 0 for every t
          apply continuousAt_const.congr
          filter_upwards with t
          classical
          simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, gaussianCoupling_apply]
          rw [ite_eq_right]
          intro ⟨h, _⟩
          simp only [Set.mem_Iic] at h
          exact hz1 h
    have h_subset : Set.Ioo 0 (299/300 : ℝ) ⊆ Set.Ioo 0 1 := by
      intro x ⟨hx_pos, hx_lt⟩
      exact ⟨hx_pos, by linarith⟩
    have h_jointCDF_cont := h_jointCDF_cont_large.mono h_subset
    exact h_jointCDF_cont.sub h_const_cont
  · -- Positive derivative on the interior
    intro ρ hρ
    rw [interior_Ioo] at hρ
    -- By Plackett's formula the derivative is bivariateGaussianPDF ρ a b > 0
    have h_deriv : deriv (fun t => gciGap t a b) ρ = bivariateGaussianPDF ρ a b :=
      gciGap_deriv ρ a b hρ.1 (by linarith [hρ.2])
    rw [h_deriv]
    have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    exact bivariateGaussianPDF_pos ρ a b hρ_abs

end Gaussian
