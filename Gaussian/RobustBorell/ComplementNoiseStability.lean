import Gaussian.RobustBorell.ComplementNoiseStabilityCore
import Gaussian.Borell.J.Measurability
import Gaussian.Borell.J.NoiseStability
import Gaussian.Borell.J.Range
import Gaussian.Bivariate.Product

/-!
# Noise stability of the complement `1 - f`

For measurable `f` with values in `(0,1)` and Gaussian mean `1/2`, the `J`-noise stability
`E[J(f(X), f(Y); ρ)]` of `1 - f` equals that of `f`, because
`J(1 - x, 1 - y; ρ) = 1 - x - y + J(x, y; ρ)` and both marginals of the correlated pair have mean
`1/2`. Hence near-optimality `J_ρ(f, f) ≥ J(1/2, 1/2; ρ) - δ` passes to `1 - f`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace OneFunc

/-- For measurable `f` with values in `(0,1)`, Gaussian mean `1/2` and `0 < ρ < 1`, the
`J`-noise stability of `1 - f` equals that of `f`. -/
lemma gaussianNoiseStabilityJ'_one_sub_self_eq_self_of_mean_half
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    gaussianNoiseStabilityJ' n ρ (fun x => 1 - f x) (fun x => 1 - f x) =
      gaussianNoiseStabilityJ' n ρ f f := by
  let μn : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    have hx := hf_strict x
    constructor <;> linarith
  have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
    exact integrable_of_measurable_range01 (n := n) (f := f) hf_meas hf_range
  have hfst_int : MeasureTheory.Integrable (fun xy => f (projFstPi (n := n) xy)) μn := by
    simpa [μn, bivariateGaussianPi] using
      integrable_comp_projFstPi (n := n) (ρ := ρ) (f := f) hf_int
  have hsnd_int : MeasureTheory.Integrable (fun xy => f (projSndPi (n := n) xy)) μn := by
    simpa [μn, bivariateGaussianPi] using
      integrable_comp_projSndPi (n := n) (ρ := ρ) hρ (f := f) hf_int
  have hJ_int : MeasureTheory.Integrable
      (fun xy => borellJ (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ) μn := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact
        ((borellJ_measurable ρ hρ).comp
          (Measurable.prodMk (hf_meas.comp measurable_projFstPi)
            (hf_meas.comp measurable_projSndPi))).aestronglyMeasurable
    · filter_upwards with xy
      rw [Real.norm_eq_abs]
      have hJ_range := borellJ_range
        (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ
        (hf_range (projFstPi (n := n) xy)) (hf_range (projSndPi (n := n) xy)) hρ
      rw [abs_of_nonneg hJ_range.1]
      exact le_trans hJ_range.2
        (le_trans (min_le_left _ _) (hf_range (projFstPi (n := n) xy)).2)
  have h_int_fst :
      ∫ xy, f (projFstPi (n := n) xy) ∂μn = gaussianMean n f := by
    simpa [μn, bivariateGaussianPi, gaussianMean] using
      integral_comp_projFstPi (n := n) (ρ := ρ) (f := f) hf_int
  have h_int_snd :
      ∫ xy, f (projSndPi (n := n) xy) ∂μn = gaussianMean n f := by
    simpa [μn, bivariateGaussianPi, gaussianMean] using
      integral_comp_projSndPi (n := n) (ρ := ρ) hρ (f := f) hf_int
  have hInt_one : ∫ xy, (1 : ℝ) ∂μn = 1 := by
    simp [μn]
  have hsub1_int : MeasureTheory.Integrable (fun xy => (1 : ℝ) - f (projFstPi (n := n) xy)) μn :=
    (MeasureTheory.integrable_const 1).sub hfst_int
  have hsub2_int :
      MeasureTheory.Integrable
        (fun xy => ((1 : ℝ) - f (projFstPi (n := n) xy)) - f (projSndPi (n := n) xy)) μn :=
    hsub1_int.sub hsnd_int
  have hpoint :
      ∀ xy,
        borellJ (1 - f (projFstPi (n := n) xy)) (1 - f (projSndPi (n := n) xy)) ρ =
          1 - f (projFstPi (n := n) xy) - f (projSndPi (n := n) xy) +
            borellJ (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ := by
    intro xy
    simpa using borellJ_one_sub_one_sub_of_strict hρ
      (hf_strict (projFstPi (n := n) xy)) (hf_strict (projSndPi (n := n) xy))
  have hJ_eq :
      gaussianNoiseStabilityJ' n ρ f f =
        ∫ xy, borellJ (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ ∂μn := by
    unfold gaussianNoiseStabilityJ'
    simp only [μn]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with xy
    rfl
  calc
    gaussianNoiseStabilityJ' n ρ (fun x => 1 - f x) (fun x => 1 - f x)
        = ∫ xy,
            (1 - f (projFstPi (n := n) xy) - f (projSndPi (n := n) xy) +
              borellJ (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ) ∂μn := by
            unfold gaussianNoiseStabilityJ'
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with xy
            exact hpoint xy
    _ = ∫ xy, (((1 : ℝ) - f (projFstPi (n := n) xy)) - f (projSndPi (n := n) xy)) ∂μn +
          gaussianNoiseStabilityJ' n ρ f f := by
          have hEq :
              (fun xy =>
                1 - f (projFstPi (n := n) xy) - f (projSndPi (n := n) xy) +
                  borellJ (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ)
                =
              (fun xy =>
                (((1 : ℝ) - f (projFstPi (n := n) xy)) - f (projSndPi (n := n) xy)) +
                  borellJ (f (projFstPi (n := n) xy)) (f (projSndPi (n := n) xy)) ρ) := by
                funext xy
                ring
          rw [hEq, MeasureTheory.integral_add hsub2_int hJ_int, hJ_eq]
    _ = (((∫ xy, (1 : ℝ) ∂μn) - ∫ xy, f (projFstPi (n := n) xy) ∂μn) -
            ∫ xy, f (projSndPi (n := n) xy) ∂μn) + gaussianNoiseStabilityJ' n ρ f f := by
          rw [MeasureTheory.integral_sub hsub1_int hsnd_int,
            MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hfst_int]
    _ = (1 - gaussianMean n f - gaussianMean n f) + gaussianNoiseStabilityJ' n ρ f f := by
          rw [hInt_one, h_int_fst, h_int_snd]
    _ = gaussianNoiseStabilityJ' n ρ f f := by
          have hhalf : gaussianMean n f = (1 / 2 : ℝ) := h_mean
          linarith

/-- Near-optimality `J_ρ(f, f) ≥ J(1/2, 1/2; ρ) - δ` of `f` passes to `1 - f`, under the
hypotheses of `gaussianNoiseStabilityJ'_one_sub_self_eq_self_of_mean_half`. -/
lemma near_opt_one_sub_of_mean_half
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ))
    {δ : ℝ}
    (h_near :
      gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1 / 2) (1 / 2) ρ - δ) :
    gaussianNoiseStabilityJ' n ρ (fun x => 1 - f x) (fun x => 1 - f x) ≥
      borellJ (1 / 2) (1 / 2) ρ - δ := by
  simpa [gaussianNoiseStabilityJ'_one_sub_self_eq_self_of_mean_half
    (n := n) (f := f) hf_meas hf_strict hρ h_mean] using h_near

end OneFunc

end

end Gaussian.RobustBorell
