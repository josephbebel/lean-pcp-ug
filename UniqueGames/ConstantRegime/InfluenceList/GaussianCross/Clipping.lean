import UniqueGames.ConstantRegime.InfluenceList.GaussianCross.Realization
import Gaussian.Bivariate.MarginalTransfer

/-!
# UniqueGames.ConstantRegime.InfluenceList.GaussianCross.Clipping

Two-endpoint Gaussian clipping estimates for the influence-list route.

The exact canonical realization theorem reduces the smoothed low-degree cross
score to a Gaussian polynomial cross term.  The next analytic step is clipping
those two Gaussian polynomials into `[0,1]` before applying Borell.  This file
proves the general measure-theoretic transfer estimate: if each endpoint is
close to its clamp in Gaussian `L¹` and squared `L²`, then the correlated cross
term changes by the corresponding two-endpoint error.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory _root_.Real
open Gaussian

noncomputable section

variable {n : ℕ}

lemma abs_clampFunction_le_one
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    |Gaussian.clampFunction f x| ≤ 1 := by
  have hx := Gaussian.clampFunction_bounded f x
  rw [abs_le]
  constructor <;> linarith

lemma abs_cross_clamp_pointwise_le
    (f g : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    |f x * g y - Gaussian.clampFunction f x * Gaussian.clampFunction g y|
      ≤
    |f x - Gaussian.clampFunction f x| *
        |g y - Gaussian.clampFunction g y| +
      |f x - Gaussian.clampFunction f x| +
      |g y - Gaussian.clampFunction g y| := by
  let cf := Gaussian.clampFunction f
  let cg := Gaussian.clampFunction g
  let hf := fun z => f z - cf z
  let hg := fun z => g z - cg z
  have hdecomp :
      f x * g y - cf x * cg y =
        cf x * hg y + cg y * hf x + hf x * hg y := by
    dsimp [hf, hg]
    ring
  have hcf : |cf x| ≤ 1 := abs_clampFunction_le_one f x
  have hcg : |cg y| ≤ 1 := abs_clampFunction_le_one g y
  have hhf_nonneg : 0 ≤ |hf x| := abs_nonneg _
  have hhg_nonneg : 0 ≤ |hg y| := abs_nonneg _
  calc
    |f x * g y - cf x * cg y|
        = |cf x * hg y + cg y * hf x + hf x * hg y| := by
          rw [hdecomp]
    _ ≤ |cf x * hg y + cg y * hf x| + |hf x * hg y| := abs_add_le _ _
    _ ≤ |cf x * hg y| + |cg y * hf x| + |hf x * hg y| := by
          linarith [abs_add_le (cf x * hg y) (cg y * hf x)]
    _ = |cf x| * |hg y| + |cg y| * |hf x| + |hf x| * |hg y| := by
          simp [abs_mul, mul_comm]
    _ ≤ 1 * |hg y| + 1 * |hf x| + |hf x| * |hg y| := by
          gcongr
    _ = |hf x| * |hg y| + |hf x| + |hg y| := by ring

lemma abs_mul_le_half_sq_add_sq (a b : ℝ) :
    |a| * |b| ≤ (|a| ^ (2 : ℕ) + |b| ^ (2 : ℕ)) / 2 := by
  nlinarith [sq_nonneg (|a| - |b|)]

/--
Two-endpoint Gaussian clipping transfer for correlated cross stability.

If `f` and `g` are close to their clamps in Gaussian `L¹`, and their squared
clamping errors have means bounded by `δf` and `δg`, then the two-function
Gaussian cross term changes by at most
`(δf + δg) / 2 + εf + εg`.
-/
theorem abs_gaussianCrossStability_sub_clamp_le
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    {εf εg δf δg : ℝ}
    (hfL1 :
      _root_.gaussianMean n (fun x => |f x - Gaussian.clampFunction f x|) ≤ εf)
    (hgL1 :
      _root_.gaussianMean n (fun x => |g x - Gaussian.clampFunction g x|) ≤ εg)
    (hfL2 :
      _root_.gaussianMean n (fun x => (f x - Gaussian.clampFunction f x) ^ (2 : ℕ)) ≤ δf)
    (hgL2 :
      _root_.gaussianMean n (fun x => (g x - Gaussian.clampFunction g x) ^ (2 : ℕ)) ≤ δg)
    (hf_diff_int :
      MeasureTheory.Integrable
        (fun x => f x - Gaussian.clampFunction f x)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_diff_int :
      MeasureTheory.Integrable
        (fun x => g x - Gaussian.clampFunction g x)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hf_diff_sq_int :
      MeasureTheory.Integrable
        (fun x => (f x - Gaussian.clampFunction f x) ^ (2 : ℕ))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_diff_sq_int :
      MeasureTheory.Integrable
        (fun x => (g x - Gaussian.clampFunction g x) ^ (2 : ℕ))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    |gaussianCrossStability n ρ f g -
        gaussianCrossStability n ρ
          (Gaussian.clampFunction f) (Gaussian.clampFunction g)|
      ≤
    (δf + δg) / 2 + εf + εg := by
  let μn : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let γ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  let cf := Gaussian.clampFunction f
  let cg := Gaussian.clampFunction g
  let hf := fun x => f x - cf x
  let hg := fun x => g x - cg x
  have hcf_meas : Measurable cf := by
    unfold cf Gaussian.clampFunction Gaussian.clamp01
    exact measurable_const.max (hf_meas.min measurable_const)
  have hcg_meas : Measurable cg := by
    unfold cg Gaussian.clampFunction Gaussian.clamp01
    exact measurable_const.max (hg_meas.min measurable_const)
  have hhf_meas : Measurable hf := hf_meas.sub hcf_meas
  have hhg_meas : Measurable hg := hg_meas.sub hcg_meas
  have hX_meas : Measurable X :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hY_meas : Measurable Y :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hcf_bdd : ∀ x, |cf x| ≤ 1 := by
    intro x
    exact abs_clampFunction_le_one f x
  have hcg_bdd : ∀ x, |cg x| ≤ 1 := by
    intro x
    exact abs_clampFunction_le_one g x
  have hint_cfXcgY :
      MeasureTheory.Integrable (fun xy => cf (X xy) * cg (Y xy)) μn := by
    refine MeasureTheory.Integrable.of_bound
      (((hcf_meas.comp hX_meas).mul (hcg_meas.comp hY_meas)).aestronglyMeasurable) 1 ?_
    filter_upwards with xy
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (cf (X xy)), hcf_bdd (X xy),
      abs_nonneg (cg (Y xy)), hcg_bdd (Y xy)]
  have hhf_abs_int : MeasureTheory.Integrable (fun x => |hf x|) γ := by
    simpa [γ, hf, cf] using hf_diff_int.abs
  have hhg_abs_int : MeasureTheory.Integrable (fun x => |hg x|) γ := by
    simpa [γ, hg, cg] using hg_diff_int.abs
  have hhf_abs_sq_int :
      MeasureTheory.Integrable (fun x => |hf x| ^ (2 : ℕ)) γ := by
    simpa [γ, hf, cf, sq_abs] using hf_diff_sq_int
  have hhg_abs_sq_int :
      MeasureTheory.Integrable (fun x => |hg x| ^ (2 : ℕ)) γ := by
    simpa [γ, hg, cg, sq_abs] using hg_diff_sq_int
  have hint_hfX : MeasureTheory.Integrable (fun xy => |hf (X xy)|) μn := by
    have h := Gaussian.integrable_comp_X_of_integrable (n := n) (ρ := ρ) hhf_abs_int
    simpa [μn, X, Function.comp_def] using h
  have hint_hgY : MeasureTheory.Integrable (fun xy => |hg (Y xy)|) μn := by
    have h := Gaussian.integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ hhg_abs_int
    simpa [μn, Y, Function.comp_def] using h
  have hint_hfX_sq :
      MeasureTheory.Integrable (fun xy => |hf (X xy)| ^ (2 : ℕ)) μn := by
    have h := Gaussian.integrable_comp_X_of_integrable (n := n) (ρ := ρ) hhf_abs_sq_int
    simpa [μn, X, Function.comp_def] using h
  have hint_hgY_sq :
      MeasureTheory.Integrable (fun xy => |hg (Y xy)| ^ (2 : ℕ)) μn := by
    have h := Gaussian.integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ hhg_abs_sq_int
    simpa [μn, Y, Function.comp_def] using h
  have hint_half_sq :
      MeasureTheory.Integrable
        (fun xy => (|hf (X xy)| ^ (2 : ℕ) + |hg (Y xy)| ^ (2 : ℕ)) / 2) μn := by
    convert (hint_hfX_sq.add hint_hgY_sq).const_mul ((2 : ℝ)⁻¹) using 1
    ext xy
    simp
    ring
  have hprod_aesm :
      AEStronglyMeasurable (fun xy => |hf (X xy)| * |hg (Y xy)|) μn :=
    ((hhf_meas.abs.comp hX_meas).mul (hhg_meas.abs.comp hY_meas)).aestronglyMeasurable
  have hint_prod :
      MeasureTheory.Integrable (fun xy => |hf (X xy)| * |hg (Y xy)|) μn := by
    refine MeasureTheory.Integrable.mono' hint_half_sq hprod_aesm ?_
    filter_upwards with xy
    have hpoint := abs_mul_le_half_sq_add_sq (hf (X xy)) (hg (Y xy))
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ |hf (X xy)| * |hg (Y xy)| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg hnonneg]
    exact hpoint
  have hint_rhs :
      MeasureTheory.Integrable
        (fun xy => |hf (X xy)| * |hg (Y xy)| + |hf (X xy)| + |hg (Y xy)|) μn :=
    (hint_prod.add hint_hfX).add hint_hgY
  have hpoint :
      ∀ xy,
        |f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy)|
          ≤ |hf (X xy)| * |hg (Y xy)| + |hf (X xy)| + |hg (Y xy)| := by
    intro xy
    simpa [cf, cg, hf, hg, add_assoc, add_comm, add_left_comm] using
      abs_cross_clamp_pointwise_le (n := n) f g (X xy) (Y xy)
  have hint_diff :
      MeasureTheory.Integrable
        (fun xy => f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy)) μn := by
    refine MeasureTheory.Integrable.mono' hint_rhs ?_ ?_
    · exact (((hf_meas.comp hX_meas).mul (hg_meas.comp hY_meas)).sub
        ((hcf_meas.comp hX_meas).mul (hcg_meas.comp hY_meas))).aestronglyMeasurable
    · filter_upwards with xy
      rw [Real.norm_eq_abs]
      exact hpoint xy
  have hint_fXgY :
      MeasureTheory.Integrable (fun xy => f (X xy) * g (Y xy)) μn := by
    have h := hint_diff.add hint_cfXcgY
    refine h.congr ?_
    filter_upwards with xy
    change f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy) +
      cf (X xy) * cg (Y xy) = f (X xy) * g (Y xy)
    ring
  have h_abs_integral :
      |∫ xy, f (X xy) * g (Y xy) ∂μn -
          ∫ xy, cf (X xy) * cg (Y xy) ∂μn|
        ≤
      ∫ xy, |f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy)| ∂μn := by
    have hsub :
        ∫ xy, f (X xy) * g (Y xy) ∂μn -
            ∫ xy, cf (X xy) * cg (Y xy) ∂μn =
          ∫ xy, (f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy)) ∂μn :=
      (MeasureTheory.integral_sub hint_fXgY hint_cfXcgY).symm
    rw [hsub]
    simpa [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm
        (f := fun xy => f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy))
        (μ := μn)
  have h_integral_bound :
      ∫ xy, |f (X xy) * g (Y xy) - cf (X xy) * cg (Y xy)| ∂μn
        ≤
      ∫ xy, (|hf (X xy)| * |hg (Y xy)| + |hf (X xy)| + |hg (Y xy)|) ∂μn := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hint_rhs ?_
    · filter_upwards with xy
      exact abs_nonneg _
    · filter_upwards with xy
      exact hpoint xy
  have hsplit_rhs :
      ∫ xy, (|hf (X xy)| * |hg (Y xy)| + |hf (X xy)| + |hg (Y xy)|) ∂μn =
        (∫ xy, |hf (X xy)| * |hg (Y xy)| ∂μn) +
          (∫ xy, |hf (X xy)| ∂μn) +
          (∫ xy, |hg (Y xy)| ∂μn) := by
    have h1 :
        ∫ xy, |hf (X xy)| * |hg (Y xy)| + |hf (X xy)| ∂μn =
          (∫ xy, |hf (X xy)| * |hg (Y xy)| ∂μn) +
            (∫ xy, |hf (X xy)| ∂μn) :=
      MeasureTheory.integral_add hint_prod hint_hfX
    have h2 :
        ∫ xy, (|hf (X xy)| * |hg (Y xy)| + |hf (X xy)|) + |hg (Y xy)| ∂μn =
          (∫ xy, |hf (X xy)| * |hg (Y xy)| + |hf (X xy)| ∂μn) +
            (∫ xy, |hg (Y xy)| ∂μn) :=
      MeasureTheory.integral_add (hint_prod.add hint_hfX) hint_hgY
    linarith
  have int_hfX_eq :
      ∫ xy, |hf (X xy)| ∂μn = ∫ x, |hf x| ∂γ := by
    have hX_ae : AEMeasurable X μn := hX_meas.aemeasurable
    have hmarg : μn.map X = γ := by
      simpa [μn, γ, X] using Gaussian.bivariateGaussian_X_marginal n ρ
    have haesm : AEStronglyMeasurable (fun x => |hf x|) (μn.map X) := by
      rw [hmarg]
      exact (hhf_meas.abs).aestronglyMeasurable
    rw [← MeasureTheory.integral_map hX_ae haesm, hmarg]
  have int_hgY_eq :
      ∫ xy, |hg (Y xy)| ∂μn = ∫ x, |hg x| ∂γ := by
    have hY_ae : AEMeasurable Y μn := hY_meas.aemeasurable
    have hmarg : μn.map Y = γ := by
      simpa [μn, γ, Y] using Gaussian.bivariateGaussian_Y_marginal n ρ hρ
    have haesm : AEStronglyMeasurable (fun x => |hg x|) (μn.map Y) := by
      rw [hmarg]
      exact (hhg_meas.abs).aestronglyMeasurable
    rw [← MeasureTheory.integral_map hY_ae haesm, hmarg]
  have int_hfX_sq_eq :
      ∫ xy, |hf (X xy)| ^ (2 : ℕ) ∂μn = ∫ x, |hf x| ^ (2 : ℕ) ∂γ := by
    have hX_ae : AEMeasurable X μn := hX_meas.aemeasurable
    have hmarg : μn.map X = γ := by
      simpa [μn, γ, X] using Gaussian.bivariateGaussian_X_marginal n ρ
    have haesm : AEStronglyMeasurable (fun x => |hf x| ^ (2 : ℕ)) (μn.map X) := by
      rw [hmarg]
      exact ((hhf_meas.abs).pow_const 2).aestronglyMeasurable
    rw [← MeasureTheory.integral_map hX_ae haesm, hmarg]
  have int_hgY_sq_eq :
      ∫ xy, |hg (Y xy)| ^ (2 : ℕ) ∂μn = ∫ x, |hg x| ^ (2 : ℕ) ∂γ := by
    have hY_ae : AEMeasurable Y μn := hY_meas.aemeasurable
    have hmarg : μn.map Y = γ := by
      simpa [μn, γ, Y] using Gaussian.bivariateGaussian_Y_marginal n ρ hρ
    have haesm : AEStronglyMeasurable (fun x => |hg x| ^ (2 : ℕ)) (μn.map Y) := by
      rw [hmarg]
      exact ((hhg_meas.abs).pow_const 2).aestronglyMeasurable
    rw [← MeasureTheory.integral_map hY_ae haesm, hmarg]
  have hprod_bound :
      ∫ xy, |hf (X xy)| * |hg (Y xy)| ∂μn ≤ (δf + δg) / 2 := by
    have hhalf_bound :
        ∫ xy, |hf (X xy)| * |hg (Y xy)| ∂μn
          ≤
        ∫ xy, (|hf (X xy)| ^ (2 : ℕ) + |hg (Y xy)| ^ (2 : ℕ)) / 2 ∂μn := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hint_half_sq ?_
      · filter_upwards with xy
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      · filter_upwards with xy
        exact abs_mul_le_half_sq_add_sq (hf (X xy)) (hg (Y xy))
    have hhalf_eval :
        ∫ xy, (|hf (X xy)| ^ (2 : ℕ) + |hg (Y xy)| ^ (2 : ℕ)) / 2 ∂μn =
          ((∫ x, |hf x| ^ (2 : ℕ) ∂γ) +
            (∫ x, |hg x| ^ (2 : ℕ) ∂γ)) / 2 := by
      rw [show
          (fun xy => (|hf (X xy)| ^ (2 : ℕ) + |hg (Y xy)| ^ (2 : ℕ)) / 2) =
            fun xy => (2 : ℝ)⁻¹ *
              (|hf (X xy)| ^ (2 : ℕ) + |hg (Y xy)| ^ (2 : ℕ)) by
        funext xy
        ring]
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_add hint_hfX_sq hint_hgY_sq]
      rw [int_hfX_sq_eq, int_hgY_sq_eq]
      ring
    have hf_sq_bound : ∫ x, |hf x| ^ (2 : ℕ) ∂γ ≤ δf := by
      have hconvert :
          (∫ x, |hf x| ^ (2 : ℕ) ∂γ) =
            _root_.gaussianMean n (fun x => (f x - Gaussian.clampFunction f x) ^ (2 : ℕ)) := by
        simp [_root_.gaussianMean, γ, hf, cf, sq_abs]
      rw [hconvert]
      exact hfL2
    have hg_sq_bound : ∫ x, |hg x| ^ (2 : ℕ) ∂γ ≤ δg := by
      have hconvert :
          (∫ x, |hg x| ^ (2 : ℕ) ∂γ) =
            _root_.gaussianMean n (fun x => (g x - Gaussian.clampFunction g x) ^ (2 : ℕ)) := by
        simp [_root_.gaussianMean, γ, hg, cg, sq_abs]
      rw [hconvert]
      exact hgL2
    linarith
  have hhf_bound : ∫ xy, |hf (X xy)| ∂μn ≤ εf := by
    rw [int_hfX_eq]
    simpa [_root_.gaussianMean, γ, hf, cf] using hfL1
  have hhg_bound : ∫ xy, |hg (Y xy)| ∂μn ≤ εg := by
    rw [int_hgY_eq]
    simpa [_root_.gaussianMean, γ, hg, cg] using hgL1
  have htotal :
      ∫ xy, (|hf (X xy)| * |hg (Y xy)| + |hf (X xy)| + |hg (Y xy)|) ∂μn
        ≤
      (δf + δg) / 2 + εf + εg := by
    rw [hsplit_rhs]
    linarith
  unfold gaussianCrossStability Gaussian.gaussianExpectation
  change
    |(∫ xy, f (X xy) * g (Y xy) ∂μn) -
        (∫ xy, cf (X xy) * cg (Y xy) ∂μn)|
      ≤ (δf + δg) / 2 + εf + εg
  exact le_trans h_abs_integral (le_trans h_integral_bound htotal)

end

end UniqueGames.ConstantRegime
