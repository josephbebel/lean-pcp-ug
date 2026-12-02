import Gaussian.Measure.Range01.Affine
import Invariance.Mossel.GaussianThreshold.Defs
import Gaussian.Borell.J.Measurability
import Gaussian.Borell.StabilityBound
import Gaussian.OU.Regularization.Main
import Gaussian.NoiseOp.Limits

/-!
# Borell's theorem in Mossel's product-stability form

This module states the Gaussian Borell theorem in the notation of Section 5 of Mossel, *Gaussian
bounds for noise correlation of functions*. The main product functional here is `E[f(X) g(Y)]`
for a coordinatewise `ρ`-correlated Gaussian pair, and the main result is `mossel_cor_bor`,
Theorem 5.1 of the paper for `0 < ρ < 1`. It is derived from the `J`-functional form of Borell's
theorem by regularizing measurable `[0,1]`-valued inputs.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

/--
Two-function Gaussian product stability:
`E[f(X) g(Y)]` where `(X_i,Y_i)` are independent `ρ`-correlated standard
Gaussian pairs.
-/
def gaussianProductStability (n : ℕ) (ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  let μn := Measure.pi (fun _ : Fin n => Gaussian.bivariateGaussian ρ)
  ∫ xy : Fin n → ℝ × ℝ,
    f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn

/--
Pointwise `xy ≤ J_ρ(x,y)` integrated over the correlated Gaussian coupling.
This relates Mossel's product stability to the `J`-stability functional used in the Borell
semigroup proof.
-/
theorem gaussianProductStability_le_gaussianNoiseStabilityJ'
    (n : ℕ) (ρ : ℝ) (f g : (Fin n → ℝ) → ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    gaussianProductStability n ρ f g ≤ Gaussian.gaussianNoiseStabilityJ' n ρ f g := by
  classical
  let μ2n : Measure (Fin n → ℝ × ℝ) :=
    Measure.pi (fun _ : Fin n => Gaussian.bivariateGaussian ρ)
  let xCoords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let yCoords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have hx_meas : Measurable xCoords := by
    simpa [xCoords] using
      (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
  have hy_meas : Measurable yCoords := by
    simpa [yCoords] using
      (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
  have hmul_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ => f (xCoords xy) * g (yCoords xy)) :=
    (hf_meas.comp hx_meas).mul (hg_meas.comp hy_meas)
  have hpair_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ => (f (xCoords xy), g (yCoords xy))) :=
    Measurable.prodMk (hf_meas.comp hx_meas) (hg_meas.comp hy_meas)
  have hJ_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ =>
        Gaussian.borellJ (f (xCoords xy)) (g (yCoords xy)) ρ) :=
    (Gaussian.borellJ_measurable ρ hρ).comp hpair_meas
  have hmul_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => f (xCoords xy) * g (yCoords xy)) μ2n := by
    refine Integrable.of_bound hmul_meas.aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hf := hf_range (xCoords xy)
    have hg := hg_range (yCoords xy)
    have hprod_le_one : f (xCoords xy) * g (yCoords xy) ≤ (1 : ℝ) := by
      simpa using mul_le_mul hf.2 hg.2 hg.1 (by norm_num : (0 : ℝ) ≤ 1)
    have habs :
        |f (xCoords xy) * g (yCoords xy)| ≤ (1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hf.1, abs_of_nonneg hg.1]
      exact hprod_le_one
    simpa [Real.norm_eq_abs] using habs
  have hJ_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ => Gaussian.borellJ (f (xCoords xy)) (g (yCoords xy)) ρ) μ2n := by
    refine Integrable.of_bound hJ_meas.aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hf := hf_range (xCoords xy)
    have hg := hg_range (yCoords xy)
    have hJ := Gaussian.borellJ_range (f (xCoords xy)) (g (yCoords xy)) ρ hf hg hρ
    have hJ_le_one : Gaussian.borellJ (f (xCoords xy)) (g (yCoords xy)) ρ ≤ (1 : ℝ) :=
      le_trans hJ.2 (le_trans (min_le_left _ _) hf.2)
    simpa [Real.norm_eq_abs, abs_of_nonneg hJ.1] using hJ_le_one
  have hpoint :
      (fun xy : Fin n → ℝ × ℝ => f (xCoords xy) * g (yCoords xy)) ≤
        (fun xy : Fin n → ℝ × ℝ =>
          Gaussian.borellJ (f (xCoords xy)) (g (yCoords xy)) ρ) := by
    intro xy
    exact Gaussian.mul_le_borellJ_of_Icc (f (xCoords xy)) (g (yCoords xy)) ρ
      (hf_range (xCoords xy)) (hg_range (yCoords xy)) hρ
  have hle :
      (∫ xy : Fin n → ℝ × ℝ, f (xCoords xy) * g (yCoords xy) ∂μ2n) ≤
        ∫ xy : Fin n → ℝ × ℝ, Gaussian.borellJ (f (xCoords xy)) (g (yCoords xy)) ρ ∂μ2n :=
    integral_mono hmul_int hJ_int hpoint
  simpa [gaussianProductStability, Gaussian.gaussianNoiseStabilityJ', μ2n, xCoords, yCoords] using hle

/--
Two-function `L¹` continuity estimate for the Borell `J`-stability functional.

If the first pair is uniformly inside `(0,1)` and the second pair is merely
`[0,1]`-valued, then the change in `J`-stability is controlled by the two
one-marginal `L¹` distances.  This is the two-function estimate used to pass
from the smooth/interior Borell theorem to the measurable form of Mossel's Theorem 5.1.
-/
lemma gaussianNoiseStabilityJ'_L1_lipschitz_two_of_interior
    {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f₁ g₁ f₂ g₂ : (Fin n → ℝ) → ℝ)
    (hf₁_meas : Measurable f₁) (hg₁_meas : Measurable g₁)
    (hf₂_meas : Measurable f₂) (hg₂_meas : Measurable g₂)
    (hf₁_interior : ∀ x, 0 < f₁ x ∧ f₁ x < 1)
    (hg₁_interior : ∀ x, 0 < g₁ x ∧ g₁ x < 1)
    (hf₂_range : ∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ 1)
    (hg₂_range : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ 1) :
    |Gaussian.gaussianNoiseStabilityJ' n ρ f₁ g₁ - Gaussian.gaussianNoiseStabilityJ' n ρ f₂ g₂| ≤
      (∫ x, |f₁ x - f₂ x| ∂(gaussianPi n)) +
        ∫ x, |g₁ x - g₂ x| ∂(gaussianPi n) := by
  classical
  let μ2n : Measure (Fin n → ℝ × ℝ) := Gaussian.bivariateGaussianPi n ρ
  have : IsFiniteMeasure μ2n := by
    dsimp [μ2n, Gaussian.bivariateGaussianPi]
    infer_instance
  have h_fst_map : μ2n.map (Gaussian.projFstPi (n := n)) = gaussianPi n := by
    simpa [μ2n] using Gaussian.bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)
  have h_snd_map : μ2n.map (Gaussian.projSndPi (n := n)) = gaussianPi n := by
    simpa [μ2n] using Gaussian.bivariateGaussianPi_map_projSnd (n := n) (ρ := ρ) hρ
  have hf₁_range : ∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ 1 := fun x =>
    ⟨le_of_lt (hf₁_interior x).1, le_of_lt (hf₁_interior x).2⟩
  have hg₁_range : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ 1 := fun x =>
    ⟨le_of_lt (hg₁_interior x).1, le_of_lt (hg₁_interior x).2⟩
  have hJ₁_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ =>
        Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy)) (g₁ (Gaussian.projSndPi (n := n) xy)) ρ) :=
    (Gaussian.borellJ_measurable ρ hρ).comp
      (Measurable.prodMk
        (hf₁_meas.comp Gaussian.measurable_projFstPi)
        (hg₁_meas.comp Gaussian.measurable_projSndPi))
  have hJ₂_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ =>
        Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy)) (g₂ (Gaussian.projSndPi (n := n) xy)) ρ) :=
    (Gaussian.borellJ_measurable ρ hρ).comp
      (Measurable.prodMk
        (hf₂_meas.comp Gaussian.measurable_projFstPi)
        (hg₂_meas.comp Gaussian.measurable_projSndPi))
  have hJ₁_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy)) (g₁ (Gaussian.projSndPi (n := n) xy)) ρ)
        μ2n := by
    refine Integrable.of_bound hJ₁_meas.aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hJ := Gaussian.borellJ_range (f₁ (Gaussian.projFstPi (n := n) xy))
      (g₁ (Gaussian.projSndPi (n := n) xy)) ρ
      (hf₁_range (Gaussian.projFstPi (n := n) xy))
      (hg₁_range (Gaussian.projSndPi (n := n) xy)) hρ
    have hle : Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy))
        (g₁ (Gaussian.projSndPi (n := n) xy)) ρ ≤ (1 : ℝ) :=
      le_trans hJ.2 (le_trans (min_le_left _ _) (hf₁_range (Gaussian.projFstPi (n := n) xy)).2)
    simpa [Real.norm_eq_abs, abs_of_nonneg hJ.1] using hle
  have hJ₂_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy)) (g₂ (Gaussian.projSndPi (n := n) xy)) ρ)
        μ2n := by
    refine Integrable.of_bound hJ₂_meas.aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hJ := Gaussian.borellJ_range (f₂ (Gaussian.projFstPi (n := n) xy))
      (g₂ (Gaussian.projSndPi (n := n) xy)) ρ
      (hf₂_range (Gaussian.projFstPi (n := n) xy))
      (hg₂_range (Gaussian.projSndPi (n := n) xy)) hρ
    have hle : Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy))
        (g₂ (Gaussian.projSndPi (n := n) xy)) ρ ≤ (1 : ℝ) :=
      le_trans hJ.2 (le_trans (min_le_left _ _) (hf₂_range (Gaussian.projFstPi (n := n) xy)).2)
    simpa [Real.norm_eq_abs, abs_of_nonneg hJ.1] using hle
  have hf_diff_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          |f₁ (Gaussian.projFstPi (n := n) xy) - f₂ (Gaussian.projFstPi (n := n) xy)|) μ2n := by
    refine Integrable.of_bound
      (by simpa only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] using
        ((hf₁_meas.comp Gaussian.measurable_projFstPi).sub
          (hf₂_meas.comp Gaussian.measurable_projFstPi)).norm.aestronglyMeasurable) 2 ?_
    filter_upwards with xy
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h₁ : |f₁ (Gaussian.projFstPi (n := n) xy)| ≤ 1 := by
      rw [abs_of_nonneg (hf₁_range (Gaussian.projFstPi (n := n) xy)).1]
      exact (hf₁_range (Gaussian.projFstPi (n := n) xy)).2
    have h₂ : |f₂ (Gaussian.projFstPi (n := n) xy)| ≤ 1 := by
      rw [abs_of_nonneg (hf₂_range (Gaussian.projFstPi (n := n) xy)).1]
      exact (hf₂_range (Gaussian.projFstPi (n := n) xy)).2
    calc
      |f₁ (Gaussian.projFstPi (n := n) xy) - f₂ (Gaussian.projFstPi (n := n) xy)|
          ≤ |f₁ (Gaussian.projFstPi (n := n) xy)| +
              |f₂ (Gaussian.projFstPi (n := n) xy)| := by
              simpa [abs_neg] using
                abs_sub_le (f₁ (Gaussian.projFstPi (n := n) xy)) 0
                  (f₂ (Gaussian.projFstPi (n := n) xy))
      _ ≤ 2 := by linarith
  have hg_diff_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          |g₁ (Gaussian.projSndPi (n := n) xy) - g₂ (Gaussian.projSndPi (n := n) xy)|) μ2n := by
    refine Integrable.of_bound
      (by simpa only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] using
        ((hg₁_meas.comp Gaussian.measurable_projSndPi).sub
          (hg₂_meas.comp Gaussian.measurable_projSndPi)).norm.aestronglyMeasurable) 2 ?_
    filter_upwards with xy
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h₁ : |g₁ (Gaussian.projSndPi (n := n) xy)| ≤ 1 := by
      rw [abs_of_nonneg (hg₁_range (Gaussian.projSndPi (n := n) xy)).1]
      exact (hg₁_range (Gaussian.projSndPi (n := n) xy)).2
    have h₂ : |g₂ (Gaussian.projSndPi (n := n) xy)| ≤ 1 := by
      rw [abs_of_nonneg (hg₂_range (Gaussian.projSndPi (n := n) xy)).1]
      exact (hg₂_range (Gaussian.projSndPi (n := n) xy)).2
    calc
      |g₁ (Gaussian.projSndPi (n := n) xy) - g₂ (Gaussian.projSndPi (n := n) xy)|
          ≤ |g₁ (Gaussian.projSndPi (n := n) xy)| +
              |g₂ (Gaussian.projSndPi (n := n) xy)| := by
              simpa [abs_neg] using
                abs_sub_le (g₁ (Gaussian.projSndPi (n := n) xy)) 0
                  (g₂ (Gaussian.projSndPi (n := n) xy))
      _ ≤ 2 := by linarith
  have hpoint :
      ∀ xy : Fin n → ℝ × ℝ,
        |Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy)) (g₁ (Gaussian.projSndPi (n := n) xy)) ρ -
            Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy)) (g₂ (Gaussian.projSndPi (n := n) xy)) ρ|
          ≤
        |f₁ (Gaussian.projFstPi (n := n) xy) - f₂ (Gaussian.projFstPi (n := n) xy)| +
          |g₁ (Gaussian.projSndPi (n := n) xy) - g₂ (Gaussian.projSndPi (n := n) xy)| := by
    intro xy
    exact Gaussian.Regularization.borellJ_lipschitz_general hρ
      (hf₁_interior (Gaussian.projFstPi (n := n) xy))
      (hg₁_interior (Gaussian.projSndPi (n := n) xy))
      (hf₂_range (Gaussian.projFstPi (n := n) xy))
      (hg₂_range (Gaussian.projSndPi (n := n) xy))
  have h_eq₁ :
      Gaussian.gaussianNoiseStabilityJ' n ρ f₁ g₁ =
        ∫ xy : Fin n → ℝ × ℝ,
          Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy))
            (g₁ (Gaussian.projSndPi (n := n) xy)) ρ ∂μ2n := by
    rfl
  have h_eq₂ :
      Gaussian.gaussianNoiseStabilityJ' n ρ f₂ g₂ =
        ∫ xy : Fin n → ℝ × ℝ,
          Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy))
            (g₂ (Gaussian.projSndPi (n := n) xy)) ρ ∂μ2n := by
    rfl
  calc
    |Gaussian.gaussianNoiseStabilityJ' n ρ f₁ g₁ - Gaussian.gaussianNoiseStabilityJ' n ρ f₂ g₂|
        =
      |(∫ xy : Fin n → ℝ × ℝ,
          Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy))
            (g₁ (Gaussian.projSndPi (n := n) xy)) ρ ∂μ2n) -
        ∫ xy : Fin n → ℝ × ℝ,
          Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy))
            (g₂ (Gaussian.projSndPi (n := n) xy)) ρ ∂μ2n| := by
          rw [h_eq₁, h_eq₂]
    _ =
      |∫ xy : Fin n → ℝ × ℝ,
        (Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy))
            (g₁ (Gaussian.projSndPi (n := n) xy)) ρ -
          Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy))
            (g₂ (Gaussian.projSndPi (n := n) xy)) ρ) ∂μ2n| := by
          rw [← integral_sub hJ₁_int hJ₂_int]
    _ ≤
      ∫ xy : Fin n → ℝ × ℝ,
        |Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy))
            (g₁ (Gaussian.projSndPi (n := n) xy)) ρ -
          Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy))
            (g₂ (Gaussian.projSndPi (n := n) xy)) ρ| ∂μ2n := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (μ := μ2n)
              (fun xy : Fin n → ℝ × ℝ =>
                Gaussian.borellJ (f₁ (Gaussian.projFstPi (n := n) xy))
                  (g₁ (Gaussian.projSndPi (n := n) xy)) ρ -
                Gaussian.borellJ (f₂ (Gaussian.projFstPi (n := n) xy))
                  (g₂ (Gaussian.projSndPi (n := n) xy)) ρ)
    _ ≤
      ∫ xy : Fin n → ℝ × ℝ,
        (|f₁ (Gaussian.projFstPi (n := n) xy) - f₂ (Gaussian.projFstPi (n := n) xy)| +
          |g₁ (Gaussian.projSndPi (n := n) xy) - g₂ (Gaussian.projSndPi (n := n) xy)|) ∂μ2n := by
          exact integral_mono_ae (hJ₁_int.sub hJ₂_int).abs
            (hf_diff_int.add hg_diff_int) (ae_of_all _ hpoint)
    _ =
      (∫ xy : Fin n → ℝ × ℝ,
        |f₁ (Gaussian.projFstPi (n := n) xy) - f₂ (Gaussian.projFstPi (n := n) xy)| ∂μ2n) +
        ∫ xy : Fin n → ℝ × ℝ,
          |g₁ (Gaussian.projSndPi (n := n) xy) - g₂ (Gaussian.projSndPi (n := n) xy)| ∂μ2n := by
          rw [integral_add hf_diff_int hg_diff_int]
    _ =
      (∫ x, |f₁ x - f₂ x| ∂(gaussianPi n)) +
        ∫ x, |g₁ x - g₂ x| ∂(gaussianPi n) := by
          congr 1
          · rw [← h_fst_map]
            exact (integral_map _root_.Gaussian.measurable_projFstPi.aemeasurable
              (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using
                (hf₁_meas.sub hf₂_meas).norm.aestronglyMeasurable)).symm
          · rw [← h_snd_map]
            exact (integral_map _root_.Gaussian.measurable_projSndPi.aemeasurable
              (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using
                (hg₁_meas.sub hg₂_meas).norm.aestronglyMeasurable)).symm

/--
Smooth uniformly-interior two-function Borell inequality in Mossel's notation.

This is the semigroup form of the Borell theorem behind Mossel's Theorem 5.1, restricted to
smooth test functions with values uniformly inside `(0,1)`.
-/
theorem gaussianNoiseStabilityJ'_le_borellJ_of_truncated₂
    {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1 / 2)
    (hf_range : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1 / 2)
    (hg_range : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖Gaussian.gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖Gaussian.gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖Gaussian.gradient' (Gaussian.gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖Gaussian.gradient' (Gaussian.gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖Gaussian.gradient' (Gaussian.gradient' (Gaussian.gradient' f · i) · j) y k‖ ≤
          C * (1 + ‖y‖^m))
    (hg_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖Gaussian.gradient' (Gaussian.gradient' (Gaussian.gradient' g · i) · j) y k‖ ≤
          C * (1 + ‖y‖^m))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Gaussian.gaussianNoiseStabilityJ' n ρ f g ≤
      Gaussian.borellJ (gaussianMean n f) (gaussianMean n g) ρ := by
  have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨le_trans (le_of_lt hεf) (hf_range x).1,
      le_trans (hf_range x).2 (by linarith)⟩
  have hg_range01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨le_trans (le_of_lt hεg) (hg_range x).1,
      le_trans (hg_range x).2 (by linarith)⟩
  have hdiff : DifferentiableOn ℝ (fun t => Gaussian.R_t t f g ρ) (Set.Ioi 0) :=
    Gaussian.R_t_differentiableOn_Ioi f g ρ hρ hf_range01 hg_range01
      εf hεf hf_range εg hεg hg_range
      hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth
  have hcont : ContinuousOn (fun t => Gaussian.R_t t f g ρ) (Set.Ici 0) :=
    Gaussian.R_t_continuousOn_Ici f g ρ hρ hf_range01 hg_range01
      εf hεf hf_range εg hεg hg_range
      hf_meas hg_meas hf_cont hg_cont hf_smooth hg_smooth
      hf_grad_growth hg_grad_growth
  have hμf : 0 < gaussianMean n f ∧ gaussianMean n f < 1 := by
    have hlower : εf ≤ gaussianMean n f := by
      let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      have hf_int : Integrable f γn := by
        refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have hx := hf_range01 x
        simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
      have hconst : Integrable (fun _ : Fin n → ℝ => (εf : ℝ)) γn := integrable_const εf
      have hmono : (∫ x : Fin n → ℝ, (εf : ℝ) ∂γn) ≤ ∫ x, f x ∂γn :=
        integral_mono hconst hf_int fun x => (hf_range x).1
      simpa [gaussianMean, γn, integral_const, MeasureTheory.probReal_univ] using hmono
    have hupper : gaussianMean n f ≤ 1 - εf := by
      let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      have hf_int : Integrable f γn := by
        refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have hx := hf_range01 x
        simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
      have hconst : Integrable (fun _ : Fin n → ℝ => (1 - εf : ℝ)) γn :=
        integrable_const (1 - εf)
      have hmono : (∫ x, f x ∂γn) ≤ ∫ _x : Fin n → ℝ, (1 - εf : ℝ) ∂γn :=
        integral_mono hf_int hconst fun x => (hf_range x).2
      simpa [gaussianMean, γn, integral_const, MeasureTheory.probReal_univ] using hmono
    exact ⟨lt_of_lt_of_le hεf hlower, lt_of_le_of_lt hupper (by linarith)⟩
  have hμg : 0 < gaussianMean n g ∧ gaussianMean n g < 1 := by
    have hlower : εg ≤ gaussianMean n g := by
      let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      have hg_int : Integrable g γn := by
        refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have hx := hg_range01 x
        simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
      have hconst : Integrable (fun _ : Fin n → ℝ => (εg : ℝ)) γn := integrable_const εg
      have hmono : (∫ x : Fin n → ℝ, (εg : ℝ) ∂γn) ≤ ∫ x, g x ∂γn :=
        integral_mono hconst hg_int fun x => (hg_range x).1
      simpa [gaussianMean, γn, integral_const, MeasureTheory.probReal_univ] using hmono
    have hupper : gaussianMean n g ≤ 1 - εg := by
      let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      have hg_int : Integrable g γn := by
        refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have hx := hg_range01 x
        simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
      have hconst : Integrable (fun _ : Fin n → ℝ => (1 - εg : ℝ)) γn :=
        integrable_const (1 - εg)
      have hmono : (∫ x, g x ∂γn) ≤ ∫ _x : Fin n → ℝ, (1 - εg : ℝ) ∂γn :=
        integral_mono hg_int hconst fun x => (hg_range x).2
      simpa [gaussianMean, γn, integral_const, MeasureTheory.probReal_univ] using hmono
    exact ⟨lt_of_lt_of_le hεg hlower, lt_of_le_of_lt hupper (by linarith)⟩
  have hJ_meas : Measurable (fun p : ℝ × ℝ => Gaussian.borellJ p.1 p.2 ρ) :=
    Gaussian.borellJ_measurable ρ hρ
  exact Gaussian.gaussian_functional_borell n f g hf_range01 hg_range01
    εf hεf hεf_half hf_range εg hεg hεg_half hg_range
    hf_meas hg_meas hf_smooth hg_smooth
    hf_grad_growth hg_grad_growth hf_hess_growth hg_hess_growth
    hf_third_growth hg_third_growth ρ hρ hcont hdiff hf_cont hg_cont hμf hμg hJ_meas

/--
Measurable two-function Borell `J` inequality.

This is the main analytic step towards Mossel's Theorem 5.1: the smooth/interior Borell theorem
above is extended to measurable `[0,1]`-valued functions by regularizing both inputs and passing
to the limit using the two-function `L¹` continuity estimate.
-/
theorem gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01₂
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (ρ μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    Gaussian.gaussianNoiseStabilityJ' n ρ f g ≤ Gaussian.borellJ μ ν ρ := by
  by_contra hle
  set gap := Gaussian.gaussianNoiseStabilityJ' n ρ f g - Gaussian.borellJ μ ν ρ with hgap_def
  have hgap : 0 < gap := by
    dsimp [gap]
    linarith
  set ε := min (gap / 128) (1 / 4 : ℝ) with hε_def
  set η := gap / 16 with hη_def
  have hε_pos : 0 < ε := by
    rw [hε_def]
    exact lt_min (by positivity) (by norm_num)
  have hε_lt_half : ε < (1 / 2 : ℝ) := by
    rw [hε_def]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_half : ε ≤ (1 / 2 : ℝ) := le_of_lt hε_lt_half
  have hη_pos : 0 < η := by
    rw [hη_def]
    positivity
  have hε_le_gap : ε ≤ gap / 128 := by
    rw [hε_def]
    exact min_le_left _ _
  have hεη : ε < η / 2 := by
    rw [hη_def]
    nlinarith [hgap, hε_le_gap]
  have hμ_range : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [← hf_mean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) f hf_meas hf_range
  have hν_range : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [← hg_mean] using
      Gaussian.bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) g hg_meas hg_range
  obtain ⟨tf, htf_pos, hf_reg_range, hf_reg_mean, hf_reg_smooth, hf_reg_grad,
      hf_reg_hess, hf_reg_third, hf_L1, _hf_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := f) hf_meas hf_range μ hf_mean ρ hρ ε
      ⟨hε_pos, hε_lt_half⟩ η hη_pos hεη
  obtain ⟨tg, htg_pos, hg_reg_range, hg_reg_mean, hg_reg_smooth, hg_reg_grad,
      hg_reg_hess, hg_reg_third, hg_L1, _hg_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := g) hg_meas hg_range ν hg_mean ρ hρ ε
      ⟨hε_pos, hε_lt_half⟩ η hη_pos hεη
  set fReg := Gaussian.Regularization.regularize (n := n) ε tf f with hfReg_def
  set gReg := Gaussian.Regularization.regularize (n := n) ε tg g with hgReg_def
  have hf_reg_cont : Continuous fReg := by
    simpa [hfReg_def] using hf_reg_smooth.continuous
  have hg_reg_cont : Continuous gReg := by
    simpa [hgReg_def] using hg_reg_smooth.continuous
  have hf_reg_meas : Measurable fReg := hf_reg_cont.measurable
  have hg_reg_meas : Measurable gReg := hg_reg_cont.measurable
  have hf_reg_interior : ∀ x, 0 < fReg x ∧ fReg x < 1 := by
    intro x
    have hx := hf_reg_range x
    exact ⟨by linarith [hx.1, hε_pos], by linarith [hx.2, hε_pos]⟩
  have hg_reg_interior : ∀ x, 0 < gReg x ∧ gReg x < 1 := by
    intro x
    have hx := hg_reg_range x
    exact ⟨by linarith [hx.1, hε_pos], by linarith [hx.2, hε_pos]⟩
  have hJ_reg_le :
      Gaussian.gaussianNoiseStabilityJ' n ρ fReg gReg ≤
        Gaussian.borellJ (gaussianMean n fReg) (gaussianMean n gReg) ρ := by
    exact gaussianNoiseStabilityJ'_le_borellJ_of_truncated₂ (n := n) fReg gReg
      ε hε_pos hε_half hf_reg_range ε hε_pos hε_half hg_reg_range
      hf_reg_meas hg_reg_meas
      (by simpa [hfReg_def] using hf_reg_smooth)
      (by simpa [hgReg_def] using hg_reg_smooth)
      hf_reg_cont hg_reg_cont
      (by simpa [hfReg_def] using hf_reg_grad)
      (by simpa [hgReg_def] using hg_reg_grad)
      (by simpa [hfReg_def] using hf_reg_hess)
      (by simpa [hgReg_def] using hg_reg_hess)
      (by simpa [hfReg_def] using hf_reg_third)
      (by simpa [hgReg_def] using hg_reg_third)
      ρ hρ
  have hf_L1_abs :
      ∫ x, |fReg x - f x| ∂(gaussianPi n) ≤ η := by
    have hconv :
        (∫ x, |fReg x - f x| ∂(gaussianPi n)) =
          ∫ x, ‖fReg x - f x‖ ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_eq_abs _).symm
    simpa [hfReg_def, Gaussian.gaussianPi, gaussianPi] using hconv.trans_le hf_L1
  have hg_L1_abs :
      ∫ x, |gReg x - g x| ∂(gaussianPi n) ≤ η := by
    have hconv :
        (∫ x, |gReg x - g x| ∂(gaussianPi n)) =
          ∫ x, ‖gReg x - g x‖ ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_eq_abs _).symm
    simpa [hgReg_def, Gaussian.gaussianPi, gaussianPi] using hconv.trans_le hg_L1
  have hJ_close :
      |Gaussian.gaussianNoiseStabilityJ' n ρ fReg gReg - Gaussian.gaussianNoiseStabilityJ' n ρ f g| ≤
        2 * η := by
    have hbase :=
      gaussianNoiseStabilityJ'_L1_lipschitz_two_of_interior (n := n) ρ hρ
        fReg gReg f g hf_reg_meas hg_reg_meas hf_meas hg_meas
        hf_reg_interior hg_reg_interior hf_range hg_range
    linarith
  have hJ_reg_ge :
      Gaussian.gaussianNoiseStabilityJ' n ρ fReg gReg ≥
        Gaussian.gaussianNoiseStabilityJ' n ρ f g - 2 * η := by
    linarith [neg_abs_le (Gaussian.gaussianNoiseStabilityJ' n ρ fReg gReg -
      Gaussian.gaussianNoiseStabilityJ' n ρ f g), hJ_close]
  have hf_mean_shift : |gaussianMean n fReg - μ| ≤ ε := by
    change |Gaussian.gaussianMean n fReg - μ| ≤ ε
    rw [hf_reg_mean]
    exact Gaussian.abs_affine01_sub_self_le (le_of_lt hε_pos) hμ_range.1 hμ_range.2
  have hg_mean_shift : |gaussianMean n gReg - ν| ≤ ε := by
    change |Gaussian.gaussianMean n gReg - ν| ≤ ε
    rw [hg_reg_mean]
    exact Gaussian.abs_affine01_sub_self_le (le_of_lt hε_pos) hν_range.1 hν_range.2
  have hf_reg_mean_interior : 0 < gaussianMean n fReg ∧ gaussianMean n fReg < 1 := by
    change 0 < Gaussian.gaussianMean n fReg ∧ Gaussian.gaussianMean n fReg < 1
    rw [hf_reg_mean]
    exact Gaussian.affine01_pos_lt_one hε_pos (le_of_lt hε_lt_half)
      hμ_range.1 hμ_range.2
  have hg_reg_mean_interior : 0 < gaussianMean n gReg ∧ gaussianMean n gReg < 1 := by
    change 0 < Gaussian.gaussianMean n gReg ∧ Gaussian.gaussianMean n gReg < 1
    rw [hg_reg_mean]
    exact Gaussian.affine01_pos_lt_one hε_pos (le_of_lt hε_lt_half)
      hν_range.1 hν_range.2
  have hJ_mean_shift :
      |Gaussian.borellJ (gaussianMean n fReg) (gaussianMean n gReg) ρ - Gaussian.borellJ μ ν ρ|
        ≤ 2 * ε := by
    have hbase :=
      Gaussian.Regularization.borellJ_lipschitz_general hρ
        hf_reg_mean_interior hg_reg_mean_interior hμ_range hν_range
    linarith
  have hJ_reg_le_orig : Gaussian.gaussianNoiseStabilityJ' n ρ fReg gReg ≤ Gaussian.borellJ μ ν ρ + 2 * ε := by
    have hmean_le :
        Gaussian.borellJ (gaussianMean n fReg) (gaussianMean n gReg) ρ ≤ Gaussian.borellJ μ ν ρ + 2 * ε := by
      linarith [(abs_le.mp hJ_mean_shift).2]
    exact le_trans hJ_reg_le hmean_le
  have hJ_reg_ge_orig : Gaussian.gaussianNoiseStabilityJ' n ρ fReg gReg ≥ Gaussian.borellJ μ ν ρ + gap - 2 * η := by
    dsimp [gap] at hgap_def ⊢
    linarith [hJ_reg_ge]
  rw [hη_def] at hJ_reg_ge_orig
  have hsmall : 2 * ε ≤ gap / 64 := by
    calc
      2 * ε ≤ 2 * (gap / 128) := mul_le_mul_of_nonneg_left hε_le_gap (by norm_num)
      _ = gap / 64 := by ring
  linarith [hJ_reg_le_orig, hJ_reg_ge_orig, hsmall, hgap]

/-- Mean of the complementary `[0,1]`-valued function. -/
lemma gaussianMean_one_sub_of_measurable_range01
    {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianMean n (fun x => 1 - g x) = 1 - gaussianMean n g := by
  let γn : Measure (Fin n → ℝ) := gaussianPi n
  have hg_int : Integrable g γn :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := g) hg_meas hg_range
  have hconst : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) γn := integrable_const 1
  calc
    gaussianMean n (fun x => 1 - g x)
        = ∫ x : Fin n → ℝ, (1 : ℝ) - g x ∂γn := by
            simp [gaussianMean, γn, gaussianPi]
    _ = (∫ _x : Fin n → ℝ, (1 : ℝ) ∂γn) - ∫ x, g x ∂γn := by
            rw [integral_sub hconst hg_int]
    _ = 1 - gaussianMean n g := by
            simp [gaussianMean, γn, gaussianPi, integral_const,
              MeasureTheory.probReal_univ]

/-- Complementing the right function turns product stability into `E[f] - E[fg]`. -/
lemma gaussianProductStability_one_sub_right
    {n : ℕ} (ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    gaussianProductStability n ρ f (fun x => 1 - g x) =
      gaussianMean n f - gaussianProductStability n ρ f g := by
  classical
  let μ2n : Measure (Fin n → ℝ × ℝ) := Gaussian.bivariateGaussianPi n ρ
  have : IsFiniteMeasure μ2n := by
    dsimp [μ2n, Gaussian.bivariateGaussianPi]
    infer_instance
  have hf_int : Integrable f (gaussianPi n) :=
    Gaussian.integrable_of_measurable_range01 (n := n) (f := f) hf_meas hf_range
  have hfst_int :
      Integrable (fun xy => f (Gaussian.projFstPi (n := n) xy)) μ2n := by
    simpa [μ2n] using Gaussian.integrable_comp_projFstPi (n := n) (ρ := ρ) (f := f) hf_int
  have hfg_meas :
      Measurable (fun xy : Fin n → ℝ × ℝ =>
        f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy)) :=
    (hf_meas.comp Gaussian.measurable_projFstPi).mul
      (hg_meas.comp Gaussian.measurable_projSndPi)
  have hfg_int :
      Integrable (fun xy : Fin n → ℝ × ℝ =>
        f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy)) μ2n := by
    refine Integrable.of_bound hfg_meas.aestronglyMeasurable 1 ?_
    filter_upwards with xy
    have hfxy := hf_range (Gaussian.projFstPi (n := n) xy)
    have hgxy := hg_range (Gaussian.projSndPi (n := n) xy)
    have hprod : f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy) ≤
        (1 : ℝ) := by
      simpa using mul_le_mul hfxy.2 hgxy.2 hgxy.1 (by norm_num : (0 : ℝ) ≤ 1)
    have habs :
        |f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy)| ≤
          (1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hfxy.1, abs_of_nonneg hgxy.1]
      exact hprod
    simpa [Real.norm_eq_abs] using habs
  have hpoint :
      (fun xy : Fin n → ℝ × ℝ =>
        f (Gaussian.projFstPi (n := n) xy) * (1 - g (Gaussian.projSndPi (n := n) xy))) =
      fun xy : Fin n → ℝ × ℝ =>
        f (Gaussian.projFstPi (n := n) xy) -
          f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy) := by
    funext xy
    ring
  have hprod_eq :
      (∫ xy : Fin n → ℝ × ℝ,
        f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy) ∂μ2n) =
        gaussianProductStability n ρ f g := by
    rfl
  calc
    gaussianProductStability n ρ f (fun x => 1 - g x)
        =
      ∫ xy : Fin n → ℝ × ℝ,
        f (Gaussian.projFstPi (n := n) xy) *
          (1 - g (Gaussian.projSndPi (n := n) xy)) ∂μ2n := by
          rfl
    _ =
      ∫ xy : Fin n → ℝ × ℝ,
        f (Gaussian.projFstPi (n := n) xy) -
          f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy) ∂μ2n := by
          rw [hpoint]
    _ =
      (∫ xy : Fin n → ℝ × ℝ, f (Gaussian.projFstPi (n := n) xy) ∂μ2n) -
        ∫ xy : Fin n → ℝ × ℝ,
          f (Gaussian.projFstPi (n := n) xy) * g (Gaussian.projSndPi (n := n) xy) ∂μ2n := by
          rw [integral_sub hfst_int hfg_int]
    _ = gaussianMean n f - gaussianProductStability n ρ f g := by
          rw [Gaussian.integral_comp_projFstPi (n := n) (ρ := ρ) (f := f) hf_int]
          rw [hprod_eq]

/--
Upper half of Mossel's Theorem 5.1, for strict `0 < ρ < 1`: measurable `[0,1]`-valued functions
with Gaussian means `μ`, `ν` have product stability at most `stabThrMax₂ ρ μ ν`, the value
`Pr[X ≤ Φ⁻¹(μ), Y ≤ Φ⁻¹(ν)]` of parallel halfspaces.
-/
theorem mossel_cor_bor_upper
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (ρ μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    gaussianProductStability n ρ f g ≤ stabThrMax₂ ρ μ ν := by
  exact le_trans
    (gaussianProductStability_le_gaussianNoiseStabilityJ' n ρ f g hρ
      hf_range hg_range hf_meas hg_meas)
    (by
      simpa [stabThrMax₂] using
        gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01₂
          n f g ρ μ ν hf_meas hg_meas hf_range hg_range hρ hf_mean hg_mean)

/--
Lower half of Mossel's Theorem 5.1, for strict `0 < ρ < 1`:
`stabThrMin₂ ρ μ ν ≤ E[f(X) g(Y)]`, obtained by applying the upper bound to `1 - g`.
-/
theorem mossel_cor_bor_lower
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (ρ μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤ gaussianProductStability n ρ f g := by
  let gbar : (Fin n → ℝ) → ℝ := fun x => 1 - g x
  have hgbar_meas : Measurable gbar := measurable_const.sub hg_meas
  have hgbar_range : ∀ x, 0 ≤ gbar x ∧ gbar x ≤ 1 := by
    intro x
    have hx := hg_range x
    dsimp [gbar]
    constructor <;> linarith
  have hgbar_mean : gaussianMean n gbar = 1 - ν := by
    simpa [gbar, hg_mean] using
      gaussianMean_one_sub_of_measurable_range01 (n := n) g hg_meas hg_range
  have hupper :=
    mossel_cor_bor_upper n f gbar ρ μ (1 - ν)
      hf_meas hgbar_meas hf_range hgbar_range hρ hf_mean hgbar_mean
  have hcomp :=
    gaussianProductStability_one_sub_right (n := n) ρ f g
      hf_meas hg_meas hf_range hg_range
  have hupper' :
      μ - gaussianProductStability n ρ f g ≤ Gaussian.borellJ μ (1 - ν) ρ := by
    simpa [gbar, stabThrMax₂, hcomp, hf_mean] using hupper
  show μ - Gaussian.borellJ μ (1 - ν) ρ ≤ gaussianProductStability n ρ f g
  linarith

/--
Mossel's Theorem 5.1 (Borell's theorem) in product-stability form, for strict `0 < ρ < 1`: for
measurable `f g : ℝⁿ → [0,1]` with Gaussian means `μ` and `ν`,
`stabThrMin₂ ρ μ ν ≤ E[f(X) g(Y)] ≤ stabThrMax₂ ρ μ ν`, where `(X_i, Y_i)` are independent
`ρ`-correlated standard Gaussian pairs. The closed range `0 ≤ ρ ≤ 1` is
`mossel_cor_bor_closed`.
-/
theorem mossel_cor_bor
    (n : ℕ) (f g : (Fin n → ℝ) → ℝ) (ρ μ ν : ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_mean : gaussianMean n f = μ)
    (hg_mean : gaussianMean n g = ν) :
    stabThrMin₂ ρ μ ν ≤ gaussianProductStability n ρ f g ∧
      gaussianProductStability n ρ f g ≤ stabThrMax₂ ρ μ ν :=
  ⟨mossel_cor_bor_lower n f g ρ μ ν hf_meas hg_meas hf_range hg_range hρ hf_mean hg_mean,
    mossel_cor_bor_upper n f g ρ μ ν hf_meas hg_meas hf_range hg_range hρ hf_mean hg_mean⟩

/--
Upper half of Mossel's Theorem 5.1 for `C³` test functions with values uniformly inside `(0,1)`
whose first three derivatives grow at most polynomially.
-/
theorem mossel_cor_bor_upper_truncated
    {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1 / 2)
    (hf_range : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1 / 2)
    (hg_range : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖Gaussian.gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖Gaussian.gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖Gaussian.gradient' (Gaussian.gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖Gaussian.gradient' (Gaussian.gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖Gaussian.gradient' (Gaussian.gradient' (Gaussian.gradient' f · i) · j) y k‖ ≤
          C * (1 + ‖y‖^m))
    (hg_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖Gaussian.gradient' (Gaussian.gradient' (Gaussian.gradient' g · i) · j) y k‖ ≤
          C * (1 + ‖y‖^m))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    gaussianProductStability n ρ f g ≤
      stabThrMax₂ ρ (gaussianMean n f) (gaussianMean n g) := by
  have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨le_trans (le_of_lt hεf) (hf_range x).1,
      le_trans (hf_range x).2 (by linarith)⟩
  have hg_range01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨le_trans (le_of_lt hεg) (hg_range x).1,
      le_trans (hg_range x).2 (by linarith)⟩
  exact le_trans
    (gaussianProductStability_le_gaussianNoiseStabilityJ' n ρ f g hρ
      hf_range01 hg_range01 hf_meas hg_meas)
    (by
      simpa [stabThrMax₂] using
        gaussianNoiseStabilityJ'_le_borellJ_of_truncated₂ (n := n) f g
          εf hεf hεf_half hf_range εg hεg hεg_half hg_range
          hf_meas hg_meas hf_smooth hg_smooth hf_cont hg_cont
          hf_grad_growth hg_grad_growth hf_hess_growth hg_hess_growth
          hf_third_growth hg_third_growth ρ hρ)

end

end Invariance.Mossel
