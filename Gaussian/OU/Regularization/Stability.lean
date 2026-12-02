import Gaussian.OU.KernelDensity.Basic
import Gaussian.OU.KernelDensity.FirstDeriv
import Gaussian.OU.KernelDensity.SecondDerivContinuity
import Gaussian.OU.KernelDensity.SecondDerivNorms
import Gaussian.OU.KernelDensity.SecondDeriv
import Gaussian.OU.KernelDensity.ThirdCurriedNorm
import Gaussian.OU.KernelDensity.ThirdDeriv
import Gaussian.OU.KernelDensity.PolynomialBounds
import Gaussian.OU.KernelDensity.ThirdDerivBounds
import Gaussian.OU.KernelDensity.Domination
import Gaussian.OU.Smoothness.Basic
import Gaussian.OU.Smoothness.Higher
import Gaussian.OU.Smoothness.GradGrowth
import Gaussian.OU.Smoothness.HessGrowth
import Gaussian.OU.Smoothness.ThirdGrowth
import Gaussian.OU.Regularization.Growth
import Gaussian.OU.Regularization.ApproxL1
import Gaussian.OU.Regularization.BorellJ
import Gaussian.Borell.J.Measurability
import Gaussian.Bivariate.Product

/-!
# Continuity of the noise stability functional under regularization

The noise stability functional `E_ρ[J(f(X), g(Y))]` (`gaussianNoiseStabilityJ'`) takes the same
diagonal value on two `[0, 1]`-valued functions at `L¹` distance zero, satisfies the `L¹`
Lipschitz bound `|E_ρ J(f, f) - E_ρ J(g, g)| ≤ 2 ‖f - g‖₁` when `f` takes values in `(0, 1)`, and
for every `η > 0` some regularization `regularize ε t f` changes its diagonal value by at most `η`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- Two `[0, 1]`-valued measurable functions at `L¹(γⁿ)` distance zero have the same diagonal
noise stability `E_ρ J(f, f) = E_ρ J(g, g)`. -/
lemma noiseStabilityJ'_continuous_in_L1
    {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hL1 : ∫ x, ‖f x - g x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = 0) :
    gaussianNoiseStabilityJ' n ρ f f = gaussianNoiseStabilityJ' n ρ g g := by
  -- Step 1: ∫ ‖f - g‖ = 0 implies f = g a.e.
  set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1) with hγn_def
  have hnorm_nonneg : 0 ≤ᵐ[γn] (fun x => ‖f x - g x‖) := ae_of_all _ (fun _ => norm_nonneg _)
  have hnorm_int : Integrable (fun x => ‖f x - g x‖) γn := by
    apply Integrable.of_bound (hf_meas.sub hg_meas).norm.aestronglyMeasurable 2
    refine ae_of_all _ (fun x => ?_)
    rw [norm_norm, Real.norm_eq_abs, abs_le]
    have hfr := hf_range x
    have hgr := hg_range x
    constructor <;> simp only [Pi.sub_apply] <;> linarith
  have hfg_ae : (fun x => ‖f x - g x‖) =ᵐ[γn] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg_ae hnorm_nonneg hnorm_int).mp hL1
  -- Step 2: ‖f - g‖ = 0 a.e. implies f = g a.e.
  have hfg_eq_ae : f =ᵐ[γn] g := by
    filter_upwards [hfg_ae] with x hx
    rwa [norm_eq_zero, sub_eq_zero] at hx
  -- Step 3: f = g a.e. implies the noise stability integrals are equal, since both marginals of
  -- the correlated Gaussian are standard Gaussian
  unfold gaussianNoiseStabilityJ'
  set μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ) with hμn_def
  set projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := projFstPi (n := n) with hprojFst_def
  set projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := projSndPi (n := n) with hprojSnd_def
  have h_projFst_meas : Measurable projFst := by
    simpa [projFst] using measurable_projFstPi (n := n)
  have h_projSnd_meas : Measurable projSnd := by
    simpa [projSnd] using measurable_projSndPi (n := n)
  have h_fst_map : μn.map projFst = γn := by
    simpa [μn, γn, projFst, bivariateGaussianPi, gaussianPi] using
      bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)
  have h_snd_map : μn.map projSnd = γn := by
    simpa [μn, γn, projSnd, bivariateGaussianPi, gaussianPi] using
      bivariateGaussianPi_map_projSnd (n := n) (ρ := ρ) hρ
  have hfg_ae_fst : f ∘ projFst =ᵐ[μn] g ∘ projFst := by
    rw [← h_fst_map] at hfg_eq_ae
    exact ae_eq_comp h_projFst_meas.aemeasurable hfg_eq_ae
  have hfg_ae_snd : f ∘ projSnd =ᵐ[μn] g ∘ projSnd := by
    rw [← h_snd_map] at hfg_eq_ae
    exact ae_eq_comp h_projSnd_meas.aemeasurable hfg_eq_ae
  -- The integrands agree a.e.
  apply integral_congr_ae
  filter_upwards [hfg_ae_fst, hfg_ae_snd] with xy h1 h2
  simp only [Function.comp_apply] at h1 h2
  change f (fun i => (xy i).1) = g (fun i => (xy i).1) at h1
  change f (fun i => (xy i).2) = g (fun i => (xy i).2) at h2
  rw [h1, h2]

/-- `L¹` Lipschitz bound for the diagonal noise stability functional: if `f` takes values in
`(0, 1)` and `g` in `[0, 1]`, then `|E_ρ J(f, f) - E_ρ J(g, g)| ≤ 2 ∫ |f - g| dγⁿ`.

The proof bounds the integrand pointwise by `|f(X) - g(X)| + |f(Y) - g(Y)|`
(`borellJ_lipschitz_general`) and uses that `X` and `Y` are both standard Gaussian. -/
lemma noiseStabilityJ'_L1_lipschitz_of_interior
    {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)  -- f takes values strictly in (0,1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |gaussianNoiseStabilityJ' n ρ f f - gaussianNoiseStabilityJ' n ρ g g| ≤
      2 * ∫ x, |f x - g x| ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  set μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ) with hμn_def
  set γn := MeasureTheory.Measure.pi (fun _ : Fin n => gaussianReal 0 1) with hγn_def
  set projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := projFstPi (n := n) with hprojFst_def
  set projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := projSndPi (n := n) with hprojSnd_def

  have h_projFst_meas : Measurable projFst := by
    simpa [projFst] using measurable_projFstPi (n := n)
  have h_projSnd_meas : Measurable projSnd := by
    simpa [projSnd] using measurable_projSndPi (n := n)

  have h_fst_map : μn.map projFst = γn := by
    simpa [μn, γn, projFst, bivariateGaussianPi, gaussianPi] using
      bivariateGaussianPi_map_projFst (n := n) (ρ := ρ)
  have h_snd_map : μn.map projSnd = γn := by
    simpa [μn, γn, projSnd, bivariateGaussianPi, gaussianPi] using
      bivariateGaussianPi_map_projSnd (n := n) (ρ := ρ) hρ

  -- Pointwise Lipschitz bound for `borellJ` in both arguments
  have h_pointwise : ∀ xy, |borellJ (f (projFst xy)) (f (projSnd xy)) ρ - borellJ (g (projFst xy)) (g (projSnd xy)) ρ|
      ≤ |f (projFst xy) - g (projFst xy)| + |f (projSnd xy) - g (projSnd xy)| := by
    intro xy
    apply borellJ_lipschitz_general hρ (hf_interior (projFst xy)) (hf_interior (projSnd xy))
      ⟨(hg_range (projFst xy)).1, (hg_range (projFst xy)).2⟩
      ⟨(hg_range (projSnd xy)).1, (hg_range (projSnd xy)).2⟩

  -- Integrability of the `borellJ` integrands, which take values in `[0, 1]`
  have hJ_int_f : Integrable (fun xy => borellJ (f (projFst xy)) (f (projSnd xy)) ρ) μn := by
    apply Integrable.of_bound (C := 1)
    · exact ((borellJ_measurable ρ hρ).comp (Measurable.prodMk (hf_meas.comp h_projFst_meas)
        (hf_meas.comp h_projSnd_meas))).aestronglyMeasurable
    · filter_upwards with xy
      rw [Real.norm_eq_abs]
      have hbdd := borellJ_range (f (projFst xy)) (f (projSnd xy)) ρ
        ⟨le_of_lt (hf_interior (projFst xy)).1, le_of_lt (hf_interior (projFst xy)).2⟩
        ⟨le_of_lt (hf_interior (projSnd xy)).1, le_of_lt (hf_interior (projSnd xy)).2⟩ hρ
      rw [abs_of_nonneg hbdd.1]
      calc borellJ (f (projFst xy)) (f (projSnd xy)) ρ
          ≤ min (f (projFst xy)) (f (projSnd xy)) := hbdd.2
        _ ≤ f (projFst xy) := min_le_left _ _
        _ ≤ 1 := le_of_lt (hf_interior (projFst xy)).2
  have hJ_int_g : Integrable (fun xy => borellJ (g (projFst xy)) (g (projSnd xy)) ρ) μn := by
    apply Integrable.of_bound (C := 1)
    · exact ((borellJ_measurable ρ hρ).comp (Measurable.prodMk (hg_meas.comp h_projFst_meas)
        (hg_meas.comp h_projSnd_meas))).aestronglyMeasurable
    · filter_upwards with xy
      rw [Real.norm_eq_abs]
      have hbdd := borellJ_range (g (projFst xy)) (g (projSnd xy)) ρ
        (hg_range (projFst xy)) (hg_range (projSnd xy)) hρ
      rw [abs_of_nonneg hbdd.1]
      calc borellJ (g (projFst xy)) (g (projSnd xy)) ρ
          ≤ min (g (projFst xy)) (g (projSnd xy)) := hbdd.2
        _ ≤ g (projFst xy) := min_le_left _ _
        _ ≤ 1 := (hg_range (projFst xy)).2

  -- Integrability of `|f - g|` composed with the two projections
  have hdiff_int_fst : Integrable (fun xy => |f (projFst xy) - g (projFst xy)|) μn := by
    apply Integrable.abs; apply Integrable.of_bound (C := 2)
    · exact (hf_meas.comp h_projFst_meas).sub (hg_meas.comp h_projFst_meas) |>.aestronglyMeasurable
    · filter_upwards with xy; rw [Real.norm_eq_abs]
      have hf_bdd : |f (projFst xy)| ≤ 1 := by
        rw [abs_of_pos (hf_interior (projFst xy)).1]; exact le_of_lt (hf_interior (projFst xy)).2
      have hg_bdd : |g (projFst xy)| ≤ 1 := by
        rw [abs_of_nonneg (hg_range (projFst xy)).1]; exact (hg_range (projFst xy)).2
      calc |f (projFst xy) - g (projFst xy)|
          ≤ |f (projFst xy) - 0| + |0 - g (projFst xy)| := abs_sub_le _ 0 _
        _ = |f (projFst xy)| + |g (projFst xy)| := by simp [abs_neg]
        _ ≤ 1 + 1 := add_le_add hf_bdd hg_bdd
        _ = 2 := by ring
  have hdiff_int_snd : Integrable (fun xy => |f (projSnd xy) - g (projSnd xy)|) μn := by
    apply Integrable.abs; apply Integrable.of_bound (C := 2)
    · exact (hf_meas.comp h_projSnd_meas).sub (hg_meas.comp h_projSnd_meas) |>.aestronglyMeasurable
    · filter_upwards with xy; rw [Real.norm_eq_abs]
      have hf_bdd : |f (projSnd xy)| ≤ 1 := by
        rw [abs_of_pos (hf_interior (projSnd xy)).1]; exact le_of_lt (hf_interior (projSnd xy)).2
      have hg_bdd : |g (projSnd xy)| ≤ 1 := by
        rw [abs_of_nonneg (hg_range (projSnd xy)).1]; exact (hg_range (projSnd xy)).2
      calc |f (projSnd xy) - g (projSnd xy)|
          ≤ |f (projSnd xy) - 0| + |0 - g (projSnd xy)| := abs_sub_le _ 0 _
        _ = |f (projSnd xy)| + |g (projSnd xy)| := by simp [abs_neg]
        _ ≤ 1 + 1 := add_le_add hf_bdd hg_bdd
        _ = 2 := by ring

  have h_eq_f : gaussianNoiseStabilityJ' n ρ f f = ∫ xy, borellJ (f (projFst xy)) (f (projSnd xy)) ρ ∂μn := rfl
  have h_eq_g : gaussianNoiseStabilityJ' n ρ g g = ∫ xy, borellJ (g (projFst xy)) (g (projSnd xy)) ρ ∂μn := rfl

  calc |gaussianNoiseStabilityJ' n ρ f f - gaussianNoiseStabilityJ' n ρ g g|
      = |∫ xy, borellJ (f (projFst xy)) (f (projSnd xy)) ρ ∂μn -
          ∫ xy, borellJ (g (projFst xy)) (g (projSnd xy)) ρ ∂μn| := by rw [h_eq_f, h_eq_g]
    _ = |∫ xy, (borellJ (f (projFst xy)) (f (projSnd xy)) ρ -
          borellJ (g (projFst xy)) (g (projSnd xy)) ρ) ∂μn| := by
        rw [← integral_sub hJ_int_f hJ_int_g]
    _ ≤ ∫ xy, |borellJ (f (projFst xy)) (f (projSnd xy)) ρ -
          borellJ (g (projFst xy)) (g (projSnd xy)) ρ| ∂μn := by
        have h := norm_integral_le_integral_norm (μ := μn)
          (fun xy => borellJ (f (projFst xy)) (f (projSnd xy)) ρ - borellJ (g (projFst xy)) (g (projSnd xy)) ρ)
        simp only [Real.norm_eq_abs] at h; exact h
    _ ≤ ∫ xy, (|f (projFst xy) - g (projFst xy)| + |f (projSnd xy) - g (projSnd xy)|) ∂μn := by
        apply integral_mono_ae (hJ_int_f.sub hJ_int_g).abs (hdiff_int_fst.add hdiff_int_snd)
        filter_upwards with xy; exact h_pointwise xy
    _ = ∫ xy, |f (projFst xy) - g (projFst xy)| ∂μn + ∫ xy, |f (projSnd xy) - g (projSnd xy)| ∂μn := by
        rw [integral_add hdiff_int_fst hdiff_int_snd]
    _ = ∫ x, |f x - g x| ∂γn + ∫ x, |f x - g x| ∂γn := by
        congr 1
        -- Both marginals are standard Gaussian
        · simp only [← Pi.sub_apply]
          rw [← h_fst_map, integral_map h_projFst_meas.aemeasurable
            (by simpa only [Real.norm_eq_abs] using
              (hf_meas.sub hg_meas).norm.aestronglyMeasurable)]
        · simp only [← Pi.sub_apply]
          rw [← h_snd_map, integral_map h_projSnd_meas.aemeasurable
              (by simpa only [Real.norm_eq_abs] using
                (hf_meas.sub hg_meas).norm.aestronglyMeasurable)]
    _ = 2 * ∫ x, |f x - g x| ∂γn := by ring
/-- For every `η > 0` there are `ε ∈ (0, 1/2)` and `t > 0` such that the diagonal noise
stability of `regularize ε t f` is within `η` of that of `f`.

The proof takes `regularize ε t f` within `η / 4` of `f` in `L¹` (`regularize_close_L1`) and
applies the Lipschitz bound `noiseStabilityJ'_L1_lipschitz_of_interior`, which needs the values
of the regularization in `[ε, 1 - ε] ⊆ (0, 1)`. -/
lemma noiseStabilityJ'_close_of_regularize_close_L1
    {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ η : ℝ, 0 < η →
      ∃ ε t : ℝ, (0 < ε ∧ ε < (1 / 2 : ℝ)) ∧ 0 < t ∧
        |gaussianNoiseStabilityJ' n ρ (regularize (n := n) ε t f) (regularize (n := n) ε t f) -
          gaussianNoiseStabilityJ' n ρ f f| ≤ η := by
  intro η hη
  -- Take the regularization within η/4 of f in L¹
  obtain ⟨ε, t, ⟨hε_pos, hε_lt⟩, ht_pos, hL1_close⟩ := regularize_close_L1 hf_meas hf_range (η/4) (by linarith)
  use ε, t
  refine ⟨⟨hε_pos, hε_lt⟩, ht_pos, ?_⟩
  -- The regularized function f_reg has values in [ε, 1-ε] ⊆ (0, 1)
  have hf_reg_interior : ∀ x, 0 < regularize (n := n) ε t f x ∧ regularize (n := n) ε t f x < 1 := by
    intro x
    have h := regularize_uniform_interior hf_meas hf_range ⟨hε_pos, hε_lt⟩ (t := t) x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hf_reg_meas : Measurable (regularize (n := n) ε t f) := by
    unfold regularize
    have heps_meas : Measurable (epsPerturb (n := n) ε f) := by
      unfold epsPerturb; exact measurable_const.add (measurable_const.mul hf_meas)
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (epsPerturb (n := n) ε f) heps_meas).measurable
  have hL1_bound := noiseStabilityJ'_L1_lipschitz_of_interior ρ hρ
    (regularize (n := n) ε t f) f hf_reg_meas hf_meas hf_reg_interior hf_range
  set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hint_eq : ∫ x, |regularize (n := n) ε t f x - f x| ∂γn =
      ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂γn := by
    apply integral_congr_ae
    apply ae_of_all; intro x; exact (Real.norm_eq_abs _).symm
  calc |gaussianNoiseStabilityJ' n ρ (regularize (n := n) ε t f) (regularize (n := n) ε t f) -
           gaussianNoiseStabilityJ' n ρ f f|
      ≤ 2 * ∫ x, |regularize (n := n) ε t f x - f x| ∂γn := hL1_bound
    _ = 2 * ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂γn := by rw [hint_eq]
    _ ≤ 2 * (η / 4) := by gcongr
    _ = η / 2 := by ring
    _ ≤ η := by linarith

end Regularization

end
end Gaussian
