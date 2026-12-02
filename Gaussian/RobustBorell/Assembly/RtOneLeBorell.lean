import Gaussian.Isoperimetry.ContinuityAtZero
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
import Gaussian.RobustBorell.PerLevel.IntegratedFromSymmDiff
import Gaussian.OU.Basic

/-!
# The bound `R_1 ≤ J(μ, μ; ρ)` from the functional Borell inequality

For the path `R_t` of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, Eq. (2.1),
this file proves

`R_t 1 f f ρ = gaussianNoiseStabilityJ' n ρ (P_1 f) (P_1 f) ≤ borellJ μ μ ρ`

when `f` takes values in `[ε, 1-ε]` for some `0 < ε ≤ 1/2` and has Gaussian mean `μ`. The proof
applies the functional Borell inequality `noiseStability_truncated_le_borellJ` to the smooth
function `P_1 f`, which again takes values in `[ε, 1-ε]` and has mean `μ`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- `P_t` preserves a pointwise lower bound `c ≤ f` of a measurable function with
`0 ≤ c ≤ f ≤ 1`. -/
lemma ornsteinUhlenbeck'_lower_bound_of_const_le
    (t : ℝ) (f : Rn(n) → ℝ) (hf_meas : Measurable f)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ y, c ≤ f y) (hf_le_one : ∀ y, f y ≤ 1) (x : Rn(n)) :
    c ≤ ornsteinUhlenbeck' n t f x := by
  -- `P_t f` is an average of values of `f`, so it preserves pointwise lower bounds.
  classical
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  let γn : Measure (Rn(n)) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- integral monotonicity against a probability measure
  have h_int :
      MeasureTheory.Integrable
        (fun z : Rn(n) =>
          f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) γn := by
    -- bounded measurable ⇒ integrable
    have hmeas_arg :
        Measurable (fun z : Rn(n) => fun i =>
          Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) := by
      refine Measurable.of_eval (fun i => ?_)
      exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
    refine MeasureTheory.Integrable.of_bound (C := 1)
      ((hf_meas.comp hmeas_arg).aestronglyMeasurable) ?_
    filter_upwards with z
    have h0 : 0 ≤ f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) :=
      le_trans hc0 (hc _)
    have h1 : f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) ≤ 1 :=
      hf_le_one _
    have habs : |f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)| ≤ 1 := by
      have : (-1 : ℝ) ≤ f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) := by
        linarith
      exact abs_le.2 ⟨this, h1⟩
    simpa [Real.norm_eq_abs] using habs
  have hmono :
      (∫ z, c ∂γn) ≤
        ∫ z, f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)
          ∂γn := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun _ => hc0)
    · exact h_int
    · exact Filter.Eventually.of_forall (fun z => hc _)
  -- simplify the constant integral
  simpa [γn] using hmono

/-- `P_t` preserves a pointwise upper bound `f ≤ c` of a nonnegative function. -/
lemma ornsteinUhlenbeck'_upper_bound_of_le_const
    (t : ℝ) (f : Rn(n) → ℝ)
    (c : ℝ) (hf0 : ∀ y, 0 ≤ f y) (hfc : ∀ y, f y ≤ c) (x : Rn(n)) :
    ornsteinUhlenbeck' n t f x ≤ c := by
  classical
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  let γn : Measure (Rn(n)) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hmono :
      (∫ z,
          f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)
          ∂γn) ≤
        ∫ _z, c ∂γn := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun z => hf0 _)
    · exact MeasureTheory.integrable_const (μ := γn) c
    · exact Filter.Eventually.of_forall (fun z => hfc _)
  simpa [γn] using hmono

/-- `R_1 ≤ J(μ, μ; ρ)`: if `ε ≤ f ≤ 1 - ε` with `0 < ε ≤ 1/2`, `f` is measurable with Gaussian
mean `μ ∈ (0,1)`, and `0 < ρ < 1`, then `R_t 1 f f ρ ≤ borellJ μ μ ρ`. -/
theorem R_t_one_le_borellJ_of_uniform_interior
    (f : Rn(n) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (μ : ℝ)
    (hμ : 0 < μ ∧ μ < 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    R_t 1 f f ρ ≤ borellJ μ μ ρ := by
  classical
  -- Apply functional Borell to `f₁ := P_1 f`.
  set f₁ : Rn(n) → ℝ := ornsteinUhlenbeck' n 1 f with hf₁_def
  have hf₁_meas : Measurable f₁ := by
    simpa [hf₁_def] using
      (Gaussian.measurable_ornsteinUhlenbeck' (n := n) (t := (1 : ℝ)) (f := f) hf_meas)

  have hf₁_range : ∀ x, ε ≤ f₁ x ∧ f₁ x ≤ 1 - ε := by
    intro x
    have hε0 : 0 ≤ ε := le_of_lt hε
    have h1ε0 : 0 ≤ 1 - ε := by linarith
    have hlow : ε ≤ f₁ x := by
      -- pointwise lower bound survives O-U averaging
      have hc : ∀ y, ε ≤ f y := fun y => (hf_uniform_interior y).1
      simpa [hf₁_def] using
        ornsteinUhlenbeck'_lower_bound_of_const_le (n := n) (t := (1 : ℝ))
          (f := f) hf_meas (c := ε) hε0 hc (fun y => (hf_range y).2) x
    have hhigh : f₁ x ≤ 1 - ε := by
      have hf0 : ∀ y, 0 ≤ f y := fun y => (hf_range y).1
      have hfc : ∀ y, f y ≤ 1 - ε := fun y => (hf_uniform_interior y).2
      simpa [hf₁_def] using
        ornsteinUhlenbeck'_upper_bound_of_le_const (n := n) (t := (1 : ℝ))
          (f := f) (c := 1 - ε) hf0 hfc x
    exact ⟨hlow, hhigh⟩

  have hf₁_contDiff : ContDiff ℝ 3 f₁ := by
    have hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
      refine ⟨1, ?_⟩
      intro x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    simpa [hf₁_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_contDiff_three_of_bdd (n := n) (t := (1 : ℝ))
        (by norm_num : (0 : ℝ) < 1) hf_meas hbdd

  have hf₁_cont : Continuous f₁ := hf₁_contDiff.continuous

  have hf₁_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f₁ y i‖ ≤ C * (1 + ‖y‖ ^ m) := by
    have hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
      refine ⟨1, ?_⟩
      intro x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    -- Growth of the gradient of `P_1 f` follows from regularization of bounded functions.
    simpa [hf₁_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_grad_growth_of_bdd (n := n) (t := (1 : ℝ))
        (by norm_num : (0 : ℝ) < 1) hf_meas hbdd

  have hf₁_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f₁ · i) y j‖ ≤ C * (1 + ‖y‖ ^ m) := by
    have hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
      refine ⟨1, ?_⟩
      intro x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    simpa [hf₁_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_hess_growth_of_bdd (n := n) (t := (1 : ℝ))
        (by norm_num : (0 : ℝ) < 1) hf_meas hbdd

  have hf₁_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f₁ · i) · j) y k‖ ≤ C * (1 + ‖y‖ ^ m) := by
    have hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
      refine ⟨1, ?_⟩
      intro x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    simpa [hf₁_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_third_growth_of_bdd (n := n) (t := (1 : ℝ))
        (by norm_num : (0 : ℝ) < 1) hf_meas hbdd

  have hμf₁ : 0 < gaussianMean n f₁ ∧ gaussianMean n f₁ < 1 := by
    -- `P_t` preserves mean, so the mean is still `μ`.
    have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
      -- bounded measurable ⇒ integrable
      have hmeas : AEStronglyMeasurable f (gaussianPi n) := hf_meas.aestronglyMeasurable
      refine MeasureTheory.Integrable.of_bound (C := 1) hmeas ?_
      filter_upwards with x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    have hf₁_mean : gaussianMean n f₁ = gaussianMean n f := by
      -- mean preservation is stated for `t ≥ 0`
      have ht0 : (0 : ℝ) ≤ 1 := by norm_num
      simpa [hf₁_def] using
        (ornsteinUhlenbeck'_preserves_mean (n := n) (f := f) hf_int (t := (1 : ℝ)) ht0)
    have : gaussianMean n f₁ = μ := by simpa [hf₁_mean] using h_mean
    constructor <;> linarith [hμ.1, hμ.2]

  -- Apply the functional Borell inequality to `f₁`.
  have h_borell :=
    noiseStability_truncated_le_borellJ (n := n) (f := f₁)
      (δ := ε) hε hε_half hf₁_range
      hf₁_meas hf₁_contDiff hf₁_cont
      hf₁_grad_growth hf₁_hess_growth hf₁_third_growth
      ρ hρ hμf₁
  have hf₁_mean : gaussianMean n f₁ = μ := by
    have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
      -- bounded measurable ⇒ integrable
      have hmeas : AEStronglyMeasurable f (gaussianPi n) := hf_meas.aestronglyMeasurable
      refine MeasureTheory.Integrable.of_bound (C := 1) hmeas ?_
      filter_upwards with x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    have ht0 : (0 : ℝ) ≤ 1 := by norm_num
    have hf₁_mean' :
        gaussianMean n f₁ = gaussianMean n f := by
      simpa [hf₁_def] using
        (ornsteinUhlenbeck'_preserves_mean (n := n) (f := f) hf_int (t := (1 : ℝ)) ht0)
    simpa [hf₁_mean'] using h_mean
  -- `R_t 1 f f ρ` is by definition the noise stability of `f₁ = P_1 f`.
  have hR :
      R_t 1 f f ρ = gaussianNoiseStabilityJ' n ρ f₁ f₁ := by
    simp [R_t, R_t', hf₁_def, f₁]
  have hf₁_meanμ : gaussianMean n f₁ = μ := by
    have hf_int : MeasureTheory.Integrable f (gaussianPi n) := by
      have hmeas : AEStronglyMeasurable f (gaussianPi n) := hf_meas.aestronglyMeasurable
      refine MeasureTheory.Integrable.of_bound (C := 1) hmeas ?_
      filter_upwards with x
      have h0 : 0 ≤ f x := (hf_range x).1
      have h1 : f x ≤ 1 := (hf_range x).2
      have habs : |f x| ≤ 1 := by
        have : -1 ≤ f x := by linarith
        exact abs_le.2 ⟨this, h1⟩
      simpa [Real.norm_eq_abs] using habs
    have ht0 : (0 : ℝ) ≤ 1 := by norm_num
    have hf₁_mean' :
        gaussianMean n f₁ = gaussianMean n f := by
      simpa [hf₁_def] using
        (ornsteinUhlenbeck'_preserves_mean (n := n) (f := f) hf_int (t := (1 : ℝ)) ht0)
    simpa [hf₁_mean'] using h_mean
  have hmean_μ :
      borellJ (gaussianMean n f₁) (gaussianMean n f₁) ρ = borellJ μ μ ρ := by
    simp [hf₁_meanμ]
  have :
      gaussianNoiseStabilityJ' n ρ f₁ f₁ ≤ borellJ μ μ ρ := by
    simpa [hmean_μ] using h_borell
  simpa [hR] using this

/-- The case `μ = 1/2` of `R_t_one_le_borellJ_of_uniform_interior`:
`R_t 1 f f ρ ≤ borellJ (1/2) (1/2) ρ`. -/
theorem R_t_one_le_borellJ_of_uniform_interior_mean_half
    (f : Rn(n) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    R_t 1 f f ρ ≤ borellJ (1 / 2) (1 / 2) ρ := by
  have hμ : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
  simpa using
    R_t_one_le_borellJ_of_uniform_interior
      (n := n) (f := f) hf_meas hf_range ε hε hε_half hf_uniform_interior
      (μ := (1 / 2 : ℝ)) hμ h_mean ρ hρ

end

end Gaussian.RobustBorell
