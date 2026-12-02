import Gaussian.RobustBorell.Defect
import Gaussian.OU.Regularization.Main
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.RobustBorell.Base.RegularizationFacts

/-!
# Nonnegativity of the one-function Borell deficit

Borell's inequality `E_ρ[J(f(X), f(Y); ρ)] ≤ J(1/2, 1/2; ρ)` for every measurable `[0,1]`-valued
`f` of Gaussian mean `1/2`, extending the version for smooth functions with values in the
interior, `noiseStability_truncated_le_borellJ`. Equivalently, the deficit `borellDefect1Func` is
nonnegative.

The proof is by contradiction. If the deficit `δ` were negative, regularize `f` with error
`η = -δ/2` (`Gaussian.Regularization.exists_regularized_for_derivative_chain`), keeping mean
`1/2`; the regularized function then has `J`-stability at least `J(1/2, 1/2; ρ) - (δ + η)`,
which exceeds `J(1/2, 1/2; ρ)` and contradicts the smooth inequality.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- For measurable `[0,1]`-valued functions of Gaussian mean `1/2`, the `J`-stability is bounded
by the Borell extremal value. -/
theorem gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01_mean_half
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    gaussianNoiseStabilityJ' n ρ f f ≤ borellJ (1 / 2) (1 / 2) ρ := by
  by_contra hgt
  have hdef_neg : borellDefect1Func n ρ f < 0 := by
    rw [borellDefect1Func]
    linarith
  let η : ℝ := -borellDefect1Func n ρ f / 2
  have hη : 0 < η := by
    dsimp [η]
    linarith
  obtain ⟨ε, t, hε, ht, hf_reg_range, hf_reg_mean, hf_reg_smooth, hf_reg_grad, hf_reg_hess,
      hf_reg_third, hL1_close, hstab_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain
      (n := n) (f := f) hf_meas hf_range (1 / 2 : ℝ) h_mean ρ hρ η hη
  set f_reg := Gaussian.Regularization.regularize (n := n) ε t f
  have hf_reg_cont : Continuous f_reg := hf_reg_smooth.continuous
  have hf_reg_meas : Measurable f_reg := hf_reg_cont.measurable
  have hf_reg_mean_half : gaussianMean n f_reg = (1 / 2 : ℝ) :=
    gaussianMean_eq_half_of_regularized_mean n ε f_reg hf_reg_mean
  have hf_reg_mean01 : 0 < gaussianMean n f_reg ∧ gaussianMean n f_reg < 1 := by
    rw [hf_reg_mean_half]
    norm_num
  have hJ_reg_le :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≤
        borellJ (gaussianMean n f_reg) (gaussianMean n f_reg) ρ :=
    noiseStability_truncated_le_borellJ (n := n) (f := f_reg) (δ := ε)
      hε.1 hε.2.le hf_reg_range hf_reg_meas hf_reg_smooth hf_reg_cont
      hf_reg_grad hf_reg_hess hf_reg_third ρ hρ hf_reg_mean01
  have hnear :
      gaussianNoiseStabilityJ' n ρ f f ≥
        borellJ (1 / 2) (1 / 2) ρ - borellDefect1Func n ρ f :=
    near_opt_of_borellDefect1Func (n := n) (ρ := ρ) (f := f)
  have hJ_reg_ge :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥
        borellJ (1 / 2) (1 / 2) ρ - (borellDefect1Func n ρ f + η) :=
    hstab_transfer (borellDefect1Func n ρ f) hnear
  rw [hf_reg_mean_half] at hJ_reg_le
  have hdef_eta_neg : borellDefect1Func n ρ f + η < 0 := by
    dsimp [η]
    linarith
  linarith

/-- The one-function deficit is nonnegative for every measurable `[0,1]`-valued function of
Gaussian mean `1/2`. -/
lemma borellDefect1Func_nonneg_of_measurable_range01_mean_half
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    0 ≤ borellDefect1Func n ρ f := by
  rw [borellDefect1Func]
  have hJ_le :=
    gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01_mean_half
      (n := n) f hf_meas hf_range ρ hρ h_mean
  linarith

end

end OneFunc

end Gaussian.RobustBorell
