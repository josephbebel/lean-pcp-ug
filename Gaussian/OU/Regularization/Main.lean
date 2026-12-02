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
import Gaussian.OU.Regularization.ApproxL1
import Gaussian.OU.Regularization.Stability
import Gaussian.OU.Regularization.Growth
open Finset

/-!
# Smooth regularization of `[0, 1]`-valued functions on Gaussian space

For measurable `f : ℝⁿ → [0, 1]` with Gaussian mean `μ`, the regularization
`regularize ε t f = P_t (ε + (1 - 2ε) f)` (with `P_t` the Ornstein–Uhlenbeck semigroup) has
values in `[ε, 1 - ε]`, has mean `ε + (1 - 2ε) μ`, is `C³` with derivatives of polynomial growth
up to order three, is `η`-close to `f` in `L¹(γⁿ)`, and turns a deficit `δ` of the noise
stability functional `E_ρ[J(f(X), f(Y))]` against `borellJ μ μ ρ` into a deficit at most `δ + η`.
The two theorems here state this for suitable `ε, t`, and for a prescribed small `ε`.

These are the test functions used where the proofs of Borell's noise stability inequality and of
its robust form (Mossel–Neeman, *Robust optimality of Gaussian noise stability*) differentiate
along the Ornstein–Uhlenbeck semigroup.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

/-- For every `η > 0` there are `ε ∈ (0, 1/2)` and `t > 0` such that `regularize ε t f` takes
values in `[ε, 1 - ε]`, has mean `ε + (1 - 2ε) μ`, is `C³` with polynomially growing first, second
and third partial derivatives, is `η`-close to `f` in `L¹`, and satisfies: if the noise stability
functional of `f` is at least `borellJ μ μ ρ - δ`, that of the regularization is at least
`borellJ μ μ ρ - (δ + η)`. -/
theorem exists_regularized_for_derivative_chain
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ)
    (hμ : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε t : ℝ,
      (0 < ε ∧ ε < (1 / 2 : ℝ)) ∧ 0 < t ∧
      let f_reg := regularize (n := n) ε t f
      (∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε) ∧
      gaussianMean n f_reg = ε + (1 - 2 * ε) * μ ∧
      ContDiff ℝ 3 f_reg ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖^m)) ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖^m)) ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤ C * (1 + ‖y‖^m)) ∧
      (∫ x, ‖f_reg x - f x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ η) ∧
      (∀ δ : ℝ,
        gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ →
          gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η)) := by
  have hη2 : 0 < η / 2 := by linarith [hη]
  obtain ⟨ε, t, ⟨hε_pos, hε_lt⟩, ht_pos, hL1_close_half⟩ := regularize_close_L1 hf_meas hf_range (η / 2) hη2
  use ε, t
  refine ⟨⟨hε_pos, hε_lt⟩, ht_pos, ?_⟩
  set f_reg := regularize (n := n) ε t f with hf_reg_def
  have hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε :=
    regularize_uniform_interior hf_meas hf_range ⟨hε_pos, hε_lt⟩
  have hf_reg_meas : Measurable f_reg := by
    simp only [hf_reg_def, regularize]
    have heps_meas : Measurable (KernelInterior.epsPerturb (n := n) ε f) := by
      unfold KernelInterior.epsPerturb
      exact measurable_const.add (measurable_const.mul hf_meas)
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (KernelInterior.epsPerturb (n := n) ε f) heps_meas).measurable
  have hf_int : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    apply Integrable.of_bound hf_meas.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx := hf_range x
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hf_reg_mean : gaussianMean n f_reg = ε + (1 - 2 * ε) * μ := by
    rw [hf_reg_def, gaussianMean_regularize_eq ε t μ hf_int (le_of_lt ht_pos) hμ]
  have hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hf_reg_smooth : ContDiff ℝ 3 f_reg := by
    simpa [hf_reg_def] using regularize_contDiff (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hf_reg_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using regularize_grad_growth (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hf_reg_hess : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using regularize_hess_growth (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hf_reg_third : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using regularize_third_growth (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hL1_close : ∫ x, ‖f_reg x - f x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ η := by
    exact le_trans hL1_close_half (by linarith)
  have hstab_close : ∀ δ : ℝ,
      gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ →
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η) := by
    intro δ hδ
    have hf_reg_interior' : ∀ x, 0 < f_reg x ∧ f_reg x < 1 := by
      intro x
      exact ⟨by linarith [(hf_reg_interior x).1], by linarith [(hf_reg_interior x).2]⟩
    have hL1_bound := noiseStabilityJ'_L1_lipschitz_of_interior ρ hρ f_reg f hf_reg_meas hf_meas hf_reg_interior' hf_range
    set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    have hint_eq : ∫ x, |f_reg x - f x| ∂γn = ∫ x, ‖f_reg x - f x‖ ∂γn := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      exact (Real.norm_eq_abs _).symm
    have hstab_diff_bound : |gaussianNoiseStabilityJ' n ρ f_reg f_reg - gaussianNoiseStabilityJ' n ρ f f| ≤ η := by
      calc |gaussianNoiseStabilityJ' n ρ f_reg f_reg - gaussianNoiseStabilityJ' n ρ f f|
          ≤ 2 * ∫ x, |f_reg x - f x| ∂γn := hL1_bound
        _ = 2 * ∫ x, ‖f_reg x - f x‖ ∂γn := by rw [hint_eq]
        _ ≤ 2 * (η / 2) := by linarith [hL1_close_half]
        _ = η := by ring
    have h_from_abs : gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ gaussianNoiseStabilityJ' n ρ f f - η := by
      linarith [neg_abs_le (gaussianNoiseStabilityJ' n ρ f_reg f_reg - gaussianNoiseStabilityJ' n ρ f f), hstab_diff_bound]
    calc gaussianNoiseStabilityJ' n ρ f_reg f_reg
        ≥ gaussianNoiseStabilityJ' n ρ f f - η := h_from_abs
      _ ≥ (borellJ μ μ ρ - δ) - η := by linarith [hδ]
      _ = borellJ μ μ ρ - (δ + η) := by ring
  exact ⟨hf_reg_interior, hf_reg_mean, hf_reg_smooth, hf_reg_grad, hf_reg_hess, hf_reg_third, hL1_close, hstab_close⟩

/-- Version of `exists_regularized_for_derivative_chain` with `ε ∈ (0, 1/2)` prescribed: if
`ε < η / 2`, some `t > 0` gives the same conclusions. -/
theorem exists_regularized_for_derivative_chain_of_fixed_eps
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ)
    (hμ : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε : ℝ) (hε : 0 < ε ∧ ε < (1 / 2 : ℝ))
    (η : ℝ) (_hη : 0 < η) (hεη : ε < η / 2) :
    ∃ t : ℝ, 0 < t ∧
      let f_reg := regularize (n := n) ε t f
      (∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε) ∧
      gaussianMean n f_reg = ε + (1 - 2 * ε) * μ ∧
      ContDiff ℝ 3 f_reg ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖^m)) ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖^m)) ∧
      (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤ C * (1 + ‖y‖^m)) ∧
      (∫ x, ‖f_reg x - f x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ η) ∧
      (∀ δ : ℝ,
        gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ →
          gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η)) := by
  have hη2 : 0 < η / 2 := by linarith [_hη]
  obtain ⟨t, ht_pos, hL1_close_half⟩ :=
    regularize_close_L1_of_fixed_eps (n := n) (f := f) hf_meas hf_range ε hε (η / 2) hεη
  refine ⟨t, ht_pos, ?_⟩
  set f_reg := regularize (n := n) ε t f with hf_reg_def
  have hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε :=
    regularize_uniform_interior hf_meas hf_range hε
  have hf_reg_meas : Measurable f_reg := by
    simp only [hf_reg_def, regularize]
    have heps_meas : Measurable (KernelInterior.epsPerturb (n := n) ε f) := by
      unfold KernelInterior.epsPerturb
      exact measurable_const.add (measurable_const.mul hf_meas)
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (KernelInterior.epsPerturb (n := n) ε f) heps_meas).measurable
  have hf_int : Integrable f (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    apply Integrable.of_bound hf_meas.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx := hf_range x
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hf_reg_mean : gaussianMean n f_reg = ε + (1 - 2 * ε) * μ := by
    rw [hf_reg_def, gaussianMean_regularize_eq ε t μ hf_int (le_of_lt ht_pos) hμ]
  have hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hf_reg_smooth : ContDiff ℝ 3 f_reg := by
    simpa [hf_reg_def] using regularize_contDiff (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hf_reg_grad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using regularize_grad_growth (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hf_reg_hess : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using regularize_hess_growth (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hf_reg_third : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using regularize_third_growth (n := n) (f := f) hf_meas hf_bdd ht_pos
  have hL1_close : ∫ x, ‖f_reg x - f x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ η := by
    exact le_trans hL1_close_half (by linarith)
  have hstab_close : ∀ δ : ℝ,
      gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ →
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η) := by
    intro δ hδ
    have hf_reg_interior' : ∀ x, 0 < f_reg x ∧ f_reg x < 1 := by
      intro x
      exact ⟨by linarith [(hf_reg_interior x).1], by linarith [(hf_reg_interior x).2]⟩
    have hL1_bound := noiseStabilityJ'_L1_lipschitz_of_interior ρ hρ f_reg f hf_reg_meas hf_meas hf_reg_interior' hf_range
    set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    have hint_eq : ∫ x, |f_reg x - f x| ∂γn = ∫ x, ‖f_reg x - f x‖ ∂γn := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      exact (Real.norm_eq_abs _).symm
    have hstab_diff_bound : |gaussianNoiseStabilityJ' n ρ f_reg f_reg - gaussianNoiseStabilityJ' n ρ f f| ≤ η := by
      calc |gaussianNoiseStabilityJ' n ρ f_reg f_reg - gaussianNoiseStabilityJ' n ρ f f|
          ≤ 2 * ∫ x, |f_reg x - f x| ∂γn := hL1_bound
        _ = 2 * ∫ x, ‖f_reg x - f x‖ ∂γn := by rw [hint_eq]
        _ ≤ 2 * (η / 2) := by linarith [hL1_close_half]
        _ = η := by ring
    have h_from_abs : gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ gaussianNoiseStabilityJ' n ρ f f - η := by
      linarith [neg_abs_le (gaussianNoiseStabilityJ' n ρ f_reg f_reg - gaussianNoiseStabilityJ' n ρ f f), hstab_diff_bound]
    calc gaussianNoiseStabilityJ' n ρ f_reg f_reg
        ≥ gaussianNoiseStabilityJ' n ρ f f - η := h_from_abs
      _ ≥ (borellJ μ μ ρ - δ) - η := by linarith [hδ]
      _ = borellJ μ μ ρ - (δ + η) := by ring
  exact ⟨hf_reg_interior, hf_reg_mean, hf_reg_smooth, hf_reg_grad, hf_reg_hess, hf_reg_third, hL1_close, hstab_close⟩

end Regularization

end
end Gaussian
