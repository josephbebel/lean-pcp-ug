import Gaussian.Measure.Range01.Affine
import Gaussian.Borell.StabilityBound
import Gaussian.OU.Regularization.Main

/-!
# Borell's inequality for measurable `[0,1]`-valued functions

Borell's noise-stability inequality without smoothness hypotheses: for measurable
`f : ℝⁿ → [0, 1]` with Gaussian mean `μ` and `0 < ρ < 1`,
`E[J(f(X), f(Y); ρ)] ≤ J(μ, μ; ρ)` and `Stab_ρ(f) ≤ Γ_ρ(μ)`. The proof applies the smooth case
(`noiseStability_truncated_le_borellJ`) to an Ornstein–Uhlenbeck regularization of `f`, which
changes both sides by an arbitrarily small amount. This is the non-robust statement, Theorem 1.2
of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, for `f = g`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- Theorem 1.2 of Mossel–Neeman for `f = g`: if `f : ℝⁿ → [0,1]` is measurable with Gaussian
mean `μ` and `0 < ρ < 1`, then `E[J(f(X), f(Y); ρ)] ≤ J(μ, μ; ρ)` for `ρ`-correlated standard
Gaussian vectors `X, Y`.

The proof is by contradiction: a regularized `f` close to `f` in noise stability would violate
the smooth inequality `noiseStability_truncated_le_borellJ`. -/
theorem gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ρ μ : ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_mean : gaussianMean n f = μ) :
    gaussianNoiseStabilityJ' n ρ f f ≤ borellJ μ μ ρ := by
  by_contra hgt
  set gap := gaussianNoiseStabilityJ' n ρ f f - borellJ μ μ ρ with hgap_def
  have hgap : 0 < gap := by
    dsimp [gap]
    linarith
  set ε := min (gap / 16) (1 / 4 : ℝ) with hε_def
  set η := gap / 4 with hη_def
  have hε_pos : 0 < ε := by
    rw [hε_def]
    apply lt_min
    · linarith
    · norm_num
  have hε_lt_half : ε < 1 / 2 := by
    rw [hε_def]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη : 0 < η := by
    rw [hη_def]
    linarith
  have hε_le_gap16 : ε ≤ gap / 16 := by
    rw [hε_def]
    exact min_le_left _ _
  have hεη : ε < η / 2 := by
    rw [hη_def]
    linarith
  obtain ⟨t, ht_pos, hf_reg_range, hf_reg_mean, hf_reg_smooth, hf_reg_grad, hf_reg_hess,
      hf_reg_third, hL1_close, hstab_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := f) hf_meas hf_bdd μ hf_mean ρ hρ ε ⟨hε_pos, hε_lt_half⟩ η hη hεη
  set f_reg := Gaussian.Regularization.regularize (n := n) ε t f with hf_reg_def
  have hf_reg_cont : Continuous f_reg := hf_reg_smooth.continuous
  have hf_reg_meas : Measurable f_reg := hf_reg_cont.measurable
  have hμ_range : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [hf_mean] using
      bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) f hf_meas hf_bdd
  have hμ_reg_bounds : ε ≤ gaussianMean n f_reg ∧ gaussianMean n f_reg ≤ 1 - ε := by
    rw [hf_reg_mean]
    exact Gaussian.affine01_interior (le_of_lt hε_lt_half) hμ_range.1 hμ_range.2
  have hμ_reg01 : 0 < gaussianMean n f_reg ∧ gaussianMean n f_reg < 1 := by
    constructor
    · exact lt_of_lt_of_le hε_pos hμ_reg_bounds.1
    · exact lt_of_le_of_lt hμ_reg_bounds.2 (by linarith [hε_pos])
  have hJ_reg_le :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≤
        borellJ (gaussianMean n f_reg) (gaussianMean n f_reg) ρ :=
    noiseStability_truncated_le_borellJ (n := n) (f := f_reg) (δ := ε)
      hε_pos hε_lt_half.le hf_reg_range hf_reg_meas hf_reg_smooth hf_reg_cont
      hf_reg_grad hf_reg_hess hf_reg_third ρ hρ hμ_reg01
  have hnear :
      gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - (-gap) := by
    dsimp [gap]
    linarith
  have hJ_reg_ge :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (-gap + η) :=
    hstab_transfer (-gap) hnear
  have hmean_shift : |gaussianMean n f_reg - μ| ≤ ε := by
    rw [hf_reg_mean]
    exact Gaussian.abs_affine01_sub_self_le (le_of_lt hε_pos) hμ_range.1 hμ_range.2
  have hJ_shift :
      |borellJ (gaussianMean n f_reg) (gaussianMean n f_reg) ρ - borellJ μ μ ρ| ≤ 2 * ε := by
    have hdiag :=
      Gaussian.Regularization.borellJ_diagonal_lipschitz
        (ρ := ρ) (a := gaussianMean n f_reg) (b := μ) hρ hμ_reg01 hμ_range
    linarith
  have hJ_reg_le_mu : gaussianNoiseStabilityJ' n ρ f_reg f_reg ≤ borellJ μ μ ρ + gap / 8 := by
    have hJ_borell_le :
        borellJ (gaussianMean n f_reg) (gaussianMean n f_reg) ρ ≤ borellJ μ μ ρ + 2 * ε := by
      linarith [(abs_le.mp hJ_shift).2]
    have hJ_reg_le_eps :
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≤ borellJ μ μ ρ + 2 * ε := by
      exact le_trans hJ_reg_le hJ_borell_le
    linarith
  have hJ_reg_ge_mu : gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ + 3 * gap / 4 := by
    rw [hη_def] at hJ_reg_ge
    linarith
  linarith

/-- Borell's noise-stability inequality for measurable `f : ℝⁿ → [0,1]` with Gaussian mean `μ`
and `0 < ρ < 1`: `Stab_ρ(f) = E[f(X) f(Y)] ≤ Γ_ρ(μ)`. It follows from
`gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01` and `f(X) f(Y) ≤ J(f(X), f(Y); ρ)`
on average (`gaussianNoiseStability_le_gaussianNoiseStabilityJ`). -/
theorem borell_gaussian_stability_bound_measurable
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f)
    (hf_bounded : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ)
    (hf_mean : gaussianMean n f = μ) :
    gaussianNoiseStability n ρ f ≤ borelGamma ρ μ := by
  have h_stab_le_J :
      gaussianNoiseStability n ρ f ≤ gaussianNoiseStabilityJ' n ρ f f :=
    gaussianNoiseStability_le_gaussianNoiseStabilityJ n ρ f hρ hf_bounded hf_meas
  have hJ_le :
      gaussianNoiseStabilityJ' n ρ f f ≤ borellJ μ μ ρ := by
    exact gaussianNoiseStabilityJ'_le_borellJ_of_measurable_range01
      n f ρ μ hf_meas hf_bounded hρ hf_mean
  exact le_trans h_stab_le_J (by simpa [borelGamma] using hJ_le)

end
