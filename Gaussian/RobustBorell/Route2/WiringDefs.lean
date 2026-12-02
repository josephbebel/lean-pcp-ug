import Gaussian.OU.KernelDensity.Basic
import Gaussian.Borell.J.NoiseStability

/-!
# Regularization data for the epigraph argument

`Route2RegularizedData n ρ η f` bundles a regularized representative `f_reg` of `f`: smooth, with
polynomially growing derivatives up to order three, uniformly interior with margin `ε0`, of mean
`1/2`, within `η` of `f` in `L¹`, and with deficit at most `δ + η` whenever `f` has deficit `δ`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

/-- A regularization of `f` for the epigraph argument at correlation `ρ` and accuracy `η`: a margin
`ε0 ∈ (0, 1/2)`, a time `t > 0`, and `f_reg = regularize ε0 t f`, which is measurable, takes values
in `[ε0, 1 - ε0]`, has Gaussian mean `1/2`, is `C³` with first, second and third partial
derivatives of polynomial growth, is within `η` of `f` in `L¹(γₙ)`, and has noise-stability deficit
at most `δ0 + η` whenever `f` has deficit at most `δ0`. -/
structure Route2RegularizedData
    (n : ℕ) (ρ η : ℝ) (f : (Fin n → ℝ) → ℝ) where
  ε0 : ℝ
  t : ℝ
  f_reg : (Fin n → ℝ) → ℝ
  hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ)
  ht : 0 < t
  hf_reg_def : f_reg = Gaussian.Regularization.regularize (n := n) ε0 t f
  hf_reg_interior : ∀ x, ε0 ≤ f_reg x ∧ f_reg x ≤ 1 - ε0
  hf_reg_meas : Measurable f_reg
  hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1
  hf_reg_mean : gaussianMean n f_reg = (1 / 2 : ℝ)
  hf_reg_smooth : ContDiff ℝ 3 f_reg
  hf_reg_grad :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m)
  hf_reg_hess :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖ ^ m)
  hf_reg_third :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤
        C * (1 + ‖y‖ ^ m)
  hL1_close :
    ∫ x, ‖f_reg x - f x‖ ∂(MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ≤ η
  h_deficit_transfer :
    ∀ δ0 : ℝ,
      gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1 / 2) (1 / 2) ρ - δ0 →
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ (1 / 2) (1 / 2) ρ - (δ0 + η)

end OneFunc

end

end Gaussian.RobustBorell
