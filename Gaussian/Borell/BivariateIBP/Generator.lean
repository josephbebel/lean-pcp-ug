import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds
import Gaussian.IBP.PolyGrowth.OneDim
import Gaussian.IBP.PolyGrowth.Coordinate
import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.OU.Generator
import Gaussian.Borell.BivariateIBP.Arithmetic
import Gaussian.Borell.BivariateIBP.GradientProduct
import Gaussian.Borell.BivariateIBP.FDerivProductGrowth
import Gaussian.Borell.BivariateIBP.ProductGrowth
import Gaussian.Borell.BivariateIBP.IntegrabilityFHess
import Gaussian.Borell.BivariateIBP.IntegrabilityFXGrad
import Gaussian.Borell.BivariateIBP.IntegrabilityGradProd
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Gaussian integration by parts for the Ornstein–Uhlenbeck generator

For `f` in `C¹` and `g` in `C²` with polynomially growing derivatives,
`gaussianIBP_ouGenerator` proves
  E[f(X) · Lg(X)] = -E[⟨∇f(X), ∇g(X)⟩]
where `L = Δ - ⟨x, ∇⟩` is the Ornstein–Uhlenbeck generator and `X` is standard Gaussian. This
is equation (2.1) of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, used in
the proof of `R_t_deriv_integration_by_parts`. The proof applies one-dimensional Gaussian
integration by parts in each coordinate to `f · ∂g/∂x_i`.
-/

/-- Gaussian integration by parts for the Ornstein–Uhlenbeck generator: for `f` in `C¹` and `g`
in `C²` such that `f`, `g`, `fderiv f`, `fderiv g` and `iteratedFDeriv ℝ 2 g` are bounded by
`C (1 + ‖z‖^m)`,
  `E[f · Lg] = -E[⟨∇f, ∇g⟩]`
under the standard Gaussian measure `γn` on `ℝⁿ`, where `L = ouGenerator`.

`L` is the generator of the Ornstein–Uhlenbeck semigroup, and the identity expresses its
self-adjointness with respect to the Gaussian measure. It is equation (2.1) of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*. -/
lemma gaussianIBP_ouGenerator {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hf_diff : ContDiff ℝ 1 f)
    (hg_diff : ContDiff ℝ 2 g)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖^m))
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ C * (1 + ‖z‖^m)) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ x, f x * ouGenerator g x ∂γn = -∫ x, ∑ i, gradient' f x i * gradient' g x i ∂γn := by
  /-
  Outline. The generator is Lg = Σ_i (∂²g/∂x_i² - x_i · ∂g/∂x_i), so

    E[f · Lg] = E[f · Δg] - Σ_i E[f · x_i · ∂g/∂x_i].

  By `gaussianIBP_poly` applied to f · ∂g/∂x_i,
    E[x_i · (f · ∂g/∂x_i)] = E[∂/∂x_i(f · ∂g/∂x_i)] = E[∂f/∂x_i · ∂g/∂x_i + f · ∂²g/∂x_i²].

  Summing over i, E[f · ⟨x, ∇g⟩] = E[⟨∇f, ∇g⟩ + f · Δg], and therefore
    E[f · Lg] = E[f · Δg] - E[⟨∇f, ∇g⟩ + f · Δg] = -E[⟨∇f, ∇g⟩].
  -/
  intro γn
  obtain ⟨Cf, mf, hCf_pos, hmf_nn, hCf⟩ := hf_growth
  obtain ⟨Cg, mg, hCg_pos, hmg_nn, hCg⟩ := hg_growth
  obtain ⟨Cf', mf', hCf'_pos, hmf'_nn, hCf'⟩ := hf_grad_growth
  obtain ⟨Cg_grad, mg_grad, hCg_grad_pos, hmg_grad_nn, hCg_grad⟩ := hg_grad_growth
  obtain ⟨Cg', mg', hCg'_pos, hmg'_nn, hCg'⟩ := hg_hess_growth

  -- Expand the generator
  simp only [ouGenerator]

  -- f · Σ_i (∂²g/∂x_i² - x_i ∂g/∂x_i) = Σ_i (f ∂²g/∂x_i² - f x_i ∂g/∂x_i)
  conv_lhs => arg 2; ext x; rw [Finset.mul_sum]; arg 2; ext i; rw [mul_sub]

  -- Integrability of the terms
  have h_int_f_hess : ∀ i, MeasureTheory.Integrable
      (fun x => f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) γn := fun i =>
    integrable_f_mul_hess hf_diff hg_diff hCf_pos hmf_nn hCg'_pos hmg'_nn hCf hCg' i

  have h_int_f_x_grad : ∀ i, MeasureTheory.Integrable
      (fun x => f x * (x i * gradient' g x i)) γn := fun i =>
    integrable_f_mul_x_mul_grad hf_diff hg_diff hCf_pos hmf_nn hCg_grad_pos hmg_grad_nn hCf hCg_grad i

  have h_int_grad_prod : ∀ i, MeasureTheory.Integrable
      (fun x => gradient' f x i * gradient' g x i) γn := fun i =>
    integrable_grad_prod hf_diff hg_diff hCf'_pos hmf'_nn hCg_grad_pos hmg_grad_nn hCf' hCg_grad i

  -- Hypotheses for `gaussianIBP_poly` applied to h(x) = f(x) ∂g/∂x_i(x)

  have hg_grad_diff : ∀ i, Differentiable ℝ (fun x => gradient' g x i) :=
    fun i => differentiable_gradient' g hg_diff i

  have h_fg_diff : ∀ i, Differentiable ℝ (fun x => f x * gradient' g x i) := fun i =>
    (hf_diff.differentiable (by norm_num)).mul (hg_grad_diff i)

  have h_fg_growth : ∀ i, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖f z * gradient' g z i‖ ≤ C * (1 + ‖z‖^m) := fun i =>
    mul_gradient'_polynomial_growth hg_diff hCf_pos hmf_nn hCg_grad_pos hmg_grad_nn hCf hCg_grad i

  have h_fg_grad_growth : ∀ i, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖fderiv ℝ (fun x => f x * gradient' g x i) z‖ ≤ C * (1 + ‖z‖^m) := fun i =>
    fderiv_mul_gradient'_polynomial_growth hf_diff hg_diff
      hCf_pos hmf_nn hCf'_pos hmf'_nn hCg_grad_pos hmg_grad_nn hCg'_pos hmg'_nn
      hCf hCf' hCg_grad hCg' i

  have h_ibp : ∀ i : Fin n,
      ∫ x, x i * (f x * gradient' g x i) ∂γn =
      ∫ x, gradient' (fun z => f z * gradient' g z i) x i ∂γn := fun i =>
    gaussianIBP_poly (fun x => f x * gradient' g x i) i (h_fg_diff i) (h_fg_growth i) (h_fg_grad_growth i)

  -- Product rule: ∂_i (f ∂_i g) = ∂_i f ∂_i g + f ∂²g/∂x_i²
  have h_product_rule : ∀ i x,
      gradient' (fun z => f z * gradient' g z i) x i =
      gradient' f x i * gradient' g x i +
      f x * iteratedFDeriv ℝ 2 g x ![(Pi.single i 1 : Fin n → ℝ), (Pi.single i 1 : Fin n → ℝ)] :=
    fun i x => gradient'_mul_gradient' f g hf_diff hg_diff x i

  -- Exchange sum and integral, and split each term

  rw [MeasureTheory.integral_finsetSum Finset.univ]
  swap
  · intro i _
    exact (h_int_f_hess i).sub (h_int_f_x_grad i)

  have h_split : ∀ i,
      ∫ x, (f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] -
            f x * (x i * gradient' g x i)) ∂γn =
      ∫ x, f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] ∂γn -
      ∫ x, f x * (x i * gradient' g x i) ∂γn := fun i =>
    MeasureTheory.integral_sub (h_int_f_hess i) (h_int_f_x_grad i)

  simp_rw [h_split]

  -- Integration by parts: ∫ f x_i ∂_i g = ∫ (∂_i f ∂_i g + f ∂²g/∂x_i²)

  have h_ibp_rewrite : ∀ i,
      ∫ x, f x * (x i * gradient' g x i) ∂γn =
      ∫ x, (gradient' f x i * gradient' g x i +
            f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) ∂γn := fun i => by
    calc ∫ x, f x * (x i * gradient' g x i) ∂γn
        = ∫ x, x i * (f x * gradient' g x i) ∂γn := by congr 1; funext x; ring
      _ = ∫ x, gradient' (fun z => f z * gradient' g z i) x i ∂γn := h_ibp i
      _ = ∫ x, (gradient' f x i * gradient' g x i +
                f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) ∂γn := by
          congr 1; funext x; exact h_product_rule i x

  simp_rw [h_ibp_rewrite]

  have h_int_hess : ∀ i, MeasureTheory.Integrable
      (fun x => f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) γn := h_int_f_hess

  have h_split2 : ∀ i,
      ∫ x, (gradient' f x i * gradient' g x i +
            f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]) ∂γn =
      ∫ x, gradient' f x i * gradient' g x i ∂γn +
      ∫ x, f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] ∂γn := fun i =>
    MeasureTheory.integral_add (h_int_grad_prod i) (h_int_hess i)

  simp_rw [h_split2]

  -- ∫ f ∂²g/∂x_i² - (∫ ∂_i f ∂_i g + ∫ f ∂²g/∂x_i²) = -∫ ∂_i f ∂_i g
  have h_cancel : ∀ i,
      ∫ x, f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] ∂γn -
      (∫ x, gradient' f x i * gradient' g x i ∂γn +
       ∫ x, f x * iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] ∂γn) =
      -∫ x, gradient' f x i * gradient' g x i ∂γn := fun i => by ring

  simp_rw [h_cancel]

  rw [Finset.sum_neg_distrib]

  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => h_int_grad_prod i)]



end Gaussian
