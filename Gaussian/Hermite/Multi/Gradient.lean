import Gaussian.Measure.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Hermite.Derivative
import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.Index

namespace Gaussian
open Polynomial Gaussian Gaussian.Hermite

/-! # Partial derivatives of multivariate Hermite polynomials

The partial derivative of `H_α(x) = ∏ⱼ h_{αⱼ}(xⱼ)` in coordinate `i` is `αᵢ · H_{α - eᵢ}`, by the
univariate identity `h_m' = m h_{m-1}`. -/

/-- Derivative formula `∂ᵢ H_α = αᵢ · H_{α - eᵢ}` for the unnormalized multivariate Hermite
polynomials, with `∂ᵢ` the coordinate partial derivative `gradient' · x i`. (For the normalized
polynomials the factor is `√αᵢ`.) -/
theorem gradient_hermiteMulti (α : Fin n → ℕ) (i : Fin n) (x : Fin n → ℝ) :
    gradient' (hermiteMulti α) x i = (α i : ℝ) * hermiteMulti (subUnit α i) x := by
  simp only [gradient', Function.comp_def]
  -- Factor out product into: h_{αᵢ}(t) * ∏_{j≠i} h_{αⱼ}(xⱼ)
  set C := ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (α j)) with hC_def
  have h_comp_eq : (fun t => hermiteMulti α (Function.update x i t)) =
      (fun t => aeval t (hermite (α i)) * C) := by
    funext t
    simp only [hermiteMulti]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval (Function.update x i t j) (hermite (α j)))
        (Finset.mem_univ i)]
    congr 1
    · simp only [Function.update_self]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_erase, ne_eq] at hj
      rw [Function.update_of_ne hj.1]
  rw [h_comp_eq]
  -- fderiv of (t ↦ h_{αᵢ}(t) * C) = C • fderiv(h_{αᵢ})
  have hdiff : DifferentiableAt ℝ (fun t => aeval t (hermite (α i))) (x i) :=
    (differentiable_aeval_hermite (α i)).differentiableAt
  rw [fderiv_mul_const hdiff C]
  simp only [smul_apply, smul_eq_mul]
  -- fderiv of aeval · (hermite n) at y applied to 1 = deriv at y = n * h_{n-1}(y)
  rw [fderiv_apply_one_eq_deriv]
  rw [congrFun (deriv_aeval_hermite (α i)) (x i)]
  simp only [hermiteMulti, subUnit]
  have h_prod_eq : ∏ j : Fin n, aeval (x j) (hermite (if i = j then α j - 1 else α j)) =
      aeval (x i) (hermite (α i - 1)) * C := by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j => aeval (x j) (hermite (if i = j then α j - 1 else α j)))
        (Finset.mem_univ i)]
    congr 1
    · simp only [↓reduceIte]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_erase, ne_eq] at hj
      simp only [ne_comm.mp hj.1, ↓reduceIte]
  rw [h_prod_eq]
  ring
end Gaussian
