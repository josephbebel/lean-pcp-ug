import Gaussian.Calculus.Gradient.Basic
import Gaussian.OU.Differentiation.Block
import Gaussian.Borell.BivariateIBP.AffineFDeriv
import Gaussian.Borell.BivariateIBP.FDerivUncurry
open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-!
# Chain rule for an affine composition

When F : E × E → ℝ is composed with the affine pairing map x ↦ (x, ρ • x + c),
the fderiv decomposes as the sum of partial derivatives weighted by the affine coefficients:
`∇ₓ F(x, ρx + σz) = ∂F/∂x + ρ ∂F/∂y`. This is the chain rule used in the correlated-pair
integration by parts `gaussianIBP_conditional_bivariate`.
-/

/-- Chain rule for fderiv of F(x', ρ • x' + c).

For F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ jointly differentiable, the fderiv of the
composition with the affine pairing map x' ↦ (x', ρ • x' + c) decomposes as:
  fderiv (x' ↦ F(x', ρ • x' + c)) x = ∂F/∂x(x, y₀) + ρ • ∂F/∂y(x, y₀)
where y₀ = ρ • x + c. -/
lemma fderiv_affine_composition (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ)
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2)) :
    let y₀ := ρ • x + c
    fderiv ℝ (fun x' => F x' (ρ • x' + c)) x =
    fderiv ℝ (fun x' => F x' y₀) x + ρ • fderiv ℝ (fun y => F x y) y₀ := by
  intro y₀
  -- The affine map ψ(x') = ρ • x' + c
  let ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x' => ρ • x' + c
  -- ψ is differentiable (affine)
  have hψ_diff : Differentiable ℝ ψ := differentiable_smul_add_const ρ c
  -- The pair (x', ψ(x')) is differentiable
  have hΦ_diff : Differentiable ℝ (fun x' => (x', ψ x')) :=
    Differentiable.prodMk differentiable_id hψ_diff
  -- fderiv of Φ = (id, ψ)
  have hΦ_fderiv : fderiv ℝ (fun x' => (x', ψ x')) x =
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
    fderiv_prodMk_id_affine ρ c x
  -- By the chain rule: fderiv(uncurry F ∘ Φ) = fderiv(uncurry F) ∘ fderiv Φ
  have hF_joint_at : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) (x, ψ x) :=
    hF_joint.differentiableAt
  have hΦ_at : DifferentiableAt ℝ (fun x' => (x', ψ x')) x := hΦ_diff.differentiableAt
  rw [show (fun x' => F x' (ψ x')) = (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) ∘ (fun x' => (x', ψ x')) by rfl]
  rw [fderiv_comp x hF_joint_at hΦ_at, hΦ_fderiv]
  -- The fderiv of uncurried F decomposes into partial derivatives
  have h_uncurry_fderiv : fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) (x, ψ x) =
      (fderiv ℝ (fun x' => F x' (ψ x)) x).comp (ContinuousLinearMap.fst ℝ _ _) +
      (fderiv ℝ (fun y => F x y) (ψ x)).comp (ContinuousLinearMap.snd ℝ _ _) :=
    fderiv_uncurry_eq_partials hF_joint.differentiableAt
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
             ContinuousLinearMap.id_apply, add_apply,
             smul_apply, smul_eq_mul]
  rw [h_uncurry_fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
             ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  -- ψ x = y₀ by definition
  have hψx_eq_y₀ : ψ x = y₀ := rfl
  simp only [hψx_eq_y₀, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- `fderiv_affine_composition` with the affine map written pointwise,
`x' ↦ (j ↦ ρ * x' j + c j)`. -/
lemma fderiv_pointwise_affine_composition (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ)
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2)) :
    let y₀ := fun j => ρ * x j + c j
    fderiv ℝ (fun x' => F x' (fun j => ρ * x' j + c j)) x =
    fderiv ℝ (fun x' => F x' y₀) x + ρ • fderiv ℝ (fun y => F x y) y₀ := by
  intro y₀
  have heq_fun : (fun x' : Fin n → ℝ => F x' (fun j => ρ * x' j + c j)) =
                 (fun x' => F x' (ρ • x' + c)) := by
    ext x'; congr 1
  have heq_y₀ : y₀ = ρ • x + c := by ext j; rfl
  rw [heq_fun, heq_y₀]
  exact fderiv_affine_composition F ρ c x hF_joint

/-- Chain rule for gradient of F(x', ρx' + σz) with respect to x'.

When F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ is jointly differentiable,
and we compose with the affine map x' ↦ (x', ρx' + σz), the gradient decomposes as:
  gradient (x' ↦ F(x', ρx' + σz)) x i = ∂F/∂x_i(x, y₀) + ρ · ∂F/∂y_i(x, y₀)
where y₀ = ρx + σz. -/
lemma gradient_affine_composition {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (ρ σ : ℝ) (x z : Fin n → ℝ) (i : Fin n)
    (hF_diff_x : ∀ y, Differentiable ℝ (fun x => F x y))
    (hF_diff_y : ∀ x, Differentiable ℝ (fun y => F x y))
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2)) :
    let y₀ := fun j => ρ * x j + σ * z j
    gradient' (fun x' => F x' (fun j => ρ * x' j + σ * z j)) x i =
    gradient' (fun x' => F x' y₀) x i + ρ * gradient' (fun y => F x y) y₀ i := by
  intro y₀
  let c : Fin n → ℝ := fun j => σ * z j
  have heq_goal : (fun x' : Fin n → ℝ => F x' (fun j => ρ * x' j + σ * z j)) =
                  (fun x' => F x' (ρ • x' + c)) := by ext x'; congr 1
  have heq_y₀ : y₀ = ρ • x + c := rfl
  rw [heq_goal, heq_y₀]
  have hF_x_diff : DifferentiableAt ℝ (fun x' => F x' (ρ • x + c)) x := (hF_diff_x _).differentiableAt
  have hF_y_diff : DifferentiableAt ℝ (fun y => F x y) (ρ • x + c) := (hF_diff_y x).differentiableAt
  -- The composition is differentiable
  have h_comp_diff : DifferentiableAt ℝ (fun x' => F x' (ρ • x' + c)) x := by
    have hψ_diff : Differentiable ℝ (fun x' : Fin n → ℝ => ρ • x' + c) := differentiable_smul_add_const ρ c
    have hΦ_diff : Differentiable ℝ (fun x' => (x', ρ • x' + c)) := Differentiable.prodMk differentiable_id hψ_diff
    exact hF_joint.differentiableAt.comp x hΦ_diff.differentiableAt
  -- The fderiv decomposes as sum of partial derivatives
  have h_fderiv_decomp := fderiv_affine_composition F ρ c x hF_joint
  rw [gradient_eq_fderiv i hF_x_diff, gradient_eq_fderiv i hF_y_diff,
      gradient_eq_fderiv i h_comp_diff, h_fderiv_decomp]
  simp only [add_apply, smul_apply, smul_eq_mul]

end Gaussian
