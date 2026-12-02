import Gaussian.OU.Differentiation.Block

/-!
# Chain rule for the coordinate gradient

For differentiable `φ : ℝ → ℝ` and `C¹` `g`, `∂ᵢ(φ ∘ g) = φ'(g) · ∂ᵢg` for the coordinate
gradient `gradient'`.
-/

namespace Gaussian

/-- First-order chain rule for coordinate gradients: if `φ` is differentiable and `g` is `C¹`,
then `∂ᵢ(φ ∘ g)(x) = φ'(g x) * ∂ᵢg(x)`. -/
lemma gradient_comp_scalar {n : ℕ} (φ : ℝ → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hφ : Differentiable ℝ φ) (hg : ContDiff ℝ 1 g)
    (x : Fin n → ℝ) (i : Fin n) :
    gradient' (φ ∘ g) x i = deriv φ (g x) * gradient' g x i := by
  have hg_diff : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hφ_diff : DifferentiableAt ℝ φ (g x) := hφ (g x)
  rw [gradient_eq_fderiv i (hφ_diff.comp x hg_diff), gradient_eq_fderiv i hg_diff]
  rw [fderiv_comp x hφ_diff hg_diff]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_eq_deriv_mul (𝕜 := ℝ)]

end Gaussian
