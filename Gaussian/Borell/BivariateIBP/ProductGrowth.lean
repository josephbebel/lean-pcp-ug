import Gaussian.Calculus.Gradient.Bridge
import Gaussian.Borell.BivariateIBP.Arithmetic

/-!
# Polynomial growth of `f · ∂ᵢg`

If `f` and `∇g` have polynomial growth, so does `x ↦ f x * gradient' g x i`.
-/

open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-- For `C²` `g` with `‖fderiv g z‖ ≤ Cg_grad (1 + ‖z‖^mg_grad)` and `‖f z‖ ≤ Cf (1 + ‖z‖^mf)`,
there exist `C > 0`, `m ≥ 0` with `‖f z * gradient' g z i‖ ≤ C (1 + ‖z‖^m)` for all `z`. -/
lemma mul_gradient'_polynomial_growth
    {f g : (Fin n → ℝ) → ℝ}
    (hg_diff : ContDiff ℝ 2 g)
    {Cf mf Cg_grad mg_grad : ℝ}
    (hCf_pos : 0 < Cf) (hmf_nn : 0 ≤ mf)
    (hCg_grad_pos : 0 < Cg_grad) (hmg_grad_nn : 0 ≤ mg_grad)
    (hf_bound : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖^mf))
    (hg_grad_bound : ∀ z, ‖fderiv ℝ g z‖ ≤ Cg_grad * (1 + ‖z‖^mg_grad))
    (i : Fin n) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖f z * gradient' g z i‖ ≤ C * (1 + ‖z‖^m) := by
  -- Uses `(1 + x^a)(1 + x^b) ≤ 4(1 + x^(a+b))` for `x ≥ 0`
  refine ⟨4 * Cf * Cg_grad, mf + mg_grad, by positivity, by positivity, fun z => ?_⟩

  -- `|∂ᵢg| ≤ ‖fderiv g‖`
  have h_grad_bound : ‖gradient' g z i‖ ≤ ‖fderiv ℝ g z‖ := by
    have h_diff_g : DifferentiableAt ℝ g z :=
      (hg_diff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
    exact norm_gradient'_le_norm_fderiv g z h_diff_g i

  have h_nonneg_f : 0 ≤ Cf * (1 + ‖z‖^mf) := by
    apply mul_nonneg (le_of_lt hCf_pos)
    exact nonneg_one_add (Real.rpow_nonneg (norm_nonneg z) mf)

  calc ‖f z * gradient' g z i‖
      = ‖f z‖ * ‖gradient' g z i‖ := norm_mul (f z) (gradient' g z i)
    _ ≤ ‖f z‖ * ‖fderiv ℝ g z‖ := by
        apply mul_le_mul_of_nonneg_left h_grad_bound (norm_nonneg _)
    _ ≤ (Cf * (1 + ‖z‖^mf)) * (Cg_grad * (1 + ‖z‖^mg_grad)) := by
        apply mul_le_mul (hf_bound z) (hg_grad_bound z) (norm_nonneg _) h_nonneg_f
    _ = Cf * Cg_grad * ((1 + ‖z‖^mf) * (1 + ‖z‖^mg_grad)) := by ring
    _ ≤ Cf * Cg_grad * (4 * (1 + ‖z‖^(mf + mg_grad))) := by
        apply mul_le_mul_of_nonneg_left (polyGrowthProductExponentSumBoundNorm hmf_nn hmg_grad_nn z)
          (by positivity)
    _ = 4 * Cf * Cg_grad * (1 + ‖z‖^(mf + mg_grad)) := by ring

end Gaussian
