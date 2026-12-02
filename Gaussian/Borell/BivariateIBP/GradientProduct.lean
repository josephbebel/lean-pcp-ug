import Gaussian.Calculus.Gradient.Bridge

/-!
# Product rule for `f · ∂ᵢg`

The `i`-th partial derivative of `f · ∂ᵢg` is `∂ᵢf · ∂ᵢg + f · ∂ᵢᵢg`, used in the
integration by parts for the Ornstein–Uhlenbeck generator.
-/

open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-- Product rule for f * (∂g/∂xᵢ): the i-th partial derivative involves
    gradients and the Hessian diagonal.

    ∂ᵢ(f · ∂ᵢg) = (∂ᵢf) · (∂ᵢg) + f · (∂ᵢᵢg)

    This combines `gradient'_mul` with `gradient'_gradient'_eq_iteratedFDeriv_diag`. -/
lemma gradient'_mul_gradient' (f g : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g) (x : Fin n → ℝ) (i : Fin n) :
    gradient' (fun z => f z * gradient' g z i) x i =
    gradient' f x i * gradient' g x i +
    f x * iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single i 1] := by
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hg_i_diff : DifferentiableAt ℝ (fun z => gradient' g z i) x :=
    differentiable_gradient' g hg i x
  have h_eq : (fun z => f z * gradient' g z i) = (f * fun z => gradient' g z i) := rfl
  rw [h_eq, gradient'_mul f _ x hf_diff hg_i_diff i]
  congr 1
  congr 1
  exact gradient'_gradient'_eq_iteratedFDeriv_diag g hg x i

end Gaussian
