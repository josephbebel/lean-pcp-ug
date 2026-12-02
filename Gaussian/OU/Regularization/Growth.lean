import Gaussian.OU.Regularization.Perturb
import Gaussian.OU.Smoothness.GradGrowth
import Gaussian.OU.Smoothness.HessGrowth
import Gaussian.OU.Smoothness.ThirdGrowth

/-!
# Smoothness and growth of the regularization

For measurable bounded `f` and `t > 0`, the regularization
`regularize ε t f = P_t (ε + (1-2ε) f)` is `C³`, and its first, second and third partial
derivatives grow at most polynomially. These follow from the corresponding results for the
Ornstein–Uhlenbeck semigroup applied to the bounded measurable function `epsPerturb ε f`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-! ## Smoothness and growth for the regularized function -/

/-- For measurable bounded `f` and `t > 0`, `regularize ε t f` is of class `C³`. -/
lemma regularize_contDiff
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    {ε t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 3 (regularize (n := n) ε t f) := by
  -- regularize ε t f = ornsteinUhlenbeck' n t (epsPerturb ε f)
  -- Apply ornsteinUhlenbeck'_contDiff_of_bdd to the bounded measurable epsPerturb ε f
  unfold regularize
  rcases epsPerturb_measurable_bdd ε hf_meas hf_bdd with ⟨heps_meas, heps_bdd⟩
  exact ornsteinUhlenbeck'_contDiff_of_bdd ht 3 le_rfl heps_meas heps_bdd

/-- For measurable bounded `f` and `t > 0`, the gradient of `regularize ε t f` grows at most
polynomially: `‖∂ᵢ (regularize ε t f) y‖ ≤ C * (1 + ‖y‖^m)` for some `C > 0`, `m ≥ 0`. -/
lemma regularize_grad_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    {ε t : ℝ} (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i y, ‖gradient' (regularize (n := n) ε t f) y i‖ ≤ C * (1 + ‖y‖^m) := by
  unfold regularize
  rcases epsPerturb_measurable_bdd ε hf_meas hf_bdd with ⟨heps_meas, heps_bdd⟩
  simpa using
    (ornsteinUhlenbeck'_grad_growth_of_bdd (n := n) (t := t) ht heps_meas heps_bdd)

/-- For measurable bounded `f` and `t > 0`, the Hessian entries of `regularize ε t f` grow at
most polynomially. -/
lemma regularize_hess_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    {ε t : ℝ} (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' (regularize (n := n) ε t f) · i) y j‖ ≤ C * (1 + ‖y‖^m) := by
  unfold regularize
  rcases epsPerturb_measurable_bdd ε hf_meas hf_bdd with ⟨heps_meas, heps_bdd⟩
  simpa using
    (ornsteinUhlenbeck'_hess_growth_of_bdd (n := n) (t := t) ht heps_meas heps_bdd)

/-- For measurable bounded `f` and `t > 0`, the third partial derivatives of `regularize ε t f`
grow at most polynomially. -/
lemma regularize_third_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    {ε t : ℝ} (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' (regularize (n := n) ε t f) · i) · j) y k‖ ≤
        C * (1 + ‖y‖^m) := by
  unfold regularize
  rcases epsPerturb_measurable_bdd ε hf_meas hf_bdd with ⟨heps_meas, heps_bdd⟩
  simpa using
    (ornsteinUhlenbeck'_third_growth_of_bdd (n := n) (t := t) ht heps_meas heps_bdd)

end Regularization

end
end Gaussian
