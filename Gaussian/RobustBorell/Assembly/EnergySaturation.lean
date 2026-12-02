import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.Section6.GradientVariance

/-!
# Gradient energy bound from the pointwise Lipschitz bound

For `v_t = Φ⁻¹ ∘ P_t f` and `k_t(t) = (e^{2t} - 1)^{-1/2}` as in Mossel–Neeman, *Robust
optimality of Gaussian noise stability*, this file proves `E[‖∇v_t‖₂²] ≤ k_t(t)²`, an immediate
consequence of the pointwise bound `‖∇v_t(x)‖₂ ≤ k_t(t)`. Mossel–Neeman do not use a two-sided
estimate `‖E[∇v_t]‖₂ ≈ k_t(t)` derived from near-optimality; they relate the times through a
time-reversal argument instead.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- For a `C²` function `f` with values in `[0,1]`, polynomially growing gradient, and `P_t f`
with values in `(0,1)`, `E[‖∇v_t‖₂²] ≤ k_t(t)²` for `t > 0`. The proof integrates the pointwise
bound `HalfspaceFirstMoment.sum_sq_gradient_v_t_le_k_t_sq`.
-/
lemma expectedGradientSqNorm_le_k_t_sq
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (t : ℝ) (ht : 0 < t)
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1) :
    expectedGradientSqNorm (n := n) (v_t t f) ≤ (k_t t)^2 := by
  unfold expectedGradientSqNorm
  have h_ptwise : ∀ x, ∑ i : Fin n, (gradient' (v_t t f) x i)^2 ≤ (k_t t)^2 := by
    intro x
    have := HalfspaceFirstMoment.sum_sq_gradient_v_t_le_k_t_sq (n := n) t ht f
      hf_smooth (fun y => ⟨(hf_range y).1, (hf_range y).2⟩) hf_grad_growth hf_interior x
    simpa [sq] using this
  have h_le : ∫ x, ∑ i : Fin n, (gradient' (v_t t f) x i)^2 ∂(gaussianPi n) ≤
      ∫ _x, (k_t t)^2 ∂(gaussianPi n) := by
    apply MeasureTheory.integral_mono_of_nonneg
    · filter_upwards with x
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · exact MeasureTheory.integrable_const _
    · filter_upwards with x
      exact h_ptwise x
  haveI : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := inferInstance
  simp only [MeasureTheory.integral_const, smul_eq_mul] at h_le
  simpa using h_le

end

end Gaussian.RobustBorell
