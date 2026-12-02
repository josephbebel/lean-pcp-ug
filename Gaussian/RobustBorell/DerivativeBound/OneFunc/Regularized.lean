import Gaussian.RobustBorell.DerivativeBound.OneFunc.Core
import Gaussian.Measure.Variance
import Gaussian.OU.Regularization.Main

/-!
# One-function derivative lower bound for regularized functions

`derivative_lower_bound_1_func` applied to the regularization `regularize ε t_reg f` of a
measurable `[0,1]`-valued `f`, which is smooth and uniformly interior, so that only the weight and
`MemLp` hypotheses remain.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- `derivative_lower_bound_1_func` for `f_reg = regularize ε t_reg f`, where `f` is measurable and
`[0,1]`-valued, `0 < ε < 1/2` and `t_reg > 0`: the smoothness, interior and growth hypotheses
hold for `f_reg`, and the weight and `MemLp` hypotheses are taken for `f_reg`. -/
theorem derivative_lower_bound_1_func_regularize
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ρ : ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε t_reg : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 2 : ℝ)) (ht_reg : 0 < t_reg)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (h_weight :
      let f_reg := Gaussian.Regularization.regularize (n := n) ε t_reg f
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f_reg x) (v_t t f_reg y) ρ))) ^
        (-(1 - r) / r) ≥ (c * gaussianVariance' n f_reg) ^ ((1 + k_t t) ^ 2))
    (h_memlp_f :
      let f_reg := Gaussian.Regularization.regularize (n := n) ε t_reg f
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f_reg (fun i => (xy i).1)) (v_t t f_reg (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f_reg) (fun i => (xy i).1) i -
                  gradient' (v_t t f_reg) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_memlp_g :
      let f_reg := Gaussian.Regularization.regularize (n := n) ε t_reg f
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f_reg (fun i => (xy i).1)) (v_t t f_reg (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    let f_reg := Gaussian.Regularization.regularize (n := n) ε t_reg f
    deriv (fun s => R_t s f_reg f_reg ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * (c * gaussianVariance' n f_reg)^((1 + k_t t)^2) *
      (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f_reg) x i - gradient' (v_t t f_reg) y i) ^ 2) ^ r)) ^ (1/r) := by
  classical
  set f_reg := Gaussian.Regularization.regularize (n := n) ε t_reg f with hf_reg_def
  have hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
    refine ⟨1, fun x => ?_⟩
    have hx := h_range x
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hε_half : ε ≤ (1 / 2 : ℝ) := le_of_lt hε_lt
  have hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε := by
    simpa [hf_reg_def] using
      Gaussian.Regularization.regularize_uniform_interior hf_meas h_range ⟨hε, hε_lt⟩
  have hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1 := by
    intro x
    have hx := hf_reg_interior x
    constructor
    · exact le_trans (le_of_lt hε) hx.1
    · have : 1 - ε ≤ (1 : ℝ) := by linarith [le_of_lt hε]
      exact le_trans hx.2 this
  have hf_reg_smooth : ContDiff ℝ 3 f_reg := by
    simpa [hf_reg_def] using
      Gaussian.Regularization.regularize_contDiff (n := n) (f := f) hf_meas hf_bdd ht_reg
  have hf_reg_meas : Measurable f_reg := hf_reg_smooth.continuous.measurable
  have hf_reg_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using
      Gaussian.Regularization.regularize_grad_growth (n := n) (f := f) hf_meas hf_bdd ht_reg
  have hf_reg_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using
      Gaussian.Regularization.regularize_hess_growth (n := n) (f := f) hf_meas hf_bdd ht_reg
  have hf_reg_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [hf_reg_def] using
      Gaussian.Regularization.regularize_third_growth (n := n) (f := f) hf_meas hf_bdd ht_reg
  have h_weight' :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f_reg x) (v_t t f_reg y) ρ))) ^
        (-(1 - r) / r) ≥ (c * gaussianVariance' n f_reg) ^ ((1 + k_t t) ^ 2) := by
    simpa [hf_reg_def] using h_weight
  have h_memlp_f' :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f_reg (fun i => (xy i).1)) (v_t t f_reg (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f_reg) (fun i => (xy i).1) i -
                  gradient' (v_t t f_reg) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    simpa [hf_reg_def] using h_memlp_f
  have h_memlp_g' :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f_reg (fun i => (xy i).1)) (v_t t f_reg (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    simpa [hf_reg_def] using h_memlp_g
  simpa [hf_reg_def] using
    derivative_lower_bound_1_func (n := n) (f := f_reg) (t := t) (ρ := ρ)
      hf_reg_range ε hε hε_half hf_reg_interior hf_reg_meas hf_reg_smooth
      hf_reg_grad_growth hf_reg_hess_growth hf_reg_third_growth hρ ht r hr0 hr1
      h_weight' h_memlp_f' h_memlp_g'

end Gaussian.RobustBorell
