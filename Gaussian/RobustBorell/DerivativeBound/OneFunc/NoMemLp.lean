import Gaussian.RobustBorell.DerivativeBound.OneFunc.Core
import Gaussian.RobustBorell.Vt.MemLp
import Gaussian.RobustBorell.Vt.MemLpG

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory
open Classical

noncomputable section

/-!
# One-function derivative lower bound without the `MemLp` hypotheses

`Gaussian.RobustBorell.derivative_lower_bound_1_func` takes two `MemLp` hypotheses from the
reverse-Hölder step. For smooth `f` with values in `[ε, 1 - ε]` they can be proved:

* `h_memlp_f` holds because the reverse-Hölder integrand is uniformly bounded, by the pointwise
  gradient bound `|∂ᵢ v_t| ≤ k_t(t)` (`memLp_reverseHolder_f_of_v_t`);
* `h_memlp_g` follows from integrability of `exp(β Q)` with `β = r/(1-r)`, either under the
  smallness condition `(2β/(1-ρ)) k_t(t)² < 1` (`memLp_reverseHolder_g_of_v_t`) or from that
  integrability supplied directly
  (`memLp_reverseHolder_g_of_v_t_of_integrable_exp_mul_quadraticFormQ`).

The file proves the derivative lower bound in both forms.
-/

variable {n : ℕ}

/-- The derivative lower bound `derivative_lower_bound_1_func` with the `MemLp` hypotheses
replaced by the smallness condition `(2(r/(1-r))/(1-ρ)) k_t(t)² < 1`. -/
lemma derivative_lower_bound_1_func_discharge_memLp
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ρ : ℝ)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- Weight input (as in `Gaussian.RobustBorell.derivative_lower_bound_1_func`).
    (h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2))
    -- Smallness condition for `memLp_reverseHolder_g_of_v_t`.
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * (k_t t) ^ 2 < 1) :
    deriv (fun s => R_t s f f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * (c * gaussianVariance' n f)^((1 + k_t t)^2) *
      (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by
  have hf_bound : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(h_range x).1, (h_range x).2⟩
  have hf_interior_f : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_uniform_interior x
    constructor
    · exact lt_of_lt_of_le hε hx.1
    · have : f x ≤ 1 - ε := hx.2
      have : f x < 1 := lt_of_le_of_lt this (by linarith)
      exact this

  -- `P_t f` takes values in `(0,1)`.
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · -- `0 < P_t f`
      refine ornsteinUhlenbeck'_pos (n := n) (t := t) (f := f) (x := x)
        (hf_pos := fun y => (hf_interior_f y).1) (hf_bdd := fun y => (h_range y).2) hf_meas
    · -- `P_t f < 1`
      refine ornsteinUhlenbeck'_lt_one (n := n) (t := t) (f := f) (x := x)
        (hf_lt := fun y => (hf_interior_f y).2) (hf_nonneg := fun y => (h_range y).1) hf_meas

  have hf_smooth2 : ContDiff ℝ 2 f := by
    simpa using hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

  have h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) :=
    memLp_reverseHolder_f_of_v_t (n := n)
      (f := f) (t := t) ht (ρ := ρ) hρ (r := r) hr0
      (hf_meas := hf_meas) (hf_smooth := hf_smooth2) (hf_bound := hf_bound)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := fun x => hf_interior_f x)

  have h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) :=
    memLp_reverseHolder_g_of_v_t (n := n)
      (f := f) (t := t) ht (ρ := ρ) hρ (r := r) hr0 hr1
      (hf_meas := hf_meas) (hf_smooth := hf_smooth2) (hf_bound := hf_bound)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := fun x => hPt_interior x)
      hlam

  exact
    derivative_lower_bound_1_func (n := n) (f := f) (t := t) (ρ := ρ)
      (h_range := h_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) (hf_meas := hf_meas)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_hess_growth := hf_hess_growth) (hf_third_growth := hf_third_growth)
      (hρ := hρ) (ht := ht) (r := r) (hr0 := hr0) (hr1 := hr1)
      (h_weight := h_weight) (h_memlp_f := h_memlp_f) (h_memlp_g := h_memlp_g)

/-!
## Variant: `h_memlp_g` from integrability of `exp(βQ)`

Here integrability of `exp(βQ)`, `β = r/(1-r)`, is a hypothesis in place of the smallness
condition `(2β/(1-ρ)) k_t(t)² < 1`. In Section 6 of the paper this integrability comes from the
Hölder factorization used to bound `E_ρ[exp(βQ)]`, under the weaker condition
`(4β/(1+ρ)) k_t(t)² < 1`.
-/

/-- The derivative lower bound `derivative_lower_bound_1_func` with the `MemLp` hypotheses
replaced by integrability of `exp((r/(1-r)) Q(v_t(X), v_t(Y); ρ))` under the correlated Gaussian
measure. -/
lemma derivative_lower_bound_1_func_discharge_memLp_of_integrable_exp_mul_quadraticFormQ
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ρ : ℝ)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2))
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    deriv (fun s => R_t s f f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * (c * gaussianVariance' n f)^((1 + k_t t)^2) *
      (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by
  have hf_bound : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(h_range x).1, (h_range x).2⟩
  have hf_interior_f : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_uniform_interior x
    constructor
    · exact lt_of_lt_of_le hε hx.1
    · have : f x ≤ 1 - ε := hx.2
      exact lt_of_le_of_lt this (by linarith [hε])

  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · refine ornsteinUhlenbeck'_pos (n := n) (t := t) (f := f) (x := x)
        (hf_pos := fun y => (hf_interior_f y).1) (hf_bdd := fun y => (h_range y).2) hf_meas
    · refine ornsteinUhlenbeck'_lt_one (n := n) (t := t) (f := f) (x := x)
        (hf_lt := fun y => (hf_interior_f y).2) (hf_nonneg := fun y => (h_range y).1) hf_meas

  have hf_smooth2 : ContDiff ℝ 2 f := by
    simpa using hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

  have h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) :=
    memLp_reverseHolder_f_of_v_t (n := n)
      (f := f) (t := t) ht (ρ := ρ) hρ (r := r) hr0
      (hf_meas := hf_meas) (hf_smooth := hf_smooth2) (hf_bound := hf_bound)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := fun x => hf_interior_f x)

  have h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) :=
    memLp_reverseHolder_g_of_v_t_of_integrable_exp_mul_quadraticFormQ (n := n)
      (f := f) (t := t) (ρ := ρ) (r := r) hr0 hr1 (hf_meas := hf_meas)
      (hExp_int := by simpa using h_int)

  exact
    derivative_lower_bound_1_func (n := n) (f := f) (t := t) (ρ := ρ)
      (h_range := h_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior) (hf_meas := hf_meas)
      (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)
      (hf_hess_growth := hf_hess_growth) (hf_third_growth := hf_third_growth)
      (hρ := hρ) (ht := ht) (r := r) (hr0 := hr0) (hr1 := hr1)
      (h_weight := h_weight) (h_memlp_f := h_memlp_f) (h_memlp_g := h_memlp_g)

end

end Gaussian.RobustBorell
