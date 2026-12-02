import Gaussian.RobustBorell.DerivativeBound.OneFunc.WithWeight
import Gaussian.RobustBorell.DerivativeBound.OneFunc.NoMemLp
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.ExpSquared.ScaledD0
import Gaussian.RobustBorell.Weight.Bridge.PaperSimplified
import Gaussian.RobustBorell.DerivativeChain.NumericHelpers

/-!
# One-function derivative lower bound without the condition `β ≤ 1/6`

This file proves the Section 6 lower bound on `dR_t/dt` of Mossel–Neeman, *Robust optimality of
Gaussian noise stability*, from the explicit moment estimate
`oneFuncExpSquared_bound_paper_simplified`,
`E_ρ exp(β Q) ≤ sqrt(2/(1-A)) * exp(β M²/((1+ρ)(1-A)))` with `A = 4β k_t(t)²/(1+ρ)`.
Unlike `derivative_lower_bound_1_func_section6_paperMoment_of_numeric`, it assumes only
`6 β k_t(t)² ≤ 1`, the hypothesis of Lemma 6.4 of the paper, and not `β ≤ 1/6`; so `β = r/(1-r)`
can be chosen as a function of `k_t(t)`, as Mossel–Neeman do.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

-- The theorem below specializes the long bound
-- `oneFuncExpSquared_bound_paper_simplified` and needs more heartbeats.
set_option maxHeartbeats 600000

/--
Lower bound on `dR_t/dt` for one function (Section 6 of Mossel–Neeman) under the single numeric
hypothesis `6 β k_t(t)² ≤ 1`, `β = r/(1-r)`.

With `f`, `ε`, `ρ`, `t`, `r` as in `derivative_lower_bound_1_func_section6_paperMoment_of_numeric`
and `A = 4β k_t(t)²/(1+ρ)`,
`dR_t/dt ≥ ρ/(2π sqrt(1-ρ²)) * W * E_ρ[|∇v_t(X) - ∇v_t(Y)|^(2r)]^(1/r)` with
`W = sqrt(2/(1-A))^(-(1-r)/r) * (c * Var(f))^((1 + k_t(t))² * 2/((1+ρ)(1-A)))`.
-/
theorem derivative_lower_bound_1_func_section6_paperMoment_simplified_of_numeric
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ρ : ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hβL : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    deriv (fun s => R_t s f f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
        ((Real.sqrt (2 / (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2))) ^ (-(1 - r) / r) *
          (c * gaussianVariance' n f) ^
            (((1 + k_t t) ^ 2) *
              (2 / ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2))))) *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
  classical
  have hf0 : ∀ x, 0 ≤ f x := fun x => (h_range x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (h_range x).2
  have hf_interior_f : ∀ x, 0 < f x ∧ f x < 1 := by
    intro x
    have hx := hf_uniform_interior x
    refine ⟨lt_of_lt_of_le hε hx.1, ?_⟩
    have : f x ≤ 1 - ε := hx.2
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

  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f) hf_meas

  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := beta_nonneg_of_r (r := r) hr0 hr1

  have hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp) :=
    HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc (n := n) (t := t) ht (f := f)
      (hf_smooth := hf_smooth2)
      (hf_bound := fun x => by
        have hx := h_range x
        exact ⟨hx.1, hx.2⟩)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := hPt_interior)

  -- Numeric smallness `A < 1` for the explicit bound.
  have hβL' : 6 * β * (k_t t) ^ 2 ≤ 1 := by
    simpa [β, mul_assoc, mul_left_comm, mul_comm] using hβL
  have hA_lt :
      (4 * β / (1 + ρ)) * (k_t t) ^ 2 < 1 :=
    A_lt_one_of_six_beta_L_sq_le_one (ρ := ρ) (β := β) (L := k_t t) hβ0 hρ.1 hβL'

  have h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    -- Integrability of `exp(β Q)` under `A < 1`.
    simpa [β] using
      (Gaussian.RobustBorell.integrable_exp_mul_quadraticFormQ_paper_euc (n := n) (ρ := ρ) (β := β) hρ hβ0
        (v := v_t t f) (L := k_t t) (k_t_pos t ht) hv_lip_euc (M := M)
        (h_median_le := by simpa using hMle) (h_median_ge := by simpa using hMge)
        (hA := by
          simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA_lt))

  have h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        Real.sqrt (2 / (1 - (4 * β / (1 + ρ)) * (k_t t) ^ 2)) *
          Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * (k_t t) ^ 2))) := by
    have h :=
      (Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := β) (L := k_t t) (M := M)
        (hρ := hρ) (hβ := hβ0) (v := v_t t f) (hL := k_t_pos t ht)
        (hv_lip_euc := hv_lip_euc)
        (h_median_le := hMle) (h_median_ge := hMge)
        (hA := by
          simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA_lt))
    simpa using h

  -- Build the reverse-Hölder weight input from the explicit moment bound.
  set A : ℝ := (4 * β / (1 + ρ)) * (k_t t) ^ 2
  have h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
          (-(1 - r) / r) ≥
        (Real.sqrt (2 / (1 - A))) ^ (-(1 - r) / r) *
          (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - A)))) := by
    have h :=
      vt_h_weight_paper_simplified (n := n)
        (f := f) (t := t) (ρ := ρ) (r := r) (β := β)
        (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
        (ht := ht) (hρ := hρ) (hr0 := hr0) (hr1 := hr1)
        (hβ := by simp [β])
        (L := k_t t) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
        (M := M) (h_median_le := hMle) (h_median_ge := hMge) (hf_interior := hPt_interior)
        (A := A) (hA_lt := by
          simpa [A] using hA_lt)
        (h_int := by simpa [β] using h_int)
        (h_moment := by
          simpa [A, β] using h_moment)
    simpa [A, β, mul_assoc, mul_left_comm, mul_comm] using h

  -- Discharge the reverse-Hölder `MemLp` hypotheses, then apply the core bound with weight.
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
      (hf_meas := hf_meas) (hf_smooth := hf_smooth2)
      (hf_bound := fun x => by
        have hx := h_range x
        exact ⟨hx.1, hx.2⟩)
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
      (hExp_int := by simpa [β] using h_int)

  have h_deriv :=
    derivative_lower_bound_1_func_with_weight (n := n)
      (f := f) (t := t) (ρ := ρ)
      (h_range := h_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_uniform_interior)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth)
      (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
      (hf_third_growth := hf_third_growth)
      (hρ := hρ) (ht := ht) (r := r) (hr0 := hr0) (hr1 := hr1)
      (W :=
        (Real.sqrt (2 / (1 - A))) ^ (-(1 - r) / r) *
          (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - A)))))
      (h_weight := by
        simpa [β, A, mul_assoc, mul_left_comm, mul_comm] using h_weight)
      (h_memlp_f := h_memlp_f) (h_memlp_g := h_memlp_g)

  simpa [mul_assoc, mul_left_comm, mul_comm, β, A] using h_deriv

end

end Gaussian.RobustBorell
