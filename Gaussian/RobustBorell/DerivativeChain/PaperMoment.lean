import Gaussian.RobustBorell.DerivativeBound.OneFunc.WithWeight
import Gaussian.RobustBorell.DerivativeBound.OneFunc.NoMemLp
import Gaussian.RobustBorell.ExpSquared.PaperBound
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.ExpSquared.Paper
import Gaussian.RobustBorell.Weight.Bridge.Paper
import Gaussian.RobustBorell.DerivativeChain.NumericHelpers

/-!
# One-function derivative lower bound from Lemma 6.4

In Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, the derivative of
`R_t = E_ρ[J(P_t f(X), P_t f(Y))]` is bounded from below by a reverse-Hölder argument whose
weight is the exponential moment `E_ρ exp(β Q(v_t(X), v_t(Y), ρ))`, where `v_t = Φ⁻¹ ∘ P_t f`,
`β = r/(1-r)` and `Q` is `quadraticFormQ`. This file proves that lower bound
(`derivative_lower_bound_1_func_section6_paperMoment_of_numeric`) from the moment estimate in the
form of Lemma 6.4 of the paper,

`E_ρ exp(β Q(v_t(X), v_t(Y), ρ)) ≤ sqrt 6 * exp(M²/2)`,

for a median `M` of `v_t`, under `β ≤ 1/6` and `6 β k_t(t)² ≤ 1`. The version in
`Gaussian.RobustBorell.DerivativeChain.ScaledD0` instead uses the bound
`E_ρ exp(β Q) ≤ (16π)^(β(1+k_t)²) exp(β M²/2)`, which needs the extra hypothesis
`β M²/((1+ρ)(1-A)) ≤ β M²/2` (`A = 4β k_t²/(1+ρ)`); the theorem here does not.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

/--
Lower bound on `dR_t/dt` for one function (Section 6 of Mossel–Neeman), with the weight coming
from the moment bound `E_ρ exp(β Q) ≤ sqrt 6 * exp(M²/2)` of Lemma 6.4.

Let `f` be `C³` with values in `[ε, 1-ε]` (`0 < ε ≤ 1/2`) and polynomially growing first, second
and third derivatives, let `0 < ρ < 1`, `t > 0`, `0 < r < 1` and `β = r/(1-r)`. If `β ≤ 1/6` and
`6 β k_t(t)² ≤ 1`, then
`dR_t/dt ≥ ρ/(2π sqrt(1-ρ²)) * W * E_ρ[|∇v_t(X) - ∇v_t(Y)|^(2r)]^(1/r)` with
`W = (sqrt 6)^(-(1-r)/r) * (c * Var(f))^((1 + k_t(t))² (1-r)/r)`.
-/
theorem derivative_lower_bound_1_func_section6_paperMoment_of_numeric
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
    -- The condition `β ≤ 1/6` on `β = r/(1-r)`:
    (hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ))
    -- The hypothesis `6 β k_t(t)² ≤ 1` of Lemma 6.4:
    (hβL : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    deriv (fun s => R_t s f f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
        ((Real.sqrt 6) ^ (-(1 - r) / r) *
          (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r))) *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
  classical
  have hf0 : ∀ x, 0 ≤ f x := fun x => (h_range x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (h_range x).2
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

  -- Choose a median `M` for `v_t`.
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f) hf_meas

  -- Abbreviate `β = r/(1-r)`.
  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := beta_nonneg_of_r (r := r) hr0 hr1

  -- Sharp Lipschitz bound in the Euclidean model.
  have hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp) :=
    HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc (n := n) (t := t) ht (f := f)
      (hf_smooth := hf_smooth2)
      (hf_bound := fun x => ⟨(h_range x).1, (h_range x).2⟩)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := hPt_interior)

  -- Integrability of `exp(β Q)`, needed for the `MemLp` hypothesis on the second Hölder factor.
  have hA : (4 * β / (1 + ρ)) * (k_t t) ^ 2 < 1 := by
    have hρpos : 0 < ρ := hρ.1
    -- `6 β L² ≤ 1` implies `A < 1`.
    have : (4 * β / (1 + ρ)) * (k_t t) ^ 2 < 1 := by
      have := A_lt_one_of_six_beta_L_sq_le_one (ρ := ρ) (β := β) (L := k_t t) hβ0 hρpos (by
        simpa [β, mul_assoc, mul_left_comm, mul_comm] using hβL)
      simpa [β] using this
    simpa using this

  have h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    have h :=
      Gaussian.RobustBorell.integrable_exp_mul_quadraticFormQ_paper_euc (n := n) (ρ := ρ) (β := β) hρ hβ0
        (v := v_t t f) (L := k_t t) (k_t_pos t ht) hv_lip_euc (M := M)
        (h_median_le := by simpa using hMle) (h_median_ge := by simpa using hMge)
        (hA := by simpa [β] using hA)
    simpa [β] using h

  -- Exp-moment bound in the paper's shape, with an explicit constant.
  have h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        Real.sqrt 6 * Real.exp (M ^ 2 / 2) := by
    -- Lemma 6.4 with `v = v_t t f` and `L = k_t t`.
    have hL : 0 < k_t t := k_t_pos t ht
    have hβL' : 6 * β * (k_t t) ^ 2 ≤ 1 := by
      simpa [β, mul_assoc, mul_left_comm, mul_comm] using hβL
    simpa [β] using
      (oneFuncExpSquared_bound_borellTex_of_beta_mul_L_sq_le_one_div_six_of_beta_le_one_div_six (n := n)
        (ρ := ρ) (β := β) (L := k_t t) (M := M)
        (hρ := hρ) (hβ := hβ0) (v := v_t t f) (hL := hL) (hv_lip_euc := hv_lip_euc)
        (h_median_le := hMle) (h_median_ge := hMge)
        (hβ_le := by simpa [β] using hβ_le) (hβL := hβL'))

  -- Construct the weight bound `E^(-(1-r)/r) ≥ W` from the paper moment bound.
  have h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥
        ((Real.sqrt 6) ^ (-(1 - r) / r)) *
          (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)) := by
    -- `vt_h_weight_paper_moment` is stated for a generic constant `C`, so instantiate it with `sqrt 6`.
    have h :=
      vt_h_weight_paper_moment (n := n)
        (f := f) (t := t) (ρ := ρ) (r := r) (β := β)
        (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
        (ht := ht) (_hρ := hρ) (hr0 := hr0) (hr1 := hr1) (_hβ := by simp [β])
        (L := k_t t) (hL := k_t_pos t ht)
        (hv_lip_euc := hv_lip_euc)
        (M := M) (h_median_le := hMle) (h_median_ge := hMge)
        (hf_interior := hPt_interior)
        (C := Real.sqrt 6) (hC := Real.sqrt_pos.2 (by norm_num))
        (h_int := by simpa [β] using h_int)
        (h_moment := by simpa [β] using h_moment)
    simpa [β, mul_assoc, mul_left_comm, mul_comm] using h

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
      (hf_meas := hf_meas) (hf_smooth := hf_smooth2) (hf_bound := fun x => ⟨(h_range x).1, (h_range x).2⟩)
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
        ((Real.sqrt 6) ^ (-(1 - r) / r)) *
          (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)))
      (h_weight := by simpa [β, mul_assoc, mul_left_comm, mul_comm] using h_weight)
      (h_memlp_f := h_memlp_f) (h_memlp_g := h_memlp_g)

  simpa [mul_assoc, mul_left_comm, mul_comm] using h_deriv

end

end Gaussian.RobustBorell
