import Gaussian.RobustBorell.DerivativeBound.OneFunc.WithWeight
import Gaussian.RobustBorell.Vt.MemLp
import Gaussian.RobustBorell.Vt.MemLpG
import Gaussian.RobustBorell.Weight.FromCoarseMoment

/-!
# Derivative lower bound from the coarse weight-moment bound

A variant of the Section 6 weight bound of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*, for one function:

* `vt_h_weight_from_coarse_moment` gives a reverse-Hölder weight lower bound with an explicit
  factor depending on a median `M` of `v_t`;
* `derivative_lower_bound_1_func_with_weight` turns any such weight lower bound into a lower
  bound on `d/dt R_t`.

The resulting inequality is slightly weaker than the paper's, but it does not need the condition
`β M²/((1+ρ)(1-A)) ≤ β M²/2` for all `M` (hypothesis `h_M2` of
`derivative_lower_bound_1_func_section6_scaledD0_of_numeric`), which fails for `0 < ρ < 1` and
`0 < r < 1`.

The version that uses the `β`-scaled `D0` exp-moment bound, matching the paper's reverse-Hölder
algebra, is in `Gaussian.RobustBorell.DerivativeChain.ScaledD0`.
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

-- The proof instantiates several large lemmas.
set_option maxHeartbeats 600000

variable {n : ℕ}

/--
Section 6 derivative lower bound with the coarse weight-moment bound. Under the smoothness and
interior hypotheses of `derivative_lower_bound_1_func`, the `k_t(t)`-Lipschitz bound on `v_t`, the
smallness conditions `A := (4β/(1+ρ)) k_t(t)² ≤ 1/2` and `(2β/(1-ρ)) k_t(t)² < 1` with
`β = r/(1-r)`, and integrability of `exp(β Q)`: there is a median `M` of `v_t` (both
`{v_t ≤ M}` and `{v_t ≥ M}` have Gaussian measure at least `1/2`) such that

`d/dt R_t(f, f; ρ) ≥ ρ/(2π√(1-ρ²)) · (2 exp(β M²/((1+ρ)(1-A)) - M²/2))^{-(1-r)/r}
  · (c·Var f)^{(1+k_t)²(1-r)/r} · (E_ρ[D^r])^{1/r}`,

where `D = ∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²`.
-/
theorem derivative_lower_bound_1_func_from_coarse_moment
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
    -- `v_t` is `k_t(t)`-Lipschitz.
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    -- Smallness conditions of the coarse moment bound.
    (hA : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 < 1)
    (hA_le : (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    -- Smallness condition for `memLp_reverseHolder_g_of_v_t`.
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * (k_t t) ^ 2 < 1)
    -- Interior for `P_t f` so `v_t` is well-defined and `Φ ∘ v_t = P_t f`.
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    -- Integrability of `exp(β Q)`, as in `vt_h_weight_section6`.
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    ∃ M : ℝ,
      (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M} ∧
        (1 / 2 : ENNReal) ≤
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M} ∧
        deriv (fun s => R_t s f f ρ) t ≥
          (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
            ((2 : ℝ) * Real.exp ((r / (1 - r)) * M ^ 2 /
              ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) - M ^ 2 / 2)) ^
                (-(1 - r) / r) *
              (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)) *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
  classical
  have hf0 : ∀ x, 0 ≤ f x := fun x => (h_range x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (h_range x).2

  -- The reverse-Hölder weight inequality, with a constant depending on the median `M`.
  obtain ⟨M, hMle, hMge, h_weight⟩ :=
    vt_h_weight_from_coarse_moment (n := n)
      (f := f) (t := t) (ρ := ρ) (r := r)
      (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (ht := ht) (hρ := hρ) (hr0 := hr0) (hr1 := hr1)
      (hv_lip_euc := hv_lip_euc)
      (hA := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA)
      (hA_le := by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA_le)
      (hf_interior := hf_interior) (h_int := h_int)

  -- The `MemLp` hypotheses.
  have h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    refine memLp_reverseHolder_f_of_v_t (n := n)
      (f := f) (t := t) ht (ρ := ρ) hρ (r := r) hr0
      (hf_meas := hf_meas)
      (hf_smooth := by simpa using hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      (hf_bound := fun x => by simpa [Set.mem_Icc] using h_range x)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := fun x => by
        have hx := hf_uniform_interior x
        exact ⟨lt_of_lt_of_le hε hx.1, lt_of_le_of_lt hx.2 (by linarith [hε])⟩)

  have h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    refine memLp_reverseHolder_g_of_v_t (n := n)
      (f := f) (t := t) ht (ρ := ρ) hρ (r := r) hr0 hr1
      (hf_meas := hf_meas)
      (hf_smooth := by simpa using hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      (hf_bound := fun x => by simpa [Set.mem_Icc] using h_range x)
      (hf_grad_growth := hf_grad_growth)
      (hf_interior := hf_interior)
      (hlam := hlam)

  -- The general-weight derivative lower bound.
  have hderiv :=
    derivative_lower_bound_1_func_with_weight (n := n) (f := f) (t := t) (ρ := ρ)
      (h_range := h_range)
      (ε := ε) hε hε_half (hf_uniform_interior := hf_uniform_interior)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth)
      (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
      (hf_third_growth := hf_third_growth)
      (hρ := hρ) (ht := ht) (r := r) (hr0 := hr0) (hr1 := hr1)
      (W := ((2 : ℝ) * Real.exp ((r / (1 - r)) * M ^ 2 /
              ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) - M ^ 2 / 2)) ^
                (-(1 - r) / r) *
              (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)))
      (h_weight := h_weight) (h_memlp_f := h_memlp_f) (h_memlp_g := h_memlp_g)

  refine ⟨M, hMle, hMge, ?_⟩
  simpa [mul_assoc, mul_left_comm, mul_comm] using hderiv

end

end Gaussian.RobustBorell
