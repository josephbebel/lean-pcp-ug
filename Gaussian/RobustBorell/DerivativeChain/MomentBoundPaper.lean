import Gaussian.RobustBorell.DerivativeChain.PaperMoment

/-!
# Robust Borell (one function): derivative lower bound with the paper's moment constant

This file states the one-function derivative lower bound in the form
`K(t) * (E[Energy(t)^r])^(1/r) ≤ deriv(R_t)(t)` required by the mean-value time choice of
Section 6 of Mossel–Neeman, with the factor `K = section6_K_paperMoment`. It follows Section 6
of the paper and needs only the numeric conditions `r/(1-r) ≤ 1/6` and
`6 (r/(1-r)) k_t² ≤ 1`. The scaled-`D0` version `section6_h_deriv_lower_of_simple_numeric`
instead assumes numeric conditions that cannot hold together.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

/-- The factor
`K(t) = ρ / (2π sqrt(1-ρ²)) · (√6)^(-(1-r)/r) · (c Var_γ(f))^((1+k_t)² (1-r)/r)`
of the one-function derivative lower bound with the paper's moment estimate, where
`c = reverseHolderConst` and `k_t = (e^{2t} - 1)^{-1/2}`. -/
noncomputable def section6_K_paperMoment (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (t r : ℝ) : ℝ :=
  (ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    ((Real.sqrt 6) ^ (-(1 - r) / r) *
      (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)))

/-- `section6_K_paperMoment ρ f t r > 0` when `0 < ρ < 1` and `Var_γ(f) > 0`. -/
lemma section6_K_paperMoment_pos
    {ρ : ℝ} {f : (Fin n → ℝ) → ℝ} {r : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hVar : 0 < gaussianVariance' n f)
    (t : ℝ) :
    0 < section6_K_paperMoment (n := n) ρ f t r := by
  have hρpos : 0 < ρ := hρ.1
  have hden_pos : 0 < (2 * Real.pi * Real.sqrt (1 - ρ ^ 2) : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := by
      have hρ0 : 0 ≤ ρ := hρ.1.le
      have habs : |ρ| < |(1 : ℝ)| := by
        simpa [abs_of_nonneg hρ0, abs_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ))] using hρ.2
      have hρ2' : ρ ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq).2 habs
      have hρ2 : ρ ^ 2 < (1 : ℝ) := by simpa using hρ2'
      have : 0 < (1 - ρ ^ 2 : ℝ) := sub_pos.2 hρ2
      exact Real.sqrt_pos.2 this
    nlinarith [hpi, hsqrt]
  have hfrac_pos : 0 < (ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2)) : ℝ) :=
    div_pos hρpos hden_pos
  have hsqrt6_pos : 0 < (Real.sqrt 6 : ℝ) := by
    have : (0 : ℝ) < 6 := by norm_num
    exact Real.sqrt_pos.2 this
  have hpow_sqrt6_pos : 0 < (Real.sqrt 6 : ℝ) ^ (-(1 - r) / r) :=
    Real.rpow_pos_of_pos hsqrt6_pos _
  have hbase_pos : 0 < (c * gaussianVariance' n f : ℝ) := by
    have hc : 0 < c := reverseHolderConst_pos
    exact mul_pos hc hVar
  have hpow_var_pos :
      0 < (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hinner_pos :
      0 < (Real.sqrt 6 : ℝ) ^ (-(1 - r) / r) *
          (c * gaussianVariance' n f) ^ (((1 + k_t t) ^ 2) * ((1 - r) / r)) := by
    exact mul_pos hpow_sqrt6_pos hpow_var_pos
  simpa [section6_K_paperMoment, mul_assoc] using mul_pos hfrac_pos hinner_pos

/-- One-function derivative lower bound in moment form. Let `f` be `C³` with polynomially
bounded first, second and third derivatives and values in `[ε, 1-ε]`, let `0 < ρ < 1`,
`0 < r < 1` with `r/(1-r) ≤ 1/6`, and let `t > 0` with `6 (r/(1-r)) k_t² ≤ 1`. Then
`K(t) · (E_ρ[‖∇v_t(X) - ∇v_t(Y)‖^{2r}])^{1/r} ≤ d/dt R_t`,
with `K = section6_K_paperMoment` and `v_t = Φ⁻¹(P_t f)`. -/
lemma section6_h_deriv_lower_paperMoment_of_numeric
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hβ_le : (r / (1 - r)) ≤ (1 / 6 : ℝ))
    (t : ℝ) (ht : 0 < t)
    (hβL : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    section6_K_paperMoment (n := n) ρ f t r *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
      deriv (fun s => R_t s f f ρ) t := by
  have h :=
    derivative_lower_bound_1_func_section6_paperMoment_of_numeric (n := n)
      (f := f) (t := t) (ρ := ρ)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth)
      (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
      (hf_third_growth := hf_third_growth)
      (h_range := hf_range)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_uniform_interior)
      (hρ := hρ) (ht := ht)
      (r := r) (hr0 := hr0) (hr1 := hr1)
      (hβ_le := hβ_le)
      (hβL := hβL)
  -- `h` is `deriv ≥ K * moment^(1/r)`; unfold `K` and flip the inequality.
  simpa [section6_K_paperMoment, mul_assoc, mul_left_comm, mul_comm] using h

end

end Gaussian.RobustBorell
